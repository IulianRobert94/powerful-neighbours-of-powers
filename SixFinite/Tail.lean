/-
Copyright 2026 Iulian Robert Andrei.
Portions adapted from Project 04 by Mingze Gao, copyright 2026 Mingze Gao.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import SixFinite.Primes

/-!
Extends the tail argument of HigherPowerful/Remainder.lean to order two.
If every prime divisor is greater than M, a powerful integer at most
M^5 must be a square or a cube. The prime threshold used for a single
input is certified by a Spectrum, with no dependence on a search log.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SixFinite
open HigherPowerful.Sieve

variable {n p M P : ℕ}

theorem square_divides (h : Spectrum 0 M P) (hn : 0 < n) (hf : IsKFull 2 n) :
    (n.gcd P)^2 ∣ n := by
  have hd := Nat.gcd_pos_of_pos_left P hn
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd.ne') hn.ne']
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.factorization_gcd hn.ne' h.1.ne',Finsupp.inf_apply]
  by_cases hp : p.Prime
  · rw [h.2 p hp]
    by_cases hpn : p ∣ n
    · have := hf.full hn p hp hpn
      split_ifs <;> omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def tail (n P : ℕ) : ℕ := n / n.gcd ((n.gcd P)^103)

theorem tail_pos (P : ℕ) (hn : 0 < n) : 0 < tail n P :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

theorem tail_prime (h : Spectrum 0 M P) (hn : 0 < n) (hl : n < 2^103) (hf : IsKFull 2 n)
    (hp : p.Prime) (hd : p ∣ tail n P) :
    M ≤ p ∧ p^2 ∣ tail n P := by
  have he : (tail n P).factorization p =
      n.factorization p - min (n.factorization p)
        (103 * min (n.factorization p) (if 0 ≤ p ∧ p < M then 1 else 0)) := by
    rw [tail,Nat.factorization_div (Nat.gcd_dvd_left _ _),
        Nat.factorization_gcd hn.ne'
          (pow_ne_zero _ (Nat.gcd_pos_of_pos_left P hn).ne'),
        Finsupp.tsub_apply,Finsupp.inf_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul,Nat.factorization_gcd hn.ne' h.1.ne',
        Finsupp.inf_apply,h.2 p hp]
  have hi : n.factorization p < 103 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left hp.two_le _).trans_lt
      ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans_lt hl)
  have pos := hp.factorization_pos_of_dvd (tail_pos _ hn).ne' hd
  have pn : p ∣ n := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hf' := hf.full hn p hp pn
  rw [hp.pow_dvd_iff_le_factorization (tail_pos _ hn).ne']
  split_ifs at he <;> omega

theorem short_shape {r : ℕ} (hr : 0 < r) (hl : r ≤ M^5)
    (hs : ∀ p : ℕ, p.Prime → p ∣ r → M < p ∧ p^2 ∣ r) :
    (∃ x : ℕ, r = x^2) ∨ (∃ y : ℕ, r = y^3) := by
  by_cases h3 : ∃ p : ℕ, p.Prime ∧ p^3 ∣ r
  · obtain ⟨p,hp,hd⟩ := h3
    have lp := (hs p hp ((dvd_pow_self p (by decide : (3 : ℕ) ≠ 0)).trans hd)).1
    have he : ordCompl[p] r = 1 := by
      by_contra hne
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hne
      have hdiff : p ≠ q := fun h => Nat.not_dvd_ordCompl hp hr.ne' (h ▸ hqd)
      have hqr := hqd.trans (Nat.ordCompl_dvd r p)
      have ⟨lq,dq⟩ := hs q hq hqr
      have dvd := (Nat.coprime_pow_primes 3 2 hp hq hdiff).mul_dvd_of_dvd_of_dvd hd dq
      have lo : (M+1)^5 ≤ p^3*q^2 := by
        rw [show (5 : ℕ) = 3+2 by rfl, pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left lp 3) (Nat.pow_le_pow_left lq 2)
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self M) (by decide : (5:ℕ) ≠ 0)).not_ge
        (lo.trans ((Nat.le_of_dvd hr dvd).trans hl))
    have eq := Nat.ordProj_mul_ordCompl_eq_self r p
    rw [he,mul_one] at eq
    have low := (hp.pow_dvd_iff_le_factorization hr.ne').mp hd
    have high : r.factorization p < 5 := by
      by_contra! hle
      have e := (Nat.pow_lt_pow_left lp (by decide : (5 : ℕ) ≠ 0)).trans_le
        (Nat.pow_le_pow_right hp.pos hle)
      rw [eq] at e
      exact e.not_ge hl
    rcases (show r.factorization p = 3 ∨ r.factorization p = 4 by omega) with e|e
    · exact .inr ⟨p,by rw [e] at eq; exact eq.symm⟩
    · exact .inl ⟨p^2,by rw [e] at eq; rw [← pow_mul]; exact eq.symm⟩
  · have hsq : IsSquare r := by
      rw [Nat.isSquare_iff_even_factorization]
      intro p hp
      by_cases hd : p ∣ r
      · have lo := (hp.pow_dvd_iff_le_factorization hr.ne').mp (hs p hp hd).2
        have hi : ¬ 3 ≤ r.factorization p :=
          fun e => h3 ⟨p,hp,(hp.pow_dvd_iff_le_factorization hr.ne').mpr e⟩
        exact ⟨1,by omega⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact ⟨0,rfl⟩
    obtain ⟨x,hx⟩ := hsq
    exact .inl ⟨x,by rw [pow_two]; exact hx⟩

theorem tail_shape (h : Spectrum 0 M P) (hc : ¬ M.Prime)
    (hn : 0 < n) (hl : n < 2^103) (hf : IsKFull 2 n) (hr : tail n P ≤ M^5) :
    (∃ x : ℕ, tail n P = x^2) ∨ (∃ y : ℕ, tail n P = y^3) := by
  apply short_shape (tail_pos P hn) hr
  intro p hp hd
  obtain ⟨l,d⟩ := tail_prime h hn hl hf hp hd
  exact ⟨lt_of_le_of_ne l (fun e => hc (e ▸ hp)),d⟩

theorem large_tail_bound (h : Spectrum 0 1048576 P)
    (hn : 0 < n) (hl : n ≤ 2^102) (hf : IsKFull 2 n)
    (he : 2 ∣ n ∨ n ≤ 2^89) : tail n P ≤ 1048576^5 := by
  rcases he with he | he
  · have h4 : 4 ∣ n.gcd ((n.gcd P)^103) := by
      have hu : 2 ∣ n.gcd P :=
        Nat.dvd_gcd he ((h.dvd_iff Nat.prime_two).mpr (by decide))
      exact Nat.dvd_gcd (hf 2 Nat.prime_two he)
        ((pow_dvd_pow_of_dvd hu 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 103)))
    have hd := Nat.gcd_pos_of_pos_left ((n.gcd P)^103) hn
    have hb := Nat.le_of_dvd hd h4
    exact (Nat.div_le_div_left hb (by decide : 0 < 4)).trans
      ((Nat.div_le_div_right hl).trans (by decide +kernel : 2^102 / 4 ≤ 1048576^5))
  · exact (Nat.div_le_self n _).trans (he.trans (by decide +kernel : 2^89 ≤ 1048576^5))

end SixFinite
