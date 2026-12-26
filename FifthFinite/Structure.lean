/-
Copyright 2026 Iulian Robert Andrei.
Portions adapted from Project 04 by Mingze Gao, copyright 2026 Mingze Gao.
Distributed under the Apache License, Version 2.0. See LICENSE and FifthFinite/NOTICE.
-/
module

public import HigherPowerful.Product
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FifthFinite

/-!
Writing b as x^5 ± 1, set n = x ± 1 with matching sign. Every prime p ≠ 5
dividing n occurs there at least twice if b is powerful. After the support
of 5n is removed, only primes congruent to 1 modulo 10 can remain.
-/

def Relation (x n b : ℕ) : Prop :=
  (n = x + 1 ∧ b = x^5 + 1) ∨ (x = n + 1 ∧ b + 1 = x^5)

variable {x n b p : ℕ}

theorem representation (hx : 0 < x) (hb : 0 < b) (near : x^5 + 1 = b ∨ b + 1 = x^5) :
    ∃ n : ℕ, 0 < n ∧ Relation x n b := by
  rcases near with h|h
  · exact ⟨x+1,by omega,.inl ⟨rfl,h.symm⟩⟩
  · have h1 : 1 < x := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 5
      omega
    exact ⟨x-1,by omega,.inr ⟨by omega,h⟩⟩

theorem linear_term (r : Relation x n b) :
    ∃ t : ℤ, (b : ℤ) = 5*n + (n : ℤ)^2 * t := by
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
  · refine ⟨(x:ℤ)^3-2*x^2+3*x-4,?_⟩
    push_cast
    ring
  · have he : (b : ℤ) + 1 = ((n:ℤ)+1)^5 := by exact_mod_cast h
    refine ⟨(n:ℤ)^3+5*n^2+10*n+10,?_⟩
    rw [show (b : ℤ) = ((n:ℤ)+1)^5 - 1 by omega]
    ring

theorem divides (r : Relation x n b) : n ∣ b := by
  obtain ⟨t,e⟩ := linear_term r
  rw [← Int.natCast_dvd_natCast,e]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _)

theorem forced_square (r : Relation x n b) (fb : IsKFull 2 b)
    (hp : p.Prime) (hd : p ∣ n) (h5 : p ≠ 5) : p^2 ∣ n := by
  have cop : (p^2).Coprime 5 := by
    simpa using Nat.coprime_pow_primes 2 1 hp Nat.prime_five h5
  apply cop.dvd_of_dvd_mul_left
  obtain ⟨t,e⟩ := linear_term r
  have h : p^2 ∣ b := fb p hp (hd.trans (divides r))
  rw [← Int.natCast_dvd_natCast] at hd h ⊢
  push_cast at h ⊢
  rw [e] at h
  exact (dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) t)).mp h

theorem split_index (r : Relation x n b) (fb : IsKFull 2 b) (hn : 0 < n) :
    ∃ u : ℕ, 0 < u ∧ IsKFull 2 u ∧ (n = u ∨ n = 5*u) := by
  by_cases h : IsKFull 2 n
  · exact ⟨n,hn,h,.inl rfl⟩
  · have d5 : 5 ∣ n := by
      by_contra he
      apply h
      intro p hp hd
      exact forced_square r fb hp hd (fun e => he (e ▸ hd))
    obtain ⟨u,rfl⟩ := d5
    have d : ¬ 5 ∣ u := by
      intro hi
      apply h
      intro p hp hd
      by_cases h5 : p = 5
      · rw [h5,pow_two]
        exact Nat.mul_dvd_mul_left _ hi
      exact forced_square r fb hp hd h5
    refine ⟨u,by omega,?_,.inr rfl⟩
    intro p hp hd
    have ne : p ≠ 5 := fun e => d (e ▸ hd)
    have cop : (p^2).Coprime 5 := by
      simpa using Nat.coprime_pow_primes 2 1 hp Nat.prime_five ne
    exact cop.dvd_of_dvd_mul_left
      (forced_square r fb hp (dvd_mul_of_dvd_right hd 5) ne)

theorem fifth_order (hp : p.Prime) [Fact p.Prime] (z : ZMod p)
    (h : z^5 = 1) (hne : z ≠ 1) : p%10 = 1 := by
  have h0 : z ≠ 0 := by
    intro e
    simp [e] at h
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  rw [orderOf_eq_prime h hne] at hd
  have := hp.eq_two_or_odd
  omega

theorem progression (r : Relation x n b) (hp : p.Prime) (hd : p ∣ b)
    (hnd : ¬ p ∣ n) : p%10 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hb := (ZMod.natCast_eq_zero_iff b p).mpr hd
  have hn := mt (ZMod.natCast_eq_zero_iff n p).mp hnd
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
  · push_cast at hb hn
    apply fifth_order hp (-(x : ZMod p))
    · rw [show (-(x : ZMod p))^5 = -(x:ZMod p)^5 by ring]
      exact neg_eq_iff_add_eq_zero.mpr hb
    · exact mt neg_eq_iff_add_eq_zero.mp hn
  · have he : (b : ZMod p) + 1 = ((n : ZMod p)+1)^5 := by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] using
        congrArg (fun t : ℕ => (t : ZMod p)) h
    apply fifth_order hp ((n : ZMod p)+1)
    · rw [← he,hb,zero_add]
    · exact fun e => hn (add_right_cancel (e.trans (zero_add _).symm))


theorem size (r : Relation x n b) (upper : x < 189500000) :
    n ≤ 189500000 ∧ b ≤ n * 189500000^4 := by
  have hb : b ≤ n * (x+1)^4 := by
    rcases r with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
    · rw [show (x+1)*(x+1)^4 = x^5+1 + (5*x^4+10*x^3+10*x^2+5*x) by ring]
      exact Nat.le_add_right _ _
    · have he : n*(n+1+1)^4 + 1 = (n+1)^5 + (3*n^4+14*n^3+22*n^2+11*n) := by ring
      omega
  refine ⟨?_,hb.trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_left upper 4))⟩
  rcases r with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

/-- The factor left after removing all prime powers supported on 5n. -/
def residual (n b : ℕ) : ℕ := b / b.gcd ((5*n)^138)

theorem residual_pos (n : ℕ) (hb : 0 < b) : 0 < residual n b :=
  Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hb)

theorem residual_lt (r : Relation x n b) (hn : 0 < n) (hb : 0 < b)
    (upper : x < 189500000) : residual n b < 2^110 := by
  have hd : n ∣ b.gcd ((5*n)^138) := Nat.dvd_gcd (divides r)
    ((dvd_mul_left n 5).trans (dvd_pow_self _ (by decide : (138:ℕ) ≠ 0)))
  have ht := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hb) hd
  calc
    residual n b ≤ b / n := Nat.div_le_div_left ht hn
    _ ≤ (n * 189500000^4) / n := Nat.div_le_div_right (size r upper).2
    _ = 189500000^4 := Nat.mul_div_cancel_left _ hn
    _ < 2^110 := by decide +kernel

theorem residual_spec (r : Relation x n b) (hn : 0 < n) (hb : 0 < b)
    (fb : IsKFull 2 b) (upper : x < 189500000) (hp : p.Prime)
    (hd : p ∣ residual n b) : p%10 = 1 ∧ p^2 ∣ residual n b := by
  have he : (residual n b).factorization p =
      b.factorization p - min (b.factorization p) (138 * (5*n).factorization p) := by
    rw [residual,Nat.factorization_div (Nat.gcd_dvd_left _ _),
        Nat.factorization_gcd hb.ne' (pow_ne_zero _ (by omega : 5*n ≠ 0)),
        Finsupp.tsub_apply,Finsupp.inf_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have hi : b.factorization p < 138 := by
    have ⟨h0,h1⟩ := size r upper
    have bl := h1.trans (Nat.mul_le_mul_right (189500000^4) h0)
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left hp.two_le _).trans_lt
      (((Nat.le_of_dvd hb (Nat.ordProj_dvd b p)).trans bl).trans_lt (by decide +kernel))
  have pos := hp.factorization_pos_of_dvd (residual_pos _ hb).ne' hd
  have pb : p ∣ b := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hf := fb.full hb p hp pb
  refine ⟨progression r hp pb ?_,?_⟩
  · intro hn'
    have h5 := hp.factorization_pos_of_dvd (by omega : 5*n ≠ 0) (dvd_mul_of_dvd_right hn' 5)
    omega
  · rw [hp.pow_dvd_iff_le_factorization (residual_pos _ hb).ne']
    omega

end FifthFinite
