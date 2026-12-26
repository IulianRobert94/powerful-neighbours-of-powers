/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SixBound
public import SixFinite

/-! No six-full positive integer has a powerful neighbour. -/

@[expose] public section
set_option autoImplicit false
namespace SixFull

theorem exclude {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fa : IsKFull 6 a) (fb : IsKFull 2 b) : False := by
  obtain ⟨upper,even⟩ := SixBound.both ha hb near fa fb
  exact SixFinite.exclude ha hb near fa fb upper even

theorem no_pair :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a+1 = b ∨ b+1 = a) ∧ IsKFull 6 a ∧ IsKFull 2 b := by
  rintro ⟨a,b,ha,hb,e,x,y⟩
  exact exclude ha hb e x y

theorem simple_prime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fa : IsKFull 6 a) :
    ∃ p, Nat.Prime p ∧ p ∣ b ∧ b.factorization p = 1 := by
  have u : ¬ IsKFull 2 b := exclude ha hb near fa
  rw [IsKFull.iff_full hb.ne'] at u
  unfold OAI.NumberTheory.Beal.Full at u
  push Not at u
  obtain ⟨p,hp,d,hk⟩ := u
  have t : 1 ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb.ne').mp (by simpa using d)
  exact ⟨p,hp,d,by omega⟩

theorem simple_prime_of_power {t k r b : ℕ} (ht : 0 < t) (hb : 0 < b)
    (near : t^r+1 = b ∨ b+1 = t^r) (full : IsKFull k t) (high : 6 ≤ k*r) :
    ∃ p, Nat.Prime p ∧ p ∣ b ∧ b.factorization p = 1 := by
  apply simple_prime (Nat.pow_pos ht) hb near
  intro p hp d
  have h := full p hp (hp.dvd_of_dvd_pow d)
  exact (pow_dvd_pow p high).trans (by rw [pow_mul];exact pow_dvd_pow_of_dvd h r)

theorem powers {t r b : ℕ} (ht : 0 < t) (hb : 0 < b) (near : t^r+1 = b ∨ b+1 = t^r)
    (high : 6 ≤ r) : ∃ p, Nat.Prime p ∧ p ∣ b ∧ b.factorization p = 1 :=
  simple_prime_of_power (k:=1) ht hb near (fun p _ d => by simpa using d) (by simpa)

theorem powerful_cubes {t b : ℕ} (ht : 0 < t) (hb : 0 < b)
    (near : t^3+1 = b ∨ b+1 = t^3) (f : IsKFull 2 t) :
    ∃ p, Nat.Prime p ∧ p ∣ b ∧ b.factorization p = 1 :=
  simple_prime_of_power ht hb near f (by decide)

namespace Catalogue

-- The definition below is Nat.Full from FormalConjecturesForMathlib/Data/Nat/Full.lean,
-- revision 685248b9d6c7d694d8f07fa39723ebd7d4c32768, in a separate namespace.
-- Copyright 2025 The Formal Conjectures Authors, Apache-2.0.

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

theorem full_iff (k n : ℕ) : Full k n ↔ IsKFull k n := by
  constructor
  · intro h p hp d
    by_cases v : n = 0
    · simp [v]
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp,d,v⟩)
  · intro h p v
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp v
    exact h p hp d

theorem forward : ¬ ∃ n > 0, Full 2 n ∧ Full 6 (n+1) := by
  rintro ⟨n,h,x,y⟩
  exact exclude (by omega) h (Or.inr rfl) ((full_iff ..).mp y) ((full_iff ..).mp x)

theorem reverse : ¬ ∃ n > 0, Full 6 n ∧ Full 2 (n+1) := by
  rintro ⟨n,h,x,y⟩
  exact exclude h (by omega) (Or.inl rfl) ((full_iff ..).mp x) ((full_iff ..).mp y)

end Catalogue
end SixFull

#check SixFull.no_pair
#check SixFull.simple_prime_of_power
#print axioms SixFull.exclude
#print axioms SixFull.no_pair
#print axioms SixFull.simple_prime
#print axioms SixFull.simple_prime_of_power
#print axioms SixFull.powers
#print axioms SixFull.powerful_cubes
#print axioms SixFull.Catalogue.full_iff
#print axioms SixFull.Catalogue.forward
#print axioms SixFull.Catalogue.reverse
