/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FifthPower
public import SixFull
import Mathlib.Tactic.IntervalCases

/-! No powerful neighbours for any integral power of exponent at least five. -/

@[expose] public section
set_option autoImplicit false
namespace PowerNeighbours

theorem simple_prime {x r b : ℕ} (hx : 0 < x) (hr : 5 ≤ r) (hb : 0 < b)
    (near : x^r+1 = b ∨ b+1 = x^r) :
    ∃ p, Nat.Prime p ∧ p ∣ b ∧ b.factorization p = 1 := by
  rcases eq_or_lt_of_le hr with h|h
  · subst r
    exact FifthPower.simple_prime hx hb near
  · exact SixFull.powers hx hb near h

theorem plus_minus {x r : ℕ} (hx : 1 < x) (hr : 5 ≤ r) :
    (∃ p, Nat.Prime p ∧ p ∣ x^r-1 ∧ (x^r-1).factorization p = 1) ∧
    (∃ p, Nat.Prime p ∧ p ∣ x^r+1 ∧ (x^r+1).factorization p = 1) := by
  have : 1 < x^r := one_lt_pow₀ hx (by omega)
  exact ⟨simple_prime (x:=x) (by omega) hr (by omega) (Or.inr (by omega)),
    simple_prime (x:=x) (by omega) hr (by omega) (Or.inl rfl)⟩

theorem exclude {x r b : ℕ} (hx : 0 < x) (hr : 5 ≤ r) (hb : 0 < b)
    (near : x^r+1 = b ∨ b+1 = x^r) (full : IsKFull 2 b) : False := by
  obtain ⟨p,hp,d,e⟩ := simple_prime hx hr hb near
  have := full.full hb p hp d
  omega

namespace Catalogue
open SixFull.Catalogue Filter

-- Local copies of the predicates in Formal Conjectures, revision
-- 685248b9d6c7d694d8f07fa39723ebd7d4c32768. Copyright 2025 The Formal
-- Conjectures Authors, Apache-2.0. The statements below sharpen the two
-- exponential variants of Problem 936.
abbrev Powerful : ℕ → Prop := Full 2
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop :=
  atTop.Eventually (fun n => ¬ Powerful (a n))

local instance powerfulDec (n : ℕ) : Decidable (Powerful n) := by
  unfold Powerful Full
  infer_instance

theorem two_pow_add_one {n : ℕ} (hn : 0 < n) :
    Powerful (2^n+1) ↔ n = 3 := by
  by_cases e : 5 ≤ n
  · have z : ¬ Powerful (2^n+1) :=
      fun h => exclude (x:=2) (by decide) e (Nat.succ_pos _) (Or.inl rfl) ((full_iff ..).mp h)
    exact iff_of_false z (by omega)
  interval_cases n <;> decide +kernel

theorem two_pow_sub_one {n : ℕ} (hn : 0 < n) :
    Powerful (2^n-1) ↔ n = 1 := by
  by_cases e : 5 ≤ n
  · have t : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
    have z : ¬ Powerful (2^n-1) :=
      fun h => exclude (x:=2) (by decide) e (by omega) (Or.inr (by omega)) ((full_iff ..).mp h)
    exact iff_of_false z (by omega)
  interval_cases n <;> decide +kernel

theorem erdos_936_two_pow_add_one : EventuallyNotPowerful (2 ^ · + 1) := by
  apply eventually_atTop.2
  exact ⟨4,fun n h => (two_pow_add_one (n:=n) (by omega)).not.mpr (by omega)⟩

theorem erdos_936_two_pow_sub_one : EventuallyNotPowerful (2 ^ · - 1) := by
  apply eventually_atTop.2
  exact ⟨2,fun n h => (two_pow_sub_one (n:=n) (by omega)).not.mpr (by omega)⟩

end Catalogue
end PowerNeighbours

#check PowerNeighbours.plus_minus
#check PowerNeighbours.Catalogue.two_pow_add_one
#check PowerNeighbours.Catalogue.two_pow_sub_one
#print axioms PowerNeighbours.simple_prime
#print axioms PowerNeighbours.plus_minus
#print axioms PowerNeighbours.exclude
#print axioms PowerNeighbours.Catalogue.two_pow_add_one
#print axioms PowerNeighbours.Catalogue.two_pow_sub_one
#print axioms PowerNeighbours.Catalogue.erdos_936_two_pow_add_one
#print axioms PowerNeighbours.Catalogue.erdos_936_two_pow_sub_one
