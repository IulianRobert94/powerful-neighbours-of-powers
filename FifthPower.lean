/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FifthBound
public import FifthFinite

/-! No positive integral fifth power has a positive powerful neighbour. -/

public section
set_option autoImplicit false
namespace FifthPower

theorem exclude {x b : ℕ} (hx : 0 < x) (hb : 0 < b) (near : x^5+1 = b ∨ b+1 = x^5)
    (fb : IsKFull 2 b) : False :=
  FifthFinite.exclude hx hb near fb ((FifthBound.power_bound hx hb near fb).trans (by decide))

theorem no_pair :
    ¬ ∃ x b : ℕ, 0 < x ∧ 0 < b ∧ (x^5+1 = b ∨ b+1 = x^5) ∧ IsKFull 2 b := by
  rintro ⟨x,b,hx,hb,e,f⟩
  exact exclude hx hb e f

theorem simple_prime {x b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (near : x^5+1 = b ∨ b+1 = x^5) :
    ∃ p, Nat.Prime p ∧ p ∣ b ∧ b.factorization p = 1 := by
  have u : ¬ IsKFull 2 b := exclude hx hb near
  rw [IsKFull.iff_full hb.ne'] at u
  unfold OAI.NumberTheory.Beal.Full at u
  push Not at u
  obtain ⟨p,hp,d,hk⟩ := u
  have t : 1 ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb.ne').mp (by simpa using d)
  exact ⟨p,hp,d,by omega⟩

theorem plus {x : ℕ} (hx : 0 < x) :
    ∃ p, Nat.Prime p ∧ p ∣ x^5+1 ∧ (x^5+1).factorization p = 1 :=
  simple_prime hx (by omega) (.inl rfl)

theorem minus {x : ℕ} (hx : 1 < x) :
    ∃ p, Nat.Prime p ∧ p ∣ x^5-1 ∧ (x^5-1).factorization p = 1 := by
  have : 1 < x^5 := one_lt_pow₀ hx (by decide)
  exact simple_prime (x:=x) (by omega) (by omega) (.inr (by omega))

end FifthPower

#check FifthPower.no_pair
#check FifthPower.simple_prime
#print axioms FifthPower.exclude
#print axioms FifthPower.no_pair
#print axioms FifthPower.simple_prime
#print axioms FifthPower.plus
#print axioms FifthPower.minus
