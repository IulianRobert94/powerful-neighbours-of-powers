/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Height
public import SixBound.Flags
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Parity-sensitive height for the order-six endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SixBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real SharedLift
variable {X Y : ℤ} {c : ℝ}

theorem cutoff (h : Inputs 6 X Y) (s : Fee X c) (r : ℕ) (hr : 89 ≤ r)
    (strict : SharedLift.expense .hex level 6 c (1/2) < (0.9046/4-1/6)*(r*log 2)) :
    X.natAbs < 2^r := by
  by_contra! a
  have B := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hr).trans a
  have l := log_le_log (by positivity : (0:ℝ) < 2^r)
    (show (2:ℝ)^r ≤ X.natAbs by exact_mod_cast a)
  rw [log_pow] at l
  have H := SharedLift.height h (good h s) (by norm_num [level]) B 6 (.inr rfl)
    (fun z => archH z B)
  linarith only [l,H,strict]

theorem upper (h : Inputs 6 X Y) : X.natAbs < 2^102 := by
  apply cutoff h (c:=13/6) ⟨by norm_num,Or.inl le_rfl⟩ 102 (by decide)
  unfold SharedLift.expense delta budget level
  rw [max_def]
  split_ifs <;> norm_num [Shape.e,Shape.n] <;> beal_num

theorem even_upper (h : Inputs 6 X Y) (he : 2 ∣ X.natAbs) : X.natAbs < 2^89 := by
  apply cutoff h (c:=1.434) ⟨le_rfl,Or.inr he⟩ 89 le_rfl
  unfold SharedLift.expense delta budget level
  rw [max_def]
  split_ifs <;> norm_num [Shape.e,Shape.n] <;> beal_num

theorem both {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fa : IsKFull 6 a) (fb : IsKFull 2 b) :
    a < 2^102 ∧ (2 ∣ a → a < 2^89) := by
  have H (X Y : ℤ) (e : X.natAbs = a) (d : Y.natAbs = b) (q : X+Y=1) :
      a < 2^102 ∧ (2 ∣ a → a < 2^89) := by
    have h : Inputs 6 X Y := ⟨by omega,by omega,q,by rwa [e],by rwa [d]⟩
    rw [← e]
    exact ⟨upper h,even_upper h⟩
  rcases near with a₁|b₁
  · exact H (-(a:ℤ)) b (by simp) (by simp) (by omega)
  · exact H a (-(b:ℤ)) (by simp) (by simp) (by omega)

end SixBound

#print axioms SixBound.upper
#print axioms SixBound.even_upper
#print axioms SixBound.both
