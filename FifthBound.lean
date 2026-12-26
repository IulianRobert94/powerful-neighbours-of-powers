/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Height
public import FifthBound.Square
public import FifthBound.Hexagon
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Both orders of the five-full versus powerful problem reduce to the same explicit interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FifthBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic
open SharedLift

open Real Hexagon Square
variable {X Y : ℤ}

private theorem strict_square : expense .square qS 4 (9/4) 0 <
    (1.13590/4-1/4)*(5*(log (45/32)+27*log 2)) := by
  unfold expense delta budget qS
  rw [max_def]
  split_ifs <;> norm_num [Shape.e,Shape.n] <;> beal_num

private theorem strict_hex : expense .hex qH 6 1.48237 (1/2) <
    (0.822537/4-1/6)*(5*(log (45/32)+27*log 2)) := by
  unfold expense delta budget qH
  rw [max_def]
  split_ifs <;> norm_num [Shape.e,Shape.n] <;> beal_num

theorem upper (h : Inputs 5 X Y) : X.natAbs < 188743680^5 := by
  by_contra! hbig
  have B : 2^89 ≤ X.natAbs := le_trans (by decide +kernel) hbig
  have L := log_le_log (by norm_num : (0:ℝ) < 188743680^5)
    (show (188743680:ℝ)^5 ≤ X.natAbs by exact_mod_cast hbig)
  rw [log_pow,Nat.cast_ofNat,show (188743680:ℝ) = 45/32*2^27 by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at L
  by_cases sk : X.natAbs.factorization 2 = 5
  · have H := height h (Hexagon.good h sk) (by norm_num [qH]) B 6 (.inr rfl)
      (fun a => archH a B)
    linarith only [strict_hex,L,H]
  · have H := height h (Square.good h sk) (by norm_num [qS]) B 4 (.inl rfl)
      (fun a => archS a B)
    linarith only [strict_square,L,H]

theorem both {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fa : IsKFull 5 a) (fb : IsKFull 2 b) :
    a < 188743680^5 := by
  have H (X Y : ℤ) (e : X.natAbs = a) (d : Y.natAbs = b) (q : X+Y=1) :
      a < 188743680^5 := by
    have h : Inputs 5 X Y := ⟨by omega,by omega,q,by rwa [e],by rwa [d]⟩
    rw [← e]
    exact upper h
  rcases near with a₁|b₁
  · exact H (-(a:ℤ)) b (by simp) (by simp) (by omega)
  · exact H a (-(b:ℤ)) (by simp) (by simp) (by omega)

theorem power_bound {x b : ℕ} (hx : 0 < x) (hb : 0 < b)
    (near : x^5+1 = b ∨ b+1 = x^5) (fb : IsKFull 2 b) : x < 188743680 := by
  have f : IsKFull 5 (x^5) := fun _ p d => pow_dvd_pow_of_dvd (p.dvd_of_dvd_pow d) 5
  have H := both (Nat.pow_pos hx) hb near f fb
  by_contra! e
  exact H.not_ge (Nat.pow_le_pow_left e 5)

end FifthBound

#print axioms SharedLift.height
#print axioms FifthBound.upper
#print axioms FifthBound.both
#print axioms FifthBound.power_bound
