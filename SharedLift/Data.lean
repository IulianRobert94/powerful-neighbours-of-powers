/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Quartic.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An algebraic packet from two successive quadratic lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SharedLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

abbrev Idx := Bool × Bool

structure Inputs (k : ℕ) (X Y : ℤ) : Prop where
  hx : X ≠ 0
  hy : Y ≠ 0
  sum : X+Y=1
  high : IsKFull k X.natAbs
  square : IsKFull 2 Y.natAbs

structure RootsOf {K : Type*} [Field K] (X : ℤ) (u v : K) : Prop where
  add : u^2+v^2 = 1
  product : 4*u^2*v^2 = X

def orientPair {K : Type*} [Neg K] (u v : K) (i : Idx) :=
  if i.1 then (if i.2 then u else -u) else (if i.2 then v else -v)

variable {K L : Type*} [Field K] [Field L] {X Y : ℤ} {u v : K}

theorem roots_exist (X : ℤ) : ∃ u v : Qbar, RootsOf X u v := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1-(X:Qbar)) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1+w)/2) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((1-w)/2) (by decide : 0 < 2)
  refine ⟨a,b,by constructor <;> rw [ha,hb] <;> first | ring1 | linear_combination -hw⟩

namespace RootsOf

variable (f : RootsOf X u v)
include f

theorem flip : RootsOf X v u := by
  constructor
  · rw [add_comm]; exact f.add
  · rw [mul_right_comm]; exact f.product

theorem map (σ : K →+* L) : RootsOf X (σ u) (σ v) := by
  constructor
  · rw [← map_pow,← map_pow,← map_add,f.add,map_one]
  · have h := congrArg σ f.product
    simpa only [map_mul,map_pow,map_ofNat,map_intCast] using h

theorem square [CharZero K] {k : ℕ} (h : Inputs k X Y) : (2*u^2-1)^2 = (Y:K) := by
  have sm : (X:K)+Y = 1 := by exact_mod_cast h.sum
  linear_combination 4*u^2*f.add - f.product - sm

theorem equation : 4*u^2*(1-u^2) = (X:K) := by
  rw [show 1-u^2 = v^2 by linear_combination -f.add,f.product]

theorem each (i : Idx) :
    4*(orientPair u v i)^2*(1-(orientPair u v i)^2) = (X:K) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [orientPair,Bool.false_eq_true,↓reduceIte,neg_sq] <;>
    first | exact f.equation | exact f.flip.equation

theorem avoid [CharZero K] (hx : X ≠ 0) : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1 := by
  have nz : 4*u^2*(1-u^2) ≠ 0 := by rw [f.equation];exact_mod_cast hx
  refine ⟨fun h => nz ?_,fun h => nz ?_,fun h => nz ?_⟩ <;> simp [h]

theorem classify [CharZero K] (z : K) (h : 4*z^2*(1-z^2) = (X:K)) :
    z = u ∨ z = -u ∨ z = v ∨ z = -v := by
  have p : (z^2-u^2)*(z^2-v^2) = 0 := by
    have e : (4:K)*(z^2-u^2)*(z^2-v^2) = 0 := by
      linear_combination -h+f.product-4*z^2*f.add
    rw [mul_assoc] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  rcases mul_eq_zero.mp p with z|z
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp z) with q|q
    · exact .inl q
    · exact .inr (.inl q)
  · exact .inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp z)))

end RootsOf
end SharedLift
