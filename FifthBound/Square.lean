/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Flags.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Pairs
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The square shape when the order at two is zero or at least six. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FifthBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic
open SharedLift

namespace Square
def qS : ℝ := 63/25

variable {p : Nat.Primes} {u v : PadicAlgCl p.val} {X Y : ℤ} {m : ℝ}

private theorem short_rate :
    0.73076 ≤ score qS (Shape.square.weightLog true) 1 (4/5) := by
  simp [qS,score,weightLog]
  beal_num

private theorem long_rate :
    0.40514 ≤ score qS (Shape.square.weightLog false) 1 (4/5) := by
  simp [qS,score,weightLog]
  beal_num

private theorem unit (f : RootsOf X u v) (h : Inputs 5 X Y) (hm : ν p X = 0) :
    total .square qS p u (-9/2*δ p) := by
  have d := (marks p).1
  have dn : -δ p/2 ≤ 0 := by linarith
  apply (inactive (s:=Shape.square) (g := -7/4*δ p)
    (second_square f h hm) (by linarith) ?_ ?_).mono
  · rw [min_eq_left dn]
    norm_num [Shape.n]
    linarith
  · by_cases e : p.val = 2 <;> norm_num [vd,wild,Shape.n,δ,e]
  · rw [abs_of_nonpos dn]
    norm_num [vd,wild,Shape.n,δ]
    split <;> norm_num

private theorem central (hm : 5 ≤ m) (he : p.val = 2 → 6 ≤ m)
    (h : JExact (u^2) (m-2*δ p) (m-2*δ p-1)) :
    total .square qS p u (-2*δ p) := by
  have d := (marks p).1
  have dn : 0 ≤ (m-2*δ p)/2 := by linarith [(two p).two_le]
  apply (inactive (s:=Shape.square) (g := -δ p) (central_jet h) (by linarith) ?_ ?_).mono
  · rw [min_eq_right dn]
    simp
  · by_cases e : p.val = 2 <;> norm_num [vd,wild,Shape.n,δ,e]
  · rw [abs_of_nonneg dn]
    by_cases h2 : p.val = 2
    · norm_num [vd,wild,Shape.n,δ,h2]
      linarith [he h2]
    · norm_num [vd,wild,Shape.n,δ,h2]
      linarith

private theorem hit (hm : 5 ≤ m) (he : p.val = 2 → 6 ≤ m)
    (h : JExact (u-1) (m-2*δ p-δ p) (m-2*δ p-δ p-1)) :
    total .square qS p u (1.13590*m-7*δ p) := by
  have d := (marks p).1
  have ord : 0 ≤ m - 6*δ p := by
    by_cases e : p.val = 2
    · norm_num [δ,e]
      linarith [he e]
    · norm_num [δ,e]
      linarith
  have a : Shape.square.Local p qS u (2*δ p+0.73076*(m-6*δ p)) := by
    apply Local.scaled true (m-6*δ p) (4/5) 0.73076 (orient_flag h.bound true) _ ord
      (by norm_num) (by norm_num) _ _ short_rate
    all_goals by_cases e : p.val = 2 <;>
      norm_num [vd,vf,depth,wild,Shape.n,δ,e] at ord ⊢ <;> linarith
  have b : Shape.square.Local p qS (-u) (δ p+0.40514*(m-6*δ p)) := by
    apply Local.scaled false (m-6*δ p) (4/5) 0.40514 (orient_flag h.bound false) _ ord
      (by norm_num) (by norm_num) _ _ long_rate
    all_goals by_cases e : p.val = 2 <;>
      norm_num [vd,vf,depth,wild,Shape.n,δ,e] at ord ⊢ <;> linarith
  exact (active (by linarith [(two p).two_le]) h a b).mono (by linarith)

theorem good (h : Inputs 5 X Y) (sk : X.natAbs.factorization 2 ≠ 5) :
    Good .square qS X 1.13590 (9/4) 0 := by
  intro p u v f
  unfold SharedLift.credit
  rcases order h.hx h.high p with low|high
  · exact ⟨_,_,unit f h low,unit f.flip h low,by linarith⟩
  rw [Nat.cast_ofNat] at high
  have he : p.val = 2 → 6 ≤ ν p X := by
    intro hp
    unfold ν at high ⊢
    rw [hp] at high ⊢
    norm_cast at high ⊢
    omega
  have side' {a : PadicAlgCl p.val} (s : JExact (a^2-1) (ν p X-2*δ p) (ν p X-2*δ p-1)) :
      total .square qS p a (1.13590*ν p X - 7*δ p) :=
    side s high (hit high he)
  rcases split_square f h.hx high with ⟨c,s⟩|⟨c,s⟩
  · exact ⟨_,_,central high he c,side' s,by linarith⟩
  · exact ⟨_,_,side' s,central high he c,by linarith⟩

end Square
end FifthBound
