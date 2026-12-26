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

/-! The hexagonal shape at the remaining order, with an explicit dyadic contribution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FifthBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic
open SharedLift

namespace Hexagon
def qH : ℝ := 339/100

variable {p : Nat.Primes} {u v : PadicAlgCl p.val} {X Y : ℤ} {m : ℝ}

private theorem short_rate :
    0.619477 ≤ score qH (hex.weightLog true) 1 (4/5) := by
  simp [qH,score,weightLog]
  beal_num

private theorem long_rate :
    0.269727 ≤ score qH (hex.weightLog false) 1 (4/5) := by
  simp [qH,score,weightLog]
  beal_num

private theorem short_two :
    0.450377 ≤ score qH (hex.weightLog true) 1 (1/2) := by
  simp [qH,score,weightLog]
  beal_num

private theorem long_two :
    0.141238 ≤ score qH (hex.weightLog false) 1 (1/2) := by
  simp [qH,score,weightLog]
  beal_num

private theorem unit (f : RootsOf X u v) (h : Inputs 5 X Y) (hm : ν p X = 0)
    (hp : p.val ≠ 2) : total .hex qH p u (-γ p) := by
  have a := second_square f h hm
  have de : δ p = 0 := by simp [δ,hp]
  rw [de] at a
  apply (inactive (s:=Shape.hex) (g := -γ p/2) a (by norm_num) ?_ ?_).mono
  · norm_num [Shape.n]
    linarith
  all_goals by_cases e : p.val = 3 <;> norm_num [vd,wild,Shape.n,e,γ]

private theorem central (hm : 5 ≤ m)
    (h : JExact (u^2) (m-2*δ p) (m-2*δ p-1)) :
    total .hex qH p u (-γ p-1/3-8/3*δ p) := by
  have d := (marks p).1
  have dn : 0 ≤ (m-2*δ p)/2 := by linarith [(two p).two_le]
  apply (inactive (s:=Shape.hex) (g := -γ p/2-1/6-4/3*δ p)
    (central_jet h) (by linarith) ?_ ?_).mono
  · rw [min_eq_right dn]
    norm_num [Shape.n]
    linarith
  · by_cases e : p.val = 3 <;> norm_num [vd,wild,Shape.n,e,γ] <;> linarith
  · rw [abs_of_nonneg dn]
    by_cases e : p.val = 3 <;> norm_num [vd,wild,Shape.n,e,γ] <;> linarith

private theorem regular (hm : 5 ≤ m) (h : JExact (u-1) m (m-1)) :
    total .hex qH p u (0.889204*m-γ p) := by
  have a : hex.Local p qH u (0.619477*m-0.17*γ p) := by
    apply Local.scaled true (m-15/8*γ p) (4/5) 0.619477 (orient_flag h.bound true) _ _
      (by norm_num) (by norm_num) _ _ short_rate
    all_goals by_cases e : p.val = 3 <;>
      norm_num [vd,vf,depth,wild,Shape.n,γ,e] <;> linarith
  have b : hex.Local p qH (-u) (0.269727*m-0.17*γ p) := by
    apply Local.scaled false (m-5/8*γ p) (4/5) 0.269727 (orient_flag h.bound false) _ _
      (by norm_num) (by norm_num) _ _ long_rate
    all_goals by_cases e : p.val = 3 <;>
      norm_num [vd,vf,depth,wild,Shape.n,γ,e] <;> linarith
  exact (active (by linarith) h a b).mono (by linarith [(marks p).2.1])

private theorem dyadic (hp : p.val = 2) (hm : m = 2) (h : JExact (u-1) m (m-1)) :
    total .hex qH p u 1.183230 := by
  have a : hex.Local p qH u (0.450377*2) := by
    apply Local.scaled true 2 (1/2) 0.450377 (orient_flag h.bound true) _ _
      (by norm_num) (by norm_num) _ _ short_two
    all_goals norm_num [vd,vf,depth,wild,Shape.n,hp,hm]
  have b : hex.Local p qH (-u) (0.141238*2) := by
    apply Local.scaled false 2 (1/2) 0.141238 (orient_flag h.bound false) _ _
      (by norm_num) (by norm_num) _ _ long_two
    all_goals norm_num [vd,vf,depth,wild,Shape.n,hp,hm]
  exact (active (by linarith) h a b).mono (by norm_num)

private theorem hit (hm : 5 ≤ m) (he : p.val = 2 → m = 5)
    (h : JExact (u-1) (m-2*δ p-δ p) (m-2*δ p-δ p-1)) :
    total .hex qH p u (0.889204*m-γ p-3.2628*δ p) := by
  by_cases hp : p.val = 2
  · have de : δ p = 1 := by simp [δ,hp]
    exact (dyadic hp (by linarith [he hp]) h).mono (by linarith [he hp,(marks p).2.1])
  · have de : δ p = 0 := by simp [δ,hp]
    exact (regular (by linarith) h).mono (by linarith)

theorem good (h : Inputs 5 X Y) (sk : X.natAbs.factorization 2 = 5) :
    Good .hex qH X 0.822537 1.48237 (1/2) := by
  intro p u v f
  unfold SharedLift.credit
  have he : p.val = 2 → ν p X = 5 := by
    intro hp
    norm_num [ν,hp,sk]
  have d := (marks p).1
  rcases order h.hx h.high p with low|high
  · have ne : p.val ≠ 2 := fun hp => by linarith [he hp]
    exact ⟨_,_,unit f h low ne,unit f.flip h low ne,by linarith⟩
  rw [Nat.cast_ofNat] at high
  have side' {a : PadicAlgCl p.val} (s : JExact (a^2-1) (ν p X-2*δ p) (ν p X-2*δ p-1)) :
      total .hex qH p a (0.889204*ν p X-γ p-3.2628*δ p) :=
    side s high (hit high he)
  rcases split_square f h.hx high with ⟨c,s⟩|⟨c,s⟩
  · exact ⟨_,_,central high c,side' s,by linarith⟩
  · exact ⟨_,_,side' s,central high c,by linarith⟩

end Hexagon
end FifthBound
