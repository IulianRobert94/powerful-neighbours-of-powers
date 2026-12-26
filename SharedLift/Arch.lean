/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Roots.lean and Quartic/Arch.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Data
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Galois enclosure and sharp control at infinity for the four ratios. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SharedLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real
variable {k : ℕ} {X Y : ℤ} {u v : Qbar}

theorem enclosure (h : Inputs k X Y) (f : RootsOf X u v) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ∀ i, orientPair u v i ∈ R := by
  classical
  let S := Finset.univ.image (orientPair u v)
  have belong (i : Idx) : orientPair u v i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have closed (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp ht
    have d := congrArg σ (f.each i)
    rw [e] at d
    simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,map_intCast] at d
    rcases f.classify _ d with hv|hv|hv|hv
    · rw [hv]; exact belong (true,true)
    · rw [hv]; exact belong (true,false)
    · rw [hv]; exact belong (false,true)
    · rw [hv]; exact belong (false,false)
  have safe (t : Qbar) (ht : t ∈ S) : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    have nz : 4*(orientPair u v i)^2*(1-(orientPair u v i)^2) ≠ 0 := by
      rw [f.each]; exact_mod_cast h.hx
    exact ⟨fun a => nz (by simp [a]),fun a => nz (by simp [a]),fun a => nz (by simp [a])⟩
  let R := S ∪ S.image Inv.inv
  have mem (t : Qbar) : t ∈ R ↔ t ∈ S ∨ t⁻¹ ∈ S := by simp [R,inv_eq_iff_eq_inv]
  have size : S.card ≤ 4 := Finset.card_image_le.trans (by simp [Idx])
  refine ⟨R,(Finset.card_union_le ..).trans
    ((Nat.add_le_add size (Finset.card_image_le.trans size)).trans (by decide)),?_,?_,
    fun i => (mem _).mpr (.inl (belong i))⟩
  · intro t ht σ
    have a : σ t ∈ R := by
      rcases (mem _).mp ht with a|a
      · exact (mem _).mpr (.inl (closed _ a σ))
      · exact (mem _).mpr (.inr (by rw [← map_inv₀]; exact closed _ a σ))
    exact ⟨fun _ => a,fun _ => by simpa only [mem,inv_inv,or_comm] using a⟩
  · intro t ht
    rcases (mem _).mp ht with a|a
    · exact safe _ a
    · obtain ⟨n₀,n₁,n₂⟩ := safe _ a
      exact ⟨by simpa using n₀,by simpa using n₁,fun j => n₂ (by simp [j])⟩

private theorem scaleH {M t : ℝ} (hm : 2^87 ≤ M) (h : t^2 ≤ M+t) :
    (t^2)^((1:ℝ)/6) + 1 ≤ 1.0001*M^((1:ℝ)/6) := by
  have mp : 0 < M := by linarith
  have le : t ≤ 0.00001*M := by
    by_contra! e
    have a : 100001 < t := by linarith
    have b := mul_lt_mul_of_pos_right a (by linarith : 0 < t)
    nlinarith only [h,b,e]
  have rt := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 20000^6)
    (show (20000:ℝ)^6 ≤ M by linarith) (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← rpow_natCast_mul (by norm_num),show ((6:ℕ):ℝ)*(1/6) = 1 by norm_num,rpow_one] at rt
  have b := Real.rpow_le_rpow (by positivity : 0 ≤ t^2)
    (show t^2 ≤ 1.00005^6*M by linarith) (by norm_num : (0:ℝ) ≤ 1/6)
  rw [Real.mul_rpow (by norm_num) mp.le,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1.00005),
    show ((6:ℕ):ℝ)*(1/6) = 1 by norm_num,rpow_one] at b
  linarith

theorem archH {z : ℂ} (e : 4*z^2*(1-z^2) = (X:ℂ)) (hx : 2^89 ≤ X.natAbs) :
    log (‖z‖^((2:ℝ)/hex.n)+‖(1:ℂ)‖^((2:ℝ)/hex.n)) ≤
      log X.natAbs/6-log 4/6+0.0001 := by
  have m : (2:ℝ)^89 ≤ X.natAbs := by exact_mod_cast hx
  have mp : (0:ℝ) < X.natAbs := by linarith
  have hi : (2:ℝ)^87 ≤ X.natAbs/4 := by linarith
  have z4 : 4*(z^2)^2 = 4*z^2-(X:ℂ) := by linear_combination -e
  have l := norm_sub_le (4*z^2) (X:ℂ)
  rw [← z4] at l
  norm_num [norm_mul,norm_pow] at l
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at l
  have b := scaleH (t:=‖z‖^2) hi (by linarith)
  have ident : ((‖z‖^2)^2)^((1:ℝ)/6) = ‖z‖^((2:ℝ)/hex.n) := by
    rw [← pow_mul,← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num [n]
  rw [ident] at b
  rw [norm_one,one_rpow]
  have y := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity),log_div mp.ne'
    (by norm_num)] at y
  linarith only [y,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]

private theorem scaleS {M t : ℝ} (hm : 2^87 ≤ M) (h : t^2 ≤ M+t) :
    (t^2)^((1:ℝ)/4) + 1 ≤ 1.0001*M^((1:ℝ)/4) := by
  have mp : 0 < M := by linarith
  have le : t ≤ 0.00001*M := by
    by_contra! e
    have a : 100001 < t := by linarith
    have b := mul_lt_mul_of_pos_right a (by linarith : 0 < t)
    nlinarith only [h,b,e]
  have rt := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 20000^4)
    (show (20000:ℝ)^4 ≤ M by linarith) (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← rpow_natCast_mul (by norm_num),show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,rpow_one] at rt
  have b := Real.rpow_le_rpow (by positivity : 0 ≤ t^2)
    (show t^2 ≤ 1.00005^4*M by linarith) (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow (by norm_num) mp.le,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1.00005),
    show ((4:ℕ):ℝ)*(1/4) = 1 by norm_num,rpow_one] at b
  linarith

theorem archS {z : ℂ} (e : 4*z^2*(1-z^2) = (X:ℂ)) (hx : 2^89 ≤ X.natAbs) :
    log (‖z‖^((2:ℝ)/Shape.square.n)+‖(1:ℂ)‖^((2:ℝ)/Shape.square.n)) ≤
      log X.natAbs/4-log 4/4+0.0001 := by
  have m : (2:ℝ)^89 ≤ X.natAbs := by exact_mod_cast hx
  have mp : (0:ℝ) < X.natAbs := by linarith
  have hi : (2:ℝ)^87 ≤ X.natAbs/4 := by linarith
  have z4 : 4*(z^2)^2 = 4*z^2-(X:ℂ) := by linear_combination -e
  have l := norm_sub_le (4*z^2) (X:ℂ)
  rw [← z4] at l
  norm_num [norm_mul,norm_pow] at l
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at l
  have b := scaleS (t:=‖z‖^2) hi (by linarith)
  have ident : ((‖z‖^2)^2)^((1:ℝ)/4) = ‖z‖^((2:ℝ)/Shape.square.n) := by
    rw [← pow_mul,← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num [n]
  rw [ident] at b
  rw [norm_one,one_rpow]
  have y := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity),log_div mp.ne'
    (by norm_num)] at y
  linarith only [y,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]

end SharedLift
