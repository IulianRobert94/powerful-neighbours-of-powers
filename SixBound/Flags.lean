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

/-! Local gains at an opposite pair, with slopes for contact orders 3, 4 and 6. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SixBound
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic
open SharedLift

def level : ℝ := 13/4

variable {p : Nat.Primes} {u : PadicAlgCl p.val} {g m D : ℝ}

private theorem background (h : JExact u m (m-D)) (hd : 0 ≤ D)
    (lo : g ≤ -γ p/2) (hi : g ≤ -γ p/2-D+|m|/3) :
    total .hex level p u (2*g+4/3*min m 0) := by
  apply (inactive (s:=Shape.hex) (g:=g) h hd ?_ ?_).mono
  · norm_num [Shape.n]
  all_goals by_cases e : p.val = 3 <;> norm_num [vd,wild,n,γ,e] at lo hi ⊢ <;> linarith

private theorem rate6_true :
    0.63535 ≤ score level (hex.weightLog true) 1 (5/6) := by
  simp [level,score,weightLog]
  beal_num

private theorem rate6_false :
    0.26928 ≤ score level (hex.weightLog false) 1 (5/6) := by
  simp [level,score,weightLog]
  beal_num

private theorem rate4_true :
    0.60788 ≤ score level (hex.weightLog true) 1 (3/4) := by
  simp [level,score,weightLog]
  beal_num

private theorem rate4_false :
    0.24841 ≤ score level (hex.weightLog false) 1 (3/4) := by
  simp [level,score,weightLog]
  beal_num

private theorem rate3_true :
    0.56856 ≤ score level (hex.weightLog true) 1 (2/3) := by
  simp [level,score,weightLog]
  beal_num

private theorem rate3_false :
    0.21853 ≤ score level (hex.weightLog false) 1 (2/3) := by
  simp [level,score,weightLog]
  beal_num

theorem long_contact (hm : 6 ≤ m) (h : JExact (u-1) m (m-1)) :
    total .hex level p u (0.9046*m - γ p) := by
  have a : hex.Local p level u (0.63535*m - 0.15*γ p) := by
    apply Local.scaled true (m-9/5*γ p) (5/6) 0.63535 (orient_flag h.bound true) _ _
      (by norm_num) (by norm_num) _ _ rate6_true
    all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3] <;> linarith
  have b : hex.Local p level (-u) (0.26928*m - 0.17*γ p) := by
    apply Local.scaled false (m-3/5*γ p) (5/6) 0.26928 (orient_flag h.bound false) _ _
      (by norm_num) (by norm_num) _ _ rate6_false
    all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3] <;> linarith
  exact (active (by linarith) h a b).mono (by linarith [(marks p).2.1])

theorem dyadic_contact (hp : p.val = 2) (hm : m = 3 ∨ 4 ≤ m)
    (h : JExact (u-1) m (m-1)) : total .hex level p u (0.9046*(m+3)-3.067) := by
  by_cases large : 6 ≤ m
  · have g : γ p = 0 := by norm_num [γ,hp]
    exact (long_contact large h).mono (by linarith)
  rcases hm with hm|hm
  · have a : hex.Local p level u (0.56856*m) := by
      apply Local.scaled true m (2/3) 0.56856 (orient_flag h.bound true) _ _
        (by norm_num) (by norm_num) _ _ rate3_true
      all_goals norm_num [vd,vf,depth,wild,n,hp] <;> linarith
    have b : hex.Local p level (-u) (0.21853*m) := by
      apply Local.scaled false m (2/3) 0.21853 (orient_flag h.bound false) _ _
        (by norm_num) (by norm_num) _ _ rate3_false
      all_goals norm_num [vd,vf,depth,wild,n,hp] <;> linarith
    exact (active (by linarith) h a b).mono (by linarith)
  · have a : hex.Local p level u (0.60788*m) := by
      apply Local.scaled true m (3/4) 0.60788 (orient_flag h.bound true) _ _
        (by norm_num) (by norm_num) _ _ rate4_true
      all_goals norm_num [vd,vf,depth,wild,n,hp] <;> linarith
    have b : hex.Local p level (-u) (0.24841*m) := by
      apply Local.scaled false m (3/4) 0.24841 (orient_flag h.bound false) _ _
        (by norm_num) (by norm_num) _ _ rate4_false
      all_goals norm_num [vd,vf,depth,wild,n,hp] <;> linarith
    exact (active (by linarith) h a b).mono (by linarith)

variable {v : PadicAlgCl p.val} {X Y : ℤ}

private theorem central (hm : 6 ≤ m)
    (h : JExact (u^2) (m-2*δ p) (m-2*δ p-1)) :
    total .hex level p u (-γ p-8/3*δ p) := by
  have up := (two p).two_le
  have lo := (marks p).1
  have x : 0 ≤ (m-2*δ p)/2 := by linarith
  apply (background (g := -γ p/2-4/3*δ p) (central_jet h) (by linarith)
    (by linarith) (by rw [abs_of_nonneg x]; linarith)).mono
  rw [min_eq_right x]
  linarith

private theorem hit (hm : 6 ≤ ν p X)
    (h : JExact (u-1) (ν p X-2*δ p-δ p) (ν p X-2*δ p-δ p-1)) :
    total .hex level p u (0.9046*ν p X-γ p-3.067*δ p) := by
  by_cases hp : p.val = 2
  · have hd : δ p = 1 := by simp [δ,hp]
    have hg : γ p = 0 := by norm_num [γ,hp]
    have disj : ν p X = 6 ∨ 7 ≤ ν p X := by
      unfold ν at hm ⊢
      norm_cast at hm ⊢
      omega
    apply (dyadic_contact hp _ h).mono
    · linarith
    rcases disj with e|e
    · left; linarith
    · right; linarith
  · have hd : δ p = 0 := by simp [δ,hp]
    exact (long_contact (by linarith) h).mono (by linarith)

private theorem on_support (f : RootsOf X u v) (hx : X ≠ 0) (hm : 6 ≤ ν p X) :
    ∃ a b, total .hex level p u a ∧ total .hex level p v b ∧
       0.9046 * ν p X - 2 * γ p - 4*1.434*δ p ≤ a+b := by
  have d := (marks p).1
  have hi : 5 ≤ ν p X := by linarith
  have side' {a : PadicAlgCl p.val} (s : JExact (a^2-1) (ν p X-2*δ p) (ν p X-2*δ p-1)) :
      total .hex level p a (0.9046*ν p X-γ p-3.067*δ p) :=
    side s hi (hit hm)
  rcases split_square f hx hi with ⟨c,s⟩|⟨c,s⟩
  · exact ⟨_,_,central hm c,side' s,by linarith⟩
  · exact ⟨_,_,side' s,central hm c,by linarith⟩

theorem off_support (f : RootsOf X u v) (h : Inputs 6 X Y) (hm : ν p X = 0) :
    total .hex level p u (-γ p-13/3*δ p) := by
  have d := (marks p).1
  have dn : -δ p/2 ≤ 0 := by linarith
  apply (background (g := -γ p/2-11/6*δ p) (second_square f h hm) (by linarith)
    (by linarith) (by rw [abs_of_nonpos dn]; linarith)).mono
  rw [min_eq_left dn]
  linarith

def Fee (X : ℤ) (c : ℝ) : Prop := 1.434 ≤ c ∧ (13/6 ≤ c ∨ 2 ∣ X.natAbs)

theorem good {c : ℝ} (h : Inputs 6 X Y) (s : Fee X c) :
    Good .hex level X 0.9046 c (1/2) := by
  intro p u v f
  have d := (marks p).1
  unfold SharedLift.credit
  rcases order h.hx h.high p with low|high
  · have due : 13/6 * δ p ≤ c * δ p := by
      rcases s.2 with large|even
      · exact mul_le_mul_of_nonneg_right large d
      have ne : p.val ≠ 2 := by
        intro he
        have k : 6 ≤ ν p X := by
          unfold ν
          exact_mod_cast h.high.full (by have := h.hx;omega) _ p.property (by rwa [he])
        linarith
      simp [δ,ne]
    exact ⟨_,_,off_support f h low,off_support f.flip h low,by linarith⟩
  · rw [Nat.cast_ofNat] at high
    obtain ⟨a,b,x,y,L⟩ := on_support f h.hx high
    exact ⟨a,b,x,y,by linarith only [L,mul_le_mul_of_nonneg_right s.1 d]⟩

end SixBound
