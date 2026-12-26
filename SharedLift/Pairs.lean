/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Opposite ratios paired together for either the square or hexagonal comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SharedLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

def total (s : Shape) (q : ℝ) (p : Nat.Primes) (u : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ x y, s.Local p q u x ∧ s.Local p q (-u) y ∧
    g ≤ (x+s.padMin u 1) + (y+s.padMin (-u) 1)

variable {s : Shape} {q : ℝ} {p : Nat.Primes} {u : PadicAlgCl p.val} {g g' m D : ℝ}

theorem total.mono (h : total s q p u g) (e : g' ≤ g) : total s q p u g' := by
  obtain ⟨x,y,a,b,hg⟩ := h
  exact ⟨x,y,a,b,e.trans hg⟩

theorem total.flip (h : total s q p u g) : total s q p (-u) g := by
  obtain ⟨x,y,a,b,hg⟩ := h
  unfold total
  rw [neg_neg]
  exact ⟨y,x,b,a,by linarith⟩

theorem pad_explicit (s : Shape) (h : VExact p.val u m) :
    s.padMin u 1 = 2/s.n*min m 0 := by
  have v : VExact p.val (1 : PadicAlgCl p.val) 0 := VExact.one
  simp only [padMin,h.padVal,v.padVal]

theorem pad_nonpositive (s : Shape) (p : Nat.Primes) (u : PadicAlgCl p.val) :
    s.padMin u 1 ≤ 0 := by
  have v : VExact p.val (1 : PadicAlgCl p.val) 0 := VExact.one
  simp only [padMin,v.padVal]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_right ..)

theorem inactive (h : JExact u m (m-D)) (hd : 0 ≤ D)
    (lo : g ≤ -s.vd p.val) (hi : g ≤ s.vd p.val-s.wild p.val-D+|m|/s.n) :
    total s q p u (2*g + (4/s.n)*min m 0) := by
  refine ⟨g,g,.inactive h hd (le_min lo hi),.inactive h.neg hd (le_min lo hi),?_⟩
  rw [pad_explicit s h.val,pad_explicit s h.neg.val]
  exact le_of_eq (by ring)

theorem active (hm : 0 < m) (h : JExact (u-1) m (m-1))
    {x y : ℝ} (a : s.Local p q u x) (b : s.Local p q (-u) y) :
    total s q p u (x+y) := by
  have v := VExact.one.add_of_lt h.val.bound hm
  rw [add_sub_cancel] at v
  refine ⟨x,y,a,b,?_⟩
  rw [pad_explicit s v,pad_explicit s v.neg]
  simp

theorem side (h : JExact (u^2-1) (m-2*δ p) (m-2*δ p-1)) (hm : 5 ≤ m)
    (hit : ∀ {z : PadicAlgCl p.val},
      JExact (z-1) (m-2*δ p-δ p) (m-2*δ p-δ p-1) → total s q p z g) :
    total s q p u g := by
  rcases side_jet hm h with a|a
  · exact hit a
  · simpa only [neg_neg] using (hit a).flip

def credit (X : ℤ) (w d e : ℝ) (p : Nat.Primes) : ℝ :=
  w/4*ν p X - d*δ p - e*γ p

def Good (s : Shape) (q : ℝ) (X : ℤ) (w d e : ℝ) : Prop :=
  ∀ {p : Nat.Primes} {u v : PadicAlgCl p.val}, RootsOf X u v →
    ∃ a b, total s q p u a ∧ total s q p v b ∧ 4*credit X w d e p ≤ a+b

end SharedLift
