/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Jet bounds after two square roots, valid even when the order is exactly five. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SharedLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {k : ℕ} {p : Nat.Primes} {X Y : ℤ} {u v : PadicAlgCl p.val} {m : ℝ}

theorem twoNat (p : Nat.Primes) : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (δ p) := by
  simpa only [Nat.cast_ofNat] using two p

theorem split_square (f : RootsOf X u v) (hx : X ≠ 0) (hm : 5 ≤ ν p X) :
    let t := ν p X - 2*δ p
    (JExact (u^2) t (t-1) ∧ JExact (v^2-1) t (t-1)) ∨
    (JExact (v^2) t (t-1) ∧ JExact (u^2-1) t (t-1)) := by
  let W := 2*u^2-1
  have E : W^2-1 = -(X:PadicAlgCl p.val) := by
    dsimp [W]; linear_combination -f.equation
  have h := (exact_int p hx).neg
  rw [← E] at h
  have d := (two p).two_le
  have ht := JExact.two_of (two p)
  have e : ν p X - δ p - δ p = ν p X - 2*δ p := by ring
  rcases h.peel_sq_one (two p) (by linarith) (by linarith) with ⟨l,_⟩|⟨l,_⟩
  · have a := l.div_loss ht
    rw [e,show (W-1)/2 = u^2-1 by dsimp [W]; ring] at a
    refine Or.inr ⟨?_,a⟩
    rw [show v^2 = -(u^2-1) by linear_combination f.add]
    exact a.neg
  · have a := l.div_loss ht
    rw [e,show (W+1)/2 = u^2 by dsimp [W]; ring] at a
    refine Or.inl ⟨a,?_⟩
    rw [show v^2-1 = -(u^2) by linear_combination f.add]
    exact a.neg

theorem central_jet (h : JExact (u^2) (m-2*δ p) (m-2*δ p-1)) :
    JExact u ((m-2*δ p)/2) ((m-2*δ p)/2-(1+δ p)) := by
  have a := h.of_pow (twoNat p)
  rw [Nat.cast_ofNat,sub_sub] at a
  exact a

theorem side_jet (hm : 5 ≤ m) (h : JExact (u^2-1) (m-2*δ p) (m-2*δ p-1)) :
    JExact (u-1) (m-2*δ p-δ p) (m-2*δ p-δ p-1) ∨
    JExact (-u-1) (m-2*δ p-δ p) (m-2*δ p-δ p-1) := by
  have up := (two p).two_le
  rcases h.peel_sq_one (two p) (by linarith) (by linarith) with ⟨l,_⟩|⟨l,_⟩
  · exact .inl l
  · right
    rw [show -u-1 = -(u+1) by ring]
    exact l.neg

variable {w : PadicAlgCl p.val}

private theorem first_square (h : Inputs k X Y) (e : w^2 = (Y : PadicAlgCl p.val)) :
    JBound w 0 (-δ p) := by
  have a := exact_int p h.hy
  rw [← e] at a
  rcases order h.hy h.square p with low|high
  · have b := JBound.intCast (p:=p.val) Y
    rw [← e] at b
    have t : JExact (w^2) (ν p Y) (ν p Y-0) := (b.exact a.val).mono (by linarith)
    have z := t.of_pow (twoNat p)
    rw [Nat.cast_ofNat] at z
    exact z.bound.mono (by linarith) (by linarith)
  · rw [Nat.cast_ofNat] at high
    have z := a.of_pow (twoNat p)
    rw [Nat.cast_ofNat] at z
    exact z.bound.mono (by linarith) (by linarith)

private theorem unit_plus (hw : JBound w 0 (-δ p))
    (hu : VExact p.val ((w+1)*(w-1)) 0) : JExact (w+1) 0 (0-δ p) := by
  have a := hw.add_min JExact.one.bound
  have b := hw.sub_min JExact.one.bound
  have x := vExact_padVal (left_ne_zero_of_mul hu.ne)
  have lower := x.bound_iff.mp a.val
  have upper := hu.bound_iff.mp (x.bound.mul b.val)
  rw [min_self] at upper lower
  have eq : padVal (w+1) = 0 := by linarith
  rw [eq] at x
  exact (a.exact x).mono (le_min (by linarith) (by linarith [(marks p).1]))

theorem second_square (f : RootsOf X u v) (h : Inputs k X Y) (hm : ν p X = 0) :
    JExact u (-δ p/2) (-δ p/2-2*δ p) := by
  let W := 2*u^2-1
  have e : (W+1)*(W-1) = -(X:PadicAlgCl p.val) := by
    dsimp [W]; linear_combination -f.equation
  have t := (exact_int p h.hx).neg.val
  rw [← e,hm] at t
  have a := unit_plus (first_square h (f.square h)) t
  have b := JBound.natCast (p:=p.val) 2
  rw [Nat.cast_ofNat] at b
  have c : JExact (2:PadicAlgCl p.val) (δ p) (δ p-δ p) :=
    (b.exact (two p)).mono (by linarith)
  have z := a.div_loss c
  rw [show (W+1)/2 = u^2 by dsimp [W]; ring,zero_sub] at z
  have r := z.of_pow (twoNat p)
  rw [Nat.cast_ofNat] at r
  exact r.mono (by linarith)

end SharedLift
