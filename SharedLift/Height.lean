/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Height.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SharedLift.Arch
public import SharedLift.Pairs
import OAI.NumberTheory.Beal.Cyclic.Shape
import Brocard.Large
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A common spectral comparison for the two local profiles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SharedLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real
variable {k : ℕ} {X Y : ℤ} {s : Shape} {q w c e : ℝ}

theorem packet {u v : Qbar} (ok : Good s q X w c e) (f : RootsOf X u v)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Idx → ℝ, (∀ i, s.Local p q (σ (orientPair u v i) / σ 1) (d i) ∧
      s.padMin (σ (orientPair u v i)) (σ 1) ≤ 0) ∧
      (Fintype.card Idx : ℝ) * credit X w c e p ≤
        ∑ i, (d i + s.padMin (σ (orientPair u v i)) (σ 1)) := by
  obtain ⟨a,b,⟨j,k,y,z,L⟩,⟨l,m,r,t,M⟩,N⟩ := ok (f.map σ)
  let d (i : Idx) := if i.1 then (if i.2 then j else k) else (if i.2 then l else m)
  simp only [map_one,div_one]
  refine ⟨d,fun i => ⟨?_,pad_nonpositive s _ _⟩,?_⟩
  · rcases i with ⟨i₁,i₂⟩
    cases i₁ <;> cases i₂ <;> simp only [orientPair,d,Bool.false_eq_true,↓reduceIte,map_neg] <;>
      assumption
  · rw [Fintype.sum_prod_type]
    simp [Idx,orientPair,d]
    linarith only [L,M,N]

theorem credit_sum : HasPrimeSum (credit X w c e)
    (w/4*log X.natAbs - c*log 2 - e*log 3) :=
  (((HasPrimeSum.factorization X.natAbs).const_mul (w/4)).sub
    (HasPrimeSum.two.const_mul c)).sub (HasPrimeSum.three.const_mul e)

def expense (s : Shape) (q t c e : ℝ) :=
  max 0 (log (4*s.n) + budget q) + s.delta - log 4/t + 0.0001 + c*log 2 + e*log 3

theorem height (h : Inputs k X Y) (ok : Good s q X w c e) (lq : 1 < q)
    (big : 2^89 ≤ X.natAbs) (t : ℝ) (size : t = 4 ∨ t = 6)
    (arch : ∀ {z : ℂ}, 4*z^2*(1-z^2) = (X:ℂ) →
      log (‖z‖^((2:ℝ)/s.n)+‖(1:ℂ)‖^((2:ℝ)/s.n)) ≤
        log X.natAbs/t-log 4/t+0.0001) :
    (w/4-1/t)*log X.natAbs ≤ expense s q t c e := by
  obtain ⟨u,v,f⟩ := roots_exist X
  obtain ⟨y,hy⟩ := s.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := enclosure h f y
  have inside (i) : orientPair u v i / 1 ∈ R := by simpa only [div_one] using mem i
  have sg := credit_sum (X:=X) (w:=w) (c:=c) (e:=e)
  have ge := Brocard.spectral_input s y R (orientPair u v) (fun _ => 1)
    q (log X.natAbs/t-log 4/t+0.0001) (credit X w c e) (fun _ => 0)
    hy stable avoid inside lq sg.fin HasPrimeSum.zero.fin (by
      intro i σ
      rw [map_one]
      have E := congrArg σ (f.each i)
      simp only [map_mul,map_pow,map_one,map_ofNat,map_sub,map_intCast] at E
      exact arch E) (packet ok f) (by
      rw [HasPrimeSum.zero.eq]
      have a := log_le_log (by norm_num : (0:ℝ) < 2^89)
        (show (2:ℝ)^89 ≤ X.natAbs by exact_mod_cast big)
      rw [log_pow,Nat.cast_ofNat] at a
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
      rcases size with rfl|rfl <;> linarith only [a,log_two_gt_d9])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem (true,true)⟩
  have frame : log ((s.n:ℝ)*R.card/2) ≤ log (4*s.n) := by
    apply log_le_log
    · have hp := s.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 8 := by exact_mod_cast hcard
      cases s <;> norm_num [Shape.n] <;> linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget q))
  rw [sg.eq] at ge
  unfold expense
  rcases size with rfl|rfl <;> linarith only [ge,cmp]

end SharedLift
