/-
Copyright 2026 Iulian Robert Andrei.
Portions adapted from Project 04 by Mingze Gao, copyright 2026 Mingze Gao.
Distributed under the Apache License, Version 2.0. See LICENSE and FifthFinite/NOTICE.
-/
module

public import HigherPowerful.Residues
import Mathlib.Tactic.NormNum.Prime

/-!
Extra residue obstructions using the square and cube tests of
HigherPowerful/PowerTests.lean. They are necessary tests only.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace FifthFinite
open HigherPowerful.Sieve

def bad2 (x : ℕ) : Bool :=
  (Brocard.Sieve.test 1 1) x ||
  (Brocard.Sieve.test 1 2) x ||
  (Brocard.Sieve.test 1 3) x ||
  (Brocard.Sieve.test 1 5) x ||
  (Brocard.Sieve.test 1 6) x ||
  (Brocard.Sieve.test 1 9) x ||
  (Brocard.Sieve.test 1 11) x ||
  (Brocard.Sieve.test 1 14) x ||
  (Brocard.Sieve.test 1 15) x ||
  (Brocard.Sieve.test 1 18) x ||
  (Brocard.Sieve.test 1 20) x ||
  (Brocard.Sieve.test 1 21) x ||
  (Brocard.Sieve.test 1 23) x ||
  (Brocard.Sieve.test 1 26) x ||
  (Brocard.Sieve.test 1 29) x ||
  (Brocard.Sieve.test 1 30) x ||
  (Brocard.Sieve.test 1 33) x ||
  (Brocard.Sieve.test 1 39) x ||
  (Brocard.Sieve.test 1 41) x ||
  (Brocard.Sieve.test 1 44) x ||
  (Brocard.Sieve.test 1 48) x ||
  squareScreen x

theorem bad2_sound : Obstruction 2 bad2 := by
  have h3 : Obstruction 2 (Brocard.Sieve.test 1 1) := square_test (by norm_num)
  have h5 : Obstruction 2 (Brocard.Sieve.test 1 2) := square_test (by norm_num)
  have h7 : Obstruction 2 (Brocard.Sieve.test 1 3) := square_test (by norm_num)
  have h11 : Obstruction 2 (Brocard.Sieve.test 1 5) := square_test (by norm_num)
  have h13 : Obstruction 2 (Brocard.Sieve.test 1 6) := square_test (by norm_num)
  have h19 : Obstruction 2 (Brocard.Sieve.test 1 9) := square_test (by norm_num)
  have h23 : Obstruction 2 (Brocard.Sieve.test 1 11) := square_test (by norm_num)
  have h29 : Obstruction 2 (Brocard.Sieve.test 1 14) := square_test (by norm_num)
  have h31 : Obstruction 2 (Brocard.Sieve.test 1 15) := square_test (by norm_num)
  have h37 : Obstruction 2 (Brocard.Sieve.test 1 18) := square_test (by norm_num)
  have h41 : Obstruction 2 (Brocard.Sieve.test 1 20) := square_test (by norm_num)
  have h43 : Obstruction 2 (Brocard.Sieve.test 1 21) := square_test (by norm_num)
  have h47 : Obstruction 2 (Brocard.Sieve.test 1 23) := square_test (by norm_num)
  have h53 : Obstruction 2 (Brocard.Sieve.test 1 26) := square_test (by norm_num)
  have h59 : Obstruction 2 (Brocard.Sieve.test 1 29) := square_test (by norm_num)
  have h61 : Obstruction 2 (Brocard.Sieve.test 1 30) := square_test (by norm_num)
  have h67 : Obstruction 2 (Brocard.Sieve.test 1 33) := square_test (by norm_num)
  have h79 : Obstruction 2 (Brocard.Sieve.test 1 39) := square_test (by norm_num)
  have h83 : Obstruction 2 (Brocard.Sieve.test 1 41) := square_test (by norm_num)
  have h89 : Obstruction 2 (Brocard.Sieve.test 1 44) := square_test (by norm_num)
  have h97 : Obstruction 2 (Brocard.Sieve.test 1 48) := square_test (by norm_num)
  exact h3
    |>.join h5 |>.join h7 |>.join h11 |>.join h13 |>.join h19 |>.join h23 |>.join h29 |>.join h31 |>.join h37 |>.join h41 |>.join h43 |>.join h47 |>.join h53 |>.join h59 |>.join h61 |>.join h67 |>.join h79 |>.join h83 |>.join h89 |>.join h97 |>.join squareScreen_sound

def bad3 (x : ℕ) : Bool :=
  (cube 2) x ||
  (cube 4) x ||
  (cube 10) x ||
  (cube 12) x ||
  (cube 14) x ||
  (cube 20) x ||
  (cube 24) x ||
  (cube 26) x ||
  (cube 34) x ||
  (cube 36) x ||
  (cube 42) x ||
  (cube 46) x ||
  (cube 50) x ||
  (cube 54) x ||
  (cube 60) x ||
  (cube 64) x ||
  cubeScreen x

theorem bad3_sound : Obstruction 3 bad3 := by
  have h7 : Obstruction 3 (cube 2) := cube_test (by norm_num)
  have h13 : Obstruction 3 (cube 4) := cube_test (by norm_num)
  have h31 : Obstruction 3 (cube 10) := cube_test (by norm_num)
  have h37 : Obstruction 3 (cube 12) := cube_test (by norm_num)
  have h43 : Obstruction 3 (cube 14) := cube_test (by norm_num)
  have h61 : Obstruction 3 (cube 20) := cube_test (by norm_num)
  have h73 : Obstruction 3 (cube 24) := cube_test (by norm_num)
  have h79 : Obstruction 3 (cube 26) := cube_test (by norm_num)
  have h103 : Obstruction 3 (cube 34) := cube_test (by norm_num)
  have h109 : Obstruction 3 (cube 36) := cube_test (by norm_num)
  have h127 : Obstruction 3 (cube 42) := cube_test (by norm_num)
  have h139 : Obstruction 3 (cube 46) := cube_test (by norm_num)
  have h151 : Obstruction 3 (cube 50) := cube_test (by norm_num)
  have h163 : Obstruction 3 (cube 54) := cube_test (by norm_num)
  have h181 : Obstruction 3 (cube 60) := cube_test (by norm_num)
  have h193 : Obstruction 3 (cube 64) := cube_test (by norm_num)
  exact h7
    |>.join h13 |>.join h31 |>.join h37 |>.join h43 |>.join h61 |>.join h73 |>.join h79 |>.join h103 |>.join h109 |>.join h127 |>.join h139 |>.join h151 |>.join h163 |>.join h181 |>.join h193 |>.join cubeScreen_sound


def compatible (r : ℕ) : Bool := !(bad2 r && bad3 r)

theorem compatible_of_shape {r : ℕ} (h : (∃ x : ℕ, r = x^2) ∨ ∃ y : ℕ, r = y^3) :
    compatible r = true := by
  rcases h with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [compatible,bad2_sound x]
    rfl
  · rw [compatible,bad3_sound y,Bool.and_false]
    rfl

end FifthFinite
