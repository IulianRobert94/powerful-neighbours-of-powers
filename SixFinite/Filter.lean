/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import SixFinite.Residues
public import SixFinite.Tail
import Mathlib.Tactic.NormNum.Prime

/-!
Test the two possible neighbours. Each stage is only a necessary
condition and cannot discard a genuine pair. The tail has size at most
2^100 even at the upper boundary, since an even powerful integer is a
multiple of four. The shorter tail test often suffices.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SixFinite
open HigherPowerful.Sieve (Spectrum small small_spec modulus modulus_spec)

/-- Force a numerical argument before applying multiple tests to its value. -/
def bindNat (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y+1 => f (y+1)

theorem bindNat_eq (x : ℕ) (f : ℕ → Bool) : bindNat x f = f x := by
  cases x <;> rfl

def checkTail (n P : ℕ) (test : ℕ → Bool) : Bool :=
  bindNat (n.gcd P) fun d =>
    (n % d^2 == 0) && bindNat (n / n.gcd (d^103)) test

theorem checkTail_sound {n M P : ℕ} (h : Spectrum 0 M P) (hn : 0 < n)
    (hf : IsKFull 2 n) {test : ℕ → Bool} (ht : test (tail n P) = true) :
    checkTail n P test = true := by
  rw [checkTail,bindNat_eq,bindNat_eq,Nat.mod_eq_zero_of_dvd (square_divides h hn hf)]
  exact ht

def possible (large n : ℕ) : Bool :=
  Nat.ble 1 n && (n % (n.gcd small)^2 == 0) &&
    checkTail n modulus (fun r =>
      if Nat.ble r (2^80) then compatible r
      else checkTail n large compatible)

theorem possible_sound {n large : ℕ} (large_spec : Spectrum 0 1048576 large) (hn : 0 < n) (hl : n ≤ 2^102)
    (he : 2 ∣ n ∨ n ≤ 2^89) (hf : IsKFull 2 n) :
    possible large n = true := by
  have hn' : n < 2^103 := by omega
  rw [possible,Nat.ble_eq.mpr hn,Nat.mod_eq_zero_of_dvd (square_divides small_spec hn hf)]
  simp only [beq_self_eq_true,Bool.true_and]
  apply checkTail_sound modulus_spec hn hf
  split
  · next h =>
      apply compatible_of_shape
      exact tail_shape modulus_spec (by norm_num) hn hn' hf (Nat.ble_eq.mp h)
  · apply checkTail_sound large_spec hn hf
    apply compatible_of_shape
    exact tail_shape large_spec (by norm_num) hn hn' hf
      (large_tail_bound large_spec hn hl hf he)

def screenHit (large x : ℕ) : ℕ :=
  if possible large (x-1) || possible large (x+1) then 1 else 0

theorem screenPairHit {a b large : ℕ} (h : Spectrum 0 1048576 large) (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fb : IsKFull 2 b) (upper : a < 2^102) (even : 2 ∣ a → a < 2^89) :
    screenHit large a = 1 := by
  have h := possible_sound h hb (by omega) (by omega) fb
  rcases near with rfl | rfl <;> simp [screenHit,h]

end SixFinite
