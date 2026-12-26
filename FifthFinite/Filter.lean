/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and FifthFinite/NOTICE.
-/
module

public import FifthFinite.Residues
public import FifthFinite.Tail
public import FifthFinite.Structure
import Mathlib.Tactic.NormNum.Prime

/-!
For each powerful u, test n = u and n = 5u, using each sign.
Only the residual supported on primes congruent to 1 modulo 10 is needed.
The screen is one-sided. Every genuine pair must leave a hit.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FifthFinite
open HigherPowerful.Sieve (small small_spec modulus modulus_spec)

/-- Force a numerical argument before applying multiple tests to its value. -/
def bindNat (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y+1 => f (y+1)

theorem bindNat_eq (x : ℕ) (f : ℕ → Bool) : bindNat x f = f x := by
  cases x <;> rfl

def checkTail (n P : ℕ) (test : ℕ → Bool) : Bool :=
  bindNat (n.gcd P) fun d =>
    (n % d^2 == 0) && bindNat (n / n.gcd (d^110)) test

theorem checkTail_sound {n M P : ℕ} (h : Coverage M P n) (hn : 0 < n)
    (hf : IsKFull 2 n) {test : ℕ → Bool} (ht : test (tail n P) = true) :
    checkTail n P test = true := by
  rw [checkTail,bindNat_eq,bindNat_eq,Nat.mod_eq_zero_of_dvd (square_divides h hn hf)]
  exact ht

def possible (large n : ℕ) : Bool :=
  (n % (n.gcd small)^2 == 0) &&
    checkTail n modulus (fun r =>
      if Nat.ble r (2^80) then compatible r
      else checkTail n large compatible)

theorem possible_sound {n large : ℕ}
    (cov : Coverage 5242880 large n) (hn : 0 < n) (hl : n < 2^110)
    (hf : IsKFull 2 n) : possible large n = true := by
  rw [possible,Nat.mod_eq_zero_of_dvd (square_divides (of_spectrum small_spec n) hn hf)]
  simp only [beq_self_eq_true,Bool.true_and]
  apply checkTail_sound (of_spectrum modulus_spec n) hn hf
  split
  · next h =>
      apply compatible_of_shape
      exact tail_shape (of_spectrum modulus_spec n) (by norm_num) hn hl hf (Nat.ble_eq.mp h)
  · apply checkTail_sound cov hn hf
    apply compatible_of_shape
    exact tail_shape cov (by norm_num) hn hl hf
      ((Nat.div_le_self n _).trans (hl.le.trans (by decide +kernel : 2^110 ≤ 5242880^5)))

def survives (large n b : ℕ) : Bool :=
  bindNat (residual n b) (possible large)

def atIndex (large n : ℕ) : Bool :=
  (Nat.ble 2 n && survives large n ((n-1)^5+1)) || survives large n ((n+1)^5-1)

def screenHit (large u : ℕ) : ℕ :=
  if atIndex large u || (Nat.ble (5*u) 189500000 && atIndex large (5*u)) then 1 else 0

theorem atIndex_sound {x n b large : ℕ} (h : Spectrum10 0 524288 large)
    (hx : 0 < x) (hb : 0 < b) (hn : 0 < n) (r : Relation x n b)
    (fb : IsKFull 2 b) (upper : x < 189500000) : atIndex large n = true := by
  have hs : survives large n b = true := by
    rw [survives,bindNat_eq]
    apply possible_sound _ (residual_pos _ hb) (residual_lt r hn hb upper)
    · exact fun p hp hd => (residual_spec r hn hb fb upper hp hd).2
    · exact of_progression h (fun p hp hd => (residual_spec r hn hb fb upper hp hd).1)
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,he⟩
  · have h2 := Nat.ble_eq.mpr (by omega : 2 ≤ x+1)
    simp [atIndex,h2,hs]
  · have h1 : (n+1)^5-1 = b := by omega
    simp [atIndex,h1,hs]

theorem screenPairHit {x b large : ℕ} (h : Spectrum10 0 524288 large)
    (hx : 0 < x) (hb : 0 < b) (near : x^5+1 = b ∨ b+1 = x^5)
    (fb : IsKFull 2 b) (upper : x < 189500000) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 189500000 ∧ IsKFull 2 u ∧ screenHit large u = 1 := by
  obtain ⟨n,hn,r⟩ := representation hx hb near
  have ha := atIndex_sound h hx hb hn r fb upper
  have le := (size r upper).1
  obtain ⟨u,hu,fu,e⟩ := split_index r fb hn
  refine ⟨u,hu,by omega,fu,?_⟩
  rcases e with rfl|e
  · simp [screenHit,ha]
  · rw [e] at le ha
    simp [screenHit,ha,Nat.ble_eq.mpr le]

end FifthFinite
