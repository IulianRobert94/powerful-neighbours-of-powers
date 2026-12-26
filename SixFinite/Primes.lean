/-
Copyright 2026 Iulian Robert Andrei.
Portions adapted from Project 04 by Mingze Gao, copyright 2026 Mingze Gao.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import HigherPowerful.Product

/-!
Extends the prime test in Gao's HigherPowerful/Primes.lean to 2^20.
The smaller test is still sufficient to construct the auxiliary product.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SixFinite
open HigherPowerful.Sieve

def first : ℕ := 0xb7d179681be0a7a10ce608f14cffea50afd39a59245bffbdf693d70b90e9f5290e3f3207dfbb1a846ae30dd5a0d15624eb7bbf2afbd475edd69edb0e5ddc2aeb5527f60251e309b8ca6954052ecebde40c7f814e7a8e177184db0f824bcfa569b61e9feb556ac85cb3f9603d84d4027d5e50e4d87eea836597d939d5a417eb50cd1f89b1edad20531561e05ee10dfbd68f9888c7ec39e79b3ad7114ce5331fa90a6f89ab8848a2d994923d086ba0b993c32

theorem first_spec : Spectrum 0 1024 first := by
  have h := product_spec (test := prime) 10 0 (fun _ _ hn => prime_spec (by omega))
  rwa [show product prime 10 0 = first by decide +kernel] at h

def broad (n : ℕ) : Bool :=
  if Nat.ble 1024 n then n.gcd first == 1 else prime n

theorem broad_spec {n : ℕ} (hn : n < 1048576) : broad n = true ↔ n.Prime := by
  unfold broad
  by_cases h : 1024 ≤ n
  · simp only [Nat.ble_eq, h, ite_true, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      have hd := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hs : n.minFac < 1024 := by
        by_contra! hl
        have := Nat.pow_le_pow_left hl 2
        omega
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have hm := Nat.dvd_gcd (Nat.minFac_dvd n) ((first_spec.dvd_iff hp).mpr hs)
      exact hp.not_dvd_one (hg ▸ hm)
    · exact fun hp => (hp.coprime_iff_not_dvd.mpr (mt (first_spec.dvd_iff hp).mp
        (not_lt.mpr h))).gcd_eq_one
  · simp only [Nat.ble_eq, h, ite_false]
    exact prime_spec (by omega)

theorem all_spec : Spectrum 0 1048576 (product broad 20 0) :=
  product_spec 20 0 (fun _ _ h => broad_spec h)

end SixFinite
