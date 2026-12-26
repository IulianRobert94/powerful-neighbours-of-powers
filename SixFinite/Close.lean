/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import SixFinite.Enumerate

/-!
The even branch starts with 2^6 already present, and the odd branch
starts at 3. The two sets of inputs are disjoint, including at the unit.
-/

public section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option Elab.async false
namespace SixFinite
open HigherPowerful.Sieve (terms mem_terms mem_root mass)
open Finset

@[expose] def EvenCertificate (w : ℕ → ℕ) : Prop :=
  node 6 (2^89-1) (tally w) 106 64 2 = 497052

@[expose] def OddCertificate (w : ℕ → ℕ) : Prop :=
  run 6 (2^102-1) 3 (tally w) = 610910

theorem even_cover {a : ℕ} (ha : 0 < a) (fa : IsKFull 6 a)
    (hu : a < 2^89) (he : 2 ∣ a) :
    ∃ t ∈ terms 6 (2^89-1) 64 2 true, a = 64*t := by
  obtain ⟨t,ht⟩ := fa 2 Nat.prime_two he
  change a = 64*t at ht
  refine ⟨t,(mem_terms (by decide : 0 < 64)).mpr ⟨by omega,by omega,?_⟩,ht⟩
  intro p hp hd
  refine ⟨hp.two_le,?_⟩
  by_cases h : p = 2
  · exact .inl ⟨rfl,h⟩
  · have hpa : p ∣ a := ht.symm ▸ (dvd_mul_of_dvd_right hd 64)
    have hpow : p^6 ∣ 64*t := ht ▸ fa p hp hpa
    exact .inr ((Nat.coprime_pow_primes 6 6 hp Nat.prime_two h).dvd_of_dvd_mul_left hpow)

private theorem node_tally_spec {w : ℕ → ℕ} {B count : ℕ} (hB : B < 131072^6)
    (hb : 64 ≤ B) (hf : B < 64*2^(106+1)) (hc : count < 2^32)
    (certificate : node 6 B (tally w) 106 64 2 = count) :
    (terms 6 B 64 2 true).card = count ∧
      ∀ t ∈ terms 6 B 64 2 true, w (64*t) = 0 := by
  rw [node_spec (by decide) hB (by decide) hb Nat.prime_two hf,mass] at certificate
  have zero : ∀ t ∈ terms 6 B 64 2 true, w (64*t) = 0 := by
    intro t ht
    have h := single_le_sum (f := fun x => tally w (64*x)) (fun _ _ => Nat.zero_le _) ht
    rw [certificate,tally] at h
    omega
  refine ⟨?_,zero⟩
  have e := sum_congr (s₁ := terms 6 B 64 2 true) (g := fun _ => 1)
      (f := fun t => tally w (64*t)) rfl (fun t ht => by simp [tally,zero t ht])
  rw [e] at certificate
  simpa using certificate

theorem even_result {w : ℕ → ℕ} (ok : EvenCertificate w) :
    (terms 6 (2^89-1) 64 2 true).card = 497052 ∧
      ∀ t ∈ terms 6 (2^89-1) 64 2 true, w (64*t) = 0 :=
  node_tally_spec (B := 2^89-1) (w := w) (count := 497052)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ok

theorem odd_result {w : ℕ → ℕ} (ok : OddCertificate w) :
    (terms 6 (2^102-1) 1 3 false).card = 610910 ∧
      ∀ a ∈ terms 6 (2^102-1) 1 3 false, w a = 0 :=
  tally_spec (B := 2^102-1) (w := w) (count := 610910) (k := 6) (start := 3)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ok

theorem covered {w : ℕ → ℕ} (okE : EvenCertificate w) (okO : OddCertificate w)
    {a : ℕ} (ha : 0 < a) (fa : IsKFull 6 a)
    (upper : a < 2^102) (even : 2 ∣ a → a < 2^89) : w a = 0 := by
  by_cases he : 2 ∣ a
  · obtain ⟨t,ht,rfl⟩ := even_cover ha fa (even he) he
    exact (even_result okE).2 t ht
  · apply (odd_result okO).2 a
    refine mem_root.mpr ⟨ha,by omega,fa,?_⟩
    intro p hp hd
    have := hp.two_le
    have : p ≠ 2 := fun e => he (e ▸ hd)
    omega

end SixFinite
