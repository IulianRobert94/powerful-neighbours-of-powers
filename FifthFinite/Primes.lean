/-
Copyright 2026 Iulian Robert Andrei.
Portions adapted from Project 04 by Mingze Gao, copyright 2026 Mingze Gao.
Distributed under the Apache License, Version 2.0. See LICENSE and FifthFinite/NOTICE.
-/
module

public import HigherPowerful.Product

/-!
Extends the prime test in Gao's HigherPowerful/Primes.lean to 2^24.
The smaller test is still sufficient to construct the auxiliary product.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace FifthFinite
open HigherPowerful.Sieve

def first : ℕ := 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76

theorem first_spec : Spectrum 0 4096 first := by
  have h := product_spec (test := prime) 12 0 (fun _ _ hn => prime_spec (by omega))
  rwa [show product prime 12 0 = first by decide +kernel] at h

def broad (n : ℕ) : Bool :=
  if Nat.ble 4096 n then n.gcd first == 1 else prime n

theorem broad_spec {n : ℕ} (hn : n < 16777216) : broad n = true ↔ n.Prime := by
  unfold broad
  by_cases h : 4096 ≤ n
  · simp only [Nat.ble_eq, h, ite_true, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      have hd := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hs : n.minFac < 4096 := by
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

/-- Only indices yielding primes congruent to 1 modulo 10 are relevant here. -/
def product10 : ℕ → ℕ → ℕ
  | 0, a => if broad (10*a+1) then 10*a+1 else 1
  | d+1, a => product10 d a * product10 d (a+2^d)

def Spectrum10 (a b P : ℕ) : Prop :=
  0 < P ∧ ∀ p : ℕ, p.Prime → p%10 = 1 →
    P.factorization p = if a ≤ p/10 ∧ p/10 < b then 1 else 0

theorem product10_spec (d a : ℕ) (bound : a + 2^d ≤ 524288) :
    Spectrum10 a (a+2^d) (product10 d a) := by
  induction d generalizing a with
  | zero =>
    rw [product10, pow_zero]
    rw [pow_zero] at bound
    have hg : broad (10*a+1) = true ↔ (10*a+1).Prime := broad_spec (by omega)
    by_cases h : (10*a+1).Prime
    · rw [ite_eq_left (hg.mpr h)]
      refine ⟨h.pos, fun p _ hm => ?_⟩
      rw [h.factorization, Finsupp.single_apply]
      split_ifs <;> omega
    · rw [ite_eq_right (mt hg.mp h)]
      refine ⟨one_pos, fun p hp hm => ?_⟩
      rw [Nat.factorization_one,Finsupp.zero_apply]
      have hne : 10*a+1 ≠ p := fun e => h (e ▸ hp)
      split_ifs <;> omega
  | succ d ih =>
    rw [pow_succ] at bound ⊢
    have hl := ih a (by omega)
    have hr := ih (a+2^d) (by omega)
    rw [product10]
    refine ⟨Nat.mul_pos hl.1 hr.1, fun p hp hm => ?_⟩
    rw [Nat.factorization_mul hl.1.ne' hr.1.ne',Finsupp.add_apply,
        hl.2 p hp hm,hr.2 p hp hm]
    split_ifs <;> omega

theorem all_spec : Spectrum10 0 524288 (product10 19 0) :=
  product10_spec 19 0 (by decide)

end FifthFinite
