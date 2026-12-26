/-
Copyright 2026 Iulian Robert Andrei.
Portions adapted from Project 04 by Mingze Gao, copyright 2026 Mingze Gao.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import SixFinite.Primes
public import HigherPowerful.Coverage

/-!
Adaptation of HigherPowerful/{Compute,Blocks,Coverage,Tally}.lean.
The original finite sieve takes 16 dyadic steps. Here the sweep has
depth 17 and uses the extended primality test. The mathematical sets,
their decompositions and the root membership equivalence are imported.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SixFinite
open HigherPowerful.Sieve (mass terms mem_terms split_prime skip_composite)

@[expose] public section
def sweep (k B m : ℕ) (next : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, p =>
    if Nat.ble (m * p^k) B && broad p then next (m * p^k) p else 0
  | d+1, p =>
    if Nat.ble (m * p^k) B then
      sweep k B m next d p + sweep k B m next d (p + 2^d)
    else 0

def node (k B : ℕ) (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => w m
  | fuel+1, m, p =>
    (if Nat.ble (m*p) B then node k B w fuel (m*p) p else 0) +
      (w m + sweep k B m (node k B w fuel) 17 (p+1))

def run (k B start : ℕ) (w : ℕ → ℕ) : ℕ :=
  w 1 + sweep k B 1 (node k B w 106) 17 start

/-- Simultaneously count candidates and rule out a nonzero weight. -/
def tally (w : ℕ → ℕ) (x : ℕ) := 1 + 2^32 * w x

variable {k B p d n m s : ℕ} {w : ℕ → ℕ} {next : ℕ → ℕ → ℕ}

theorem pair_blocks (l r : ℕ) (ok : Nat.ble (m*p^k) B = true)
    (left : sweep k B m next d p = l)
    (right : sweep k B m next d (p+2^d) = r)
    (out : l + r = s) : sweep k B m next (d+1) p = s := by
  rw [sweep,ite_eq_left ok,left,right,out]

theorem enter_block (ok : (Nat.ble (m*p^k) B && broad p) = true)
    (child : next (m*p^k) p = s) : sweep k B m next 0 p = s := by
  rw [sweep,ite_eq_left ok,child]

theorem node_blocks (l r : ℕ)
    (extra : (if Nat.ble (m*p) B then node k B w n (m*p) p else 0) = l)
    (rest : sweep k B m (node k B w n) 17 (p+1) = r)
    (out : l + (w m + r) = s) :
    node k B w (n+1) m p = s := by
  rw [node,extra,rest,out]

theorem extra_block (ok : Nat.ble (m*p) B = true)
    (child : node k B w n (m*p) p = s) :
    (if Nat.ble (m*p) B then node k B w n (m*p) p else 0) = s := by
  rw [ite_eq_left ok,child]

theorem root_block (r : ℕ) (h : sweep k B 1 (node k B w 106) 17 p = r)
    (out : w 1 + r = s) : run k B p w = s := by
  rw [run,h,out]
end

noncomputable section
open Finset

variable {k B m p d n : ℕ} {free : Bool} {w : ℕ → ℕ}

private theorem mass_empty (hm : B < m) : mass k B w m p free = 0 := by
  apply sum_eq_zero
  intro t ht
  have ⟨ht0,le,_⟩ := (mem_terms (by omega : 0 < m)).mp ht
  exact (hm.not_ge ((Nat.le_mul_of_pos_right _ ht0).trans le)).elim

private theorem singleton_mass (hm : 0 < m) (hb : m ≤ B)
    (onlyOne : ∀ t ∈ terms k B m p free, t = 1) : mass k B w m p free = w m := by
  have he : terms k B m p free = {1} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨(mem_terms hm).mpr ⟨one_pos,by simpa,fun _ hp hd => (hp.not_dvd_one hd).elim⟩,
      onlyOne⟩
  simp [mass,he]

private theorem mass_stop (hm : 0 < m) (hb : m ≤ B) (cut : B < m*p^k) :
    mass k B w m p false = w m := by
  apply singleton_mass hm hb
  intro t ht
  have ⟨ht0,le,h⟩ := (mem_terms hm).mp ht
  by_contra hne
  have ⟨ge,alt⟩ := h _ (Nat.minFac_prime hne) (Nat.minFac_dvd t)
  have hd := alt.resolve_left (by simp)
  exact cut.not_ge ((Nat.mul_le_mul_left m
    ((Nat.pow_le_pow_left ge k).trans (Nat.le_of_dvd ht0 hd))).trans le)

private theorem short_stop (hm : 0 < m) (hb : m ≤ B) (cut : B < m*2) :
    mass k B w m p free = w m := by
  apply singleton_mass hm hb
  intro t ht
  have ⟨ht0,le,_⟩ := (mem_terms hm).mp ht
  by_contra hne
  exact cut.not_ge ((Nat.mul_le_mul_left m (show 2 ≤ t by omega)).trans le)

private theorem sweep_cut {next : ℕ → ℕ → ℕ} (cut : B < m*p^k) :
    sweep k B m next d p = 0 := by
  cases d <;> simp [sweep,Nat.ble_eq,not_le.mpr cut]

/-- Sweep invariant. The missing tail begins at exactly p + 2^d. -/
public theorem sweep_spec (hk : 0 < k) (hB : B < 131072^k)
    (hm : 0 < m) (hb : m ≤ B) (next : ℕ → ℕ → ℕ)
    (ih : ∀ q : ℕ, q.Prime → m*q^k ≤ B →
       next (m*q^k) q = mass k B w (m*q^k) q true) (d p : ℕ) :
    mass k B w m p false =
      sweep k B m next d p + mass k B w m (p+2^d) false := by
  have endcase (a e : ℕ) (cut : B < m*a^k) :
      mass k B w m a false =
        sweep k B m next e a + mass k B w m (a+2^e) false := by
    rw [sweep_cut cut,zero_add,mass_stop hm hb cut,
      mass_stop hm hb (cut.trans_le (Nat.mul_le_mul_left m
        (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)))]
  induction d generalizing p with
  | zero =>
    by_cases h : m*p^k ≤ B
    · have lt : p < 131072 := (Nat.pow_lt_pow_iff_left hk.ne').mp
        (((Nat.le_mul_of_pos_left _ hm).trans h).trans_lt hB)
      rw [sweep,pow_zero]
      by_cases hp : p.Prime
      · simp only [Nat.ble_eq,h,(broad_spec (show p < 1048576 from by omega)).mpr hp,Bool.and_true,ite_true,ih p hp h]
        exact split_prime hp hk hm
      · have hn : broad p = false := Bool.eq_false_iff.mpr (mt (broad_spec (show p < 1048576 from by omega)).mp hp)
        simp only [hn,Bool.and_false, Bool.false_eq_true, ite_false, zero_add]
        exact skip_composite hp hm
    · exact endcase _ _ (by omega)
  | succ d ind =>
    by_cases h : m*p^k ≤ B
    · rw [sweep,ite_eq_left (Nat.ble_eq.mpr h),ind p,ind (p+2^d)]
      rw [show p+2^(d+1) = p+2^d+2^d by rw [pow_succ]; omega]
      exact (Nat.add_assoc ..).symm
    · exact endcase _ _ (by omega)

private theorem complete_sweep (hk : 0 < k) (hB : B < 131072^k)
    (hm : 0 < m) (hb : m ≤ B) (next : ℕ → ℕ → ℕ)
    (ih : ∀ q : ℕ, q.Prime → m*q^k ≤ B →
       next (m*q^k) q = mass k B w (m*q^k) q true) (p : ℕ) :
    w m + sweep k B m next 17 p = mass k B w m p false := by
  have last : B < m*(p+2^17)^k :=
    hB.trans_le ((Nat.pow_le_pow_left (show 131072 ≤ p+2^17 by omega) k).trans
      (Nat.le_mul_of_pos_left _ hm))
  rw [sweep_spec hk hB hm hb next ih 17 p, mass_stop hm hb last, add_comm]

private theorem fuel_next {q : ℕ} (h : B < m*2^(n+2)) (hq : 2 ≤ q) :
    B < m*q*2^(n+1) := by
  rw [pow_succ',← mul_assoc] at h
  exact h.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hq))

public theorem node_spec (hk : 0 < k) (hB : B < 131072^k)
    (hm : 0 < m) (hb : m ≤ B) (hp : p.Prime) (fuel : B < m*2^(n+1)) :
    node k B w n m p = mass k B w m p true := by
  induction n generalizing m p with
  | zero =>
    rw [node,short_stop hm hb (by simpa using fuel)]
  | succ n ih =>
    rw [node,split_prime hp hk hm,ite_eq_left (rfl : true = true),pow_one]
    apply congrArg₂ Nat.add
    · by_cases le : m*p ≤ B
      · rw [ite_eq_left (Nat.ble_eq.mpr le)]
        exact ih (Nat.mul_pos hm hp.pos) le hp (fuel_next fuel hp.two_le)
      · rw [ite_eq_right (mt Nat.ble_eq.mp le),mass_empty (lt_of_not_ge le)]
    · apply complete_sweep hk hB hm hb
      intro q hq le
      exact ih (Nat.mul_pos hm (Nat.pow_pos hq.pos)) le hq
        (fuel_next fuel (hq.two_le.trans (Nat.le_self_pow hk.ne' q)))

public theorem run_spec (hk : 0 < k) (hpos : 0 < B) (hB : B < 131072^k)
    (hf : B < 2^107) (start : ℕ) (w : ℕ → ℕ) :
    run k B start w = ∑ t ∈ terms k B 1 start false, w t := by
  have e := complete_sweep (w := w) hk hB one_pos hpos (node k B w 106)
    (fun q hq le =>
      have hq0 : 0 < 1 * q^k := Nat.mul_pos one_pos (Nat.pow_pos hq.pos)
      node_spec hk hB hq0 le hq (hf.trans_le (Nat.le_mul_of_pos_left _ hq0))) start
  simpa only [run,mass,one_mul] using e

public section
open Finset

theorem tally_spec {k B start count : ℕ} {w : ℕ → ℕ}
    (hk : 0 < k) (hpos : 0 < B) (hB : B < 131072^k)
    (hf : B < 2^107) (hc : count < 2^32)
    (certificate : run k B start (tally w) = count) :
    (terms k B 1 start false).card = count ∧
      ∀ x ∈ terms k B 1 start false, w x = 0 := by
  rw [run_spec hk hpos hB hf] at certificate
  have zero : ∀ x ∈ terms k B 1 start false, w x = 0 := by
    intro x hx
    have h := single_le_sum (f := tally w) (fun _ _ => Nat.zero_le _) hx
    rw [certificate,tally] at h
    omega
  refine ⟨?_,zero⟩
  have e := sum_congr (s₁ := terms k B 1 start false) (g := fun _ => 1)
      (f := tally w) rfl (fun x hx => by simp [tally,zero x hx])
  rw [e] at certificate
  simpa using certificate
end

end
end SixFinite
