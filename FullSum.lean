/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import SixFull
public import HigherPowerfulFive

/-!
Extending Gao's sum theorem to both orders at least two.
The only additional endpoint is the mixed pair (2,6) in both orientations.
-/

public section
set_option autoImplicit false
namespace SixFull

theorem no_consecutive_of_sum {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : 8 ≤ a+b) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ IsKFull a n ∧ IsKFull b (n+1) := by
  rintro ⟨n,hn,f,g⟩
  rcases eq_or_lt_of_le ha with e|l
  · exact exclude (a:=n+1) (by omega) hn (Or.inr rfl) (g.mono (by omega)) (f.mono ha)
  rcases eq_or_lt_of_le hb with e|r
  · exact exclude hn (b:=n+1) (by omega) (Or.inl rfl) (f.mono (by omega)) (g.mono hb)
  exact _root_.no_consecutive_of_sum l r h ⟨n,hn,f,g⟩

private theorem next_exponent {n : ℕ} (hn : 0 < n) (f : IsKFull 2 n)
    (z : ¬ IsKFull 6 n) :
    ∃ k p, 2 ≤ k ∧ IsKFull k n ∧ Nat.Prime p ∧ p ∣ n ∧ n.factorization p = k := by
  classical
  have P : ∃ t : ℕ, ¬ IsKFull (t+1) n := ⟨5,z⟩
  let k := Nat.find P
  have z' : ¬ IsKFull (k+1) n := Nat.find_spec P
  have low : 2 ≤ k := by
    by_contra e
    exact z' (f.mono (by omega))
  have g : IsKFull k n := by
    have H := Nat.find_min P (show k-1 < k by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at H
    exact not_not.mp H
  rw [IsKFull.iff_full hn.ne'] at z'
  unfold OAI.NumberTheory.Beal.Full at z'
  push Not at z'
  obtain ⟨p,hp,d,v⟩ := z'
  have := g.full hn p hp d
  exact ⟨k,p,low,g,hp,d,by omega⟩

theorem two_exponents {n : ℕ} (hn : 0 < n) (f : IsKFull 2 n) (g : IsKFull 2 (n+1)) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ∣ n ∧ q ∣ n+1 ∧
      n.factorization p + (n+1).factorization q ≤ 7 := by
  obtain ⟨a,p,ha,fa,hp,d,h⟩ := next_exponent hn f
    (fun s => exclude hn (by omega) (Or.inl rfl) s g)
  obtain ⟨b,q,hb,fb,hq,e,k⟩ := next_exponent (by omega) g
    (fun s => exclude (by omega) hn (Or.inr rfl) s f)
  refine ⟨p,q,hp,hq,d,e,?_⟩
  rw [h,k]
  by_contra! L
  exact no_consecutive_of_sum ha hb L ⟨n,hn,fa,fb⟩

end SixFull

#check SixFull.no_consecutive_of_sum
#check SixFull.two_exponents
#print axioms no_consecutive_of_sum
#print axioms SixFull.no_consecutive_of_sum
#print axioms SixFull.two_exponents
