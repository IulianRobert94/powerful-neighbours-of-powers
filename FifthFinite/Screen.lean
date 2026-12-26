/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and FifthFinite/NOTICE.
-/
module

public import FifthFinite.Filter
public import FifthFinite.Products

/-! The concrete spectrum used by the fifth-power test. -/

@[expose] public section
set_option autoImplicit false
namespace FifthFinite

noncomputable def hit (a : ℕ) : ℕ := screenHit large a

theorem pair_hit {x b : ℕ} (hx : 0 < x) (hb : 0 < b) (near : x^5+1 = b ∨ b+1 = x^5)
    (fb : IsKFull 2 b) (upper : x < 189500000) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 189500000 ∧ IsKFull 2 u ∧ hit u = 1 :=
  screenPairHit large_spec hx hb near fb upper

end FifthFinite
