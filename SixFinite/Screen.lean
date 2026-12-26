/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import SixFinite.Filter
public import SixFinite.Products

/-! The concrete spectrum used by the order-six test. -/

@[expose] public section
set_option autoImplicit false
namespace SixFinite

def hit (a : ℕ) : ℕ := screenHit large a

theorem pair_hit {a b : ℕ} (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fb : IsKFull 2 b) (upper : a < 2^102) (even : 2 ∣ a → a < 2^89) : hit a = 1 :=
  screenPairHit large_spec hb near fb upper even

end SixFinite
