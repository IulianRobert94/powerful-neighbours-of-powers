/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and FifthFinite/NOTICE.
-/
module

public import FifthFinite.Finite02

/-!
Kernel-checked exclusion for an exact fifth power and a powerful neighbour.
In particular, this accounts for both orders with no coprimality hypotheses.
-/

public section
set_option autoImplicit false
namespace FifthFinite
open HigherPowerful.Sieve (terms tally_spec mem_root)

/-- Every powerful index up to the stated bound was tested, including 1. -/
theorem certificate :
    (terms 2 189500000 1 2 false).card = 29060 ∧
    ∀ u ∈ terms 2 189500000 1 2 false, hit u = 0 :=
  tally_spec (by decide) (by decide) (by decide) (by decide) (by decide) total

theorem exclude {x b : ℕ} (hx : 0 < x) (hb : 0 < b) (near : x^5+1 = b ∨ b+1 = x^5)
    (fb : IsKFull 2 b) (upper : x < 189500000) : False := by
  obtain ⟨u,hu,le,fu,hu'⟩ := pair_hit hx hb near fb upper
  have hz := certificate.2 u (mem_root.mpr ⟨hu,le,fu,fun _ hp _ => hp.two_le⟩)
  exact Nat.zero_ne_one (hz.symm.trans hu')

#print axioms FifthFinite.total
#print axioms FifthFinite.certificate
#print axioms FifthFinite.exclude

end FifthFinite
