/-
Copyright 2026 Iulian Robert Andrei.
Distributed under the Apache License, Version 2.0. See LICENSE and SixFinite/NOTICE.
-/
module

public import SixFinite.Close
public import SixFinite.Even14
public import SixFinite.Odd17

/-!
Kernel-checked exclusion for an order-six integer and a powerful
neighbour. The two explicit size assumptions arise in the analytic
part and there is no divisibility assumption at the prime three.
-/

public section
set_option autoImplicit false
namespace SixFinite

theorem certificate : EvenCertificate hit ∧ OddCertificate hit :=
  ⟨even_total,odd_total⟩

theorem exclude {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a+1 = b ∨ b+1 = a)
    (fa : IsKFull 6 a) (fb : IsKFull 2 b)
    (upper : a < 2^102) (even : 2 ∣ a → a < 2^89) : False := by
  have hz := covered certificate.1 certificate.2 ha fa upper even
  exact Nat.zero_ne_one (hz.symm.trans (pair_hit hb near fb upper even))

#print axioms SixFinite.certificate
#print axioms SixFinite.exclude

end SixFinite
