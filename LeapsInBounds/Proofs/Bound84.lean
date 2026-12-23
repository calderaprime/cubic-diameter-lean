module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.CubicRegionEightyFour
import LeapsInBounds.Proofs.Refutations.N88_G8.Refutation
import LeapsInBounds.Proofs.Refutations.N88_G9_P4.Refutation
import LeapsInBounds.Proofs.Refutations.N88_G9_A4.Refutation
import LeapsInBounds.Proofs.Refutations.N88_G9_P3.Refutation
import LeapsInBounds.Proofs.Refutations.N88_G9_None.Refutation

/-!
# `N(3, 5) ≤ 84`

Every graph of maximum degree at most `3` and diameter at most `5` has at most `84` vertices.
The general theorem `upper_84_of` (which builds on the bounds `90`, `88`, `86`) takes the five large
refutations for `88` vertices as hypotheses; this file supplies them. The bound `86` comes with it.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

/-- `N(3, 5) ≤ 86`. -/
theorem upper_86 : DegreeDiameter.UpperBound 3 5 86 := upper_86_of no_G8 no_P4 no_A4 no_P3 no_N

/-- `N(3, 5) ≤ 84`. -/
theorem upper_84 : DegreeDiameter.UpperBound 3 5 84 := upper_84_of no_G8 no_P4 no_A4 no_P3 no_N

end LeapsInBounds.Proofs.CubicRegion
