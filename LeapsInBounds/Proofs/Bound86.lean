module

public import LeapsInBounds.Proofs.CubicRegionEightySix
public import LeapsInBounds.Proofs.Refutations.N88_G8.Refutation
public import LeapsInBounds.Proofs.Refutations.N88_G9_P4.Refutation
public import LeapsInBounds.Proofs.Refutations.N88_G9_A4.Refutation
public import LeapsInBounds.Proofs.Refutations.N88_G9_P3.Refutation
public import LeapsInBounds.Proofs.Refutations.N88_G9_None.Refutation

/-!
# `N(3, 5) ≤ 86`

Every graph of maximum degree at most `3` and diameter at most `5` has at most `86` vertices.
This file puts together the general theorem (`CubicRegionEightySix.upper_86_of`) and the five
refutations for `88` vertices with girth `8` and `9`; the other refutations are already imported there.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

/-- `N(3, 5) ≤ 86`. -/
theorem upper_86 : DegreeDiameter.UpperBound 3 5 86 := upper_86_of no_G8 no_P4 no_A4 no_P3 no_N

end LeapsInBounds.Proofs.CubicRegion
