module

public import LeapsInBounds.Proofs.CubicRegionTab
public import LeapsInBounds.Proofs.CubicRegionTables

/-!
# Check of the tables for cycle lengths 3 to 7, 10 and 11
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CubicRegion

theorem R3_ok : R3.ok = true := by decide +kernel

theorem R4_ok : R4.ok = true := by decide +kernel

theorem R5_ok : R5.ok = true := by decide +kernel

theorem R6_ok : R6.ok = true := by decide +kernel

theorem R7_ok : R7.ok = true := by decide +kernel

theorem R10_ok : R10.ok = true := by decide +kernel

theorem R6_cand : R6.ckCand = true := by decide +kernel

theorem R7_cand : R7.ckCand = true := by decide +kernel

theorem R10_cand : R10.ckCand = true := by decide +kernel

theorem R11_ok : R11.ok = true := by decide +kernel

theorem R11_cand : R11.ckCand = true := by decide +kernel

end LeapsInBounds.Proofs.CubicRegion
