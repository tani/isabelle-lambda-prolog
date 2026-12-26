session LP_Base in Core = HOL +
 options [document=false,quick_and_dirty=false]
 sessions "HOL-Library" "HOL-Proofs-Lambda"
 theories Canonical "HOL-Proofs-Lambda.Eta" "HOL-Proofs-Lambda.StrongNorm"
session LP_Types in Typing = LP_Base +
 options [document=false,quick_and_dirty=false]
 theories Checks
session LP_Kernel in Backend = LP_Types +
 options [document=false,quick_and_dirty=false]
 theories Scope
session LP_Search in Logic = LP_Kernel +
 options [document=false,quick_and_dirty=false]
 theories Unified
 export_files (in "generated") [1] "*:code/**"

session LP_HOHH in Proof = LP_Search +
 options [document=false,quick_and_dirty=false]
 sessions "HOL-Library"
 theories
  Uniformization PropHH
  HOHH
  DirectHH BridgeHH
  QuantifiedHH PatternHH QuantifiedMachine QuantifiedExamples
  MillerHH FocusHH StructuralHH
