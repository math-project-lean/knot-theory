import K036CapColumns
import K036IncomingMixedBand
import K036CapSourceOriginalRead
import K036OutgoingCapOnly
import K036IncomingCapOnly
import K036IncomingCrossEnd
import K036OutgoingCrossEnd
import K036LocalOutgoingBand
import K036CylinderDiagonal
import K036OutgoingMixedBand
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000

section K036ReusedSlice0

theorem k036DeepScalarZero {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {c : ℝ} {value : X} (hc : c=0) : c • value=0 :=
  (congrArg (fun weight : ℝ => weight • value) hc).trans (zero_smul ℝ value)

end K036ReusedSlice0
