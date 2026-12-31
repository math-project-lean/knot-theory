import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

noncomputable section
open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

universe u

/-- The fixed original metric-volume condition supplies sigma-finiteness of
the same measure. No new volume or frame hypothesis is added. -/
theorem pro002_same_original_measure_is_sigmaFinite
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    SigmaFinite S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientSecondCountable
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : IsLocallyFiniteMeasure S.measure :=
    actual_native_metric_volume_is_locally_finite
      S.completion S.metricData.metric S.measure hGeom.volume
  infer_instance

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
