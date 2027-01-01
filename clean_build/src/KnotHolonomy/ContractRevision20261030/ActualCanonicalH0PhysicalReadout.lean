import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
import KnotHolonomy.ContractRevision20261021.FaithfulCompletion

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual original H0 canonical tensor represents its literal zero L2
class and equals every other physical representative almost everywhere.
The same equality is transported to ordinary chart coefficients using
the original metric-volume chart measure theorem. This is the exact
readout identification needed before passing smooth-core weak rows to
the pair closure; it is not a new pointwise regularity assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- Restrict only the original zero class; the physical tensor and
measure are unchanged. No higher regularity of the H0 class is required. -/
theorem actualPhysicalH0_of_zeroJet_eq (p k : ℕ)
    (v0 : OriginalTensorSobolevModule S p 0) (v : OriginalTensorSobolevModule S p k)
    (T : CovariantTensor S.bundle p) (he : v0.val 0 = v.val 0)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v T) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v0 T := by
  filter_upwards [hT] with q hq
  change weightedTensor AdjointModel S.metricData.metric coefficientBasis
    (fun _ => 1) T q = (1 : ℝ) • v0.val 0 q
  rw [he]
  exact hq

theorem actualCanonicalH0_physical (p : ℕ) (v : OriginalTensorSobolevModule S p 0) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v
      (actualCanonicalTensor S hS p 0 0 v) := by
  apply Filter.Eventually.of_forall
  intro q
  simpa only [zeroJet,one_smul] using
    congrFun (actualCanonicalTensor_weighted S hS p 0 0 v) q

theorem actualCanonicalH0_eq_physical_ae (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0) (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T) :
    ∀ᵐ q ∂S.measure, actualCanonicalTensor S hS p 0 0 v q = T q := by
  filter_upwards [actualCanonicalH0_physical S hS p v,hT] with q hc hq
  apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric coefficientBasis
    (fun _ => 1) q one_ne_zero (actualCanonicalTensor S hS p 0 0 v) T
  simpa only [zeroJet,one_smul] using hc.trans hq.symm

theorem actualCanonicalH0_chart_eq_physical_ae
    (p : ℕ) (v : OriginalTensorSobolevModule S p 0) (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T)
    (q : ASDGeometry.Complement S.completion) (index : Fin p → Fin 4)
    (out : Fin coefficientDimension) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      actualCanonicalChartScalar S hS q p 0 0 index out v z =
        tensorCoefficient AdjointModel coefficientBasis T q index out z := by
  have he := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
    AdjointModel (V := Fiber S.bundle) hS.volume _).mp
      (actualCanonicalH0_eq_physical_ae S hS p v T hT) q
  filter_upwards [he] with z hz
  intro hzin
  have heq := hz hzin
  simp only [actualCanonicalChartScalar,tensorCoefficient,heq]
  rfl

#print axioms actualPhysicalH0_of_zeroJet_eq
#print axioms actualCanonicalH0_physical
#print axioms actualCanonicalH0_eq_physical_ae
#print axioms actualCanonicalH0_chart_eq_physical_ae
end KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
end
