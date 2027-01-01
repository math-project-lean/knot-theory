import KnotHolonomy.ContractRevision20261030.ActualReferenceCorePhysicalPairing
import KnotHolonomy.ContractRevision20261030.ActualReferenceLogAdjointSource
import KnotHolonomy.ContractRevision20261030.ActualReferenceFirstTensorSplit
import KnotHolonomy.ContractRevision20261030.ActualH0SelfDualOutputMap
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the actual core-annihilator equation is used. Its SAME logarithmic
multiplier is moved to the derived bounded original H0 adjoint source.
The remaining test derivative is the original reference/Levi-Civita
covariant derivative, paired with the genuine scalar/self-dual target.
No adjoint domain equality or smooth extension of dlog(phi) is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceUnweightedCorePairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualBackgroundBracketInterior
open ActualAuxiliaryTargetZeroOrder ActualCompactOffAxisCore
open ActualReferenceCorePhysicalPairing ActualReferenceLogAdjointSource
open ActualReferenceFirstTensorSplit ActualH0SelfDualOutputMap ActualCanonicalH0PhysicalReadout

private theorem singletonPiLp_inner {E : Fin 1 → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (v w : PiLp 2 E) : inner ℝ v w = inner ℝ (v 0) (w 0) := by
  rw [PiLp.inner_apply]
  simp only [Finset.univ_unique,Finset.sum_singleton,
    show (default : Fin 1) = 0 from Subsingleton.elim _ _]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualReferenceUnweightedPhysicalPairing
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel b)
    (y : actualAuxiliaryTarget S) : ASDGeometry.Complement S.completion → ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let T := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb
  exact fun q =>
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric T) q) (y.val.ofLp.1 q) +
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) q) (y.val.ofLp.2 q)

theorem actualReferencePhysicalPairing_split
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel b)
    (y : actualAuxiliaryTarget S) :
    actualReferencePhysicalPairing S b hb y =
      actualReferenceUnweightedPhysicalPairing S b hb y + actualReferenceLogPhysicalPairing S b y := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  funext q
  simp only [Pi.add_apply,actualReferencePhysicalPairing,actualReferenceUnweightedPhysicalPairing,
    actualReferenceLogPhysicalPairing,actualReferenceFirstTensor_split]
  change inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorTraceLast S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb +
          nativeLogTensor S.bundle S.weight b)) q) (y.val.ofLp.1 q) +
    inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb +
          nativeLogTensor S.bundle S.weight b)) q) (y.val.ofLp.2 q) = _
  rw [nativeTensorTraceLast_add,actualH0_nativeSelfDualOutput_add]
  simp only [nativeTensorCoefficient,weightedTensor_add,Pi.add_apply,inner_add_left]
  ring

variable (hS : S.GeometryConditions) {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

/-- A literal physical source, using the canonical representative of the
already defined original H0 logarithmic adjoint map. -/
def actualReferenceLogSourcePhysicalPairing
    (b : CovariantTensor S.bundle 1) (y : actualAuxiliaryTarget S) :
    ASDGeometry.Complement S.completion → ℝ := fun q =>
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b q)
    (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualCanonicalTensor S hS 1 0 0 (actualReferenceLogAdjointSourceMap S hS hphi y)) q)

include hS hphi in
theorem actualReferenceLogSourcePhysicalPairing_integral
    (v : OriginalTensorSobolevModule S 1 0) (b : CovariantTensor S.bundle 1)
    (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) v b)
    (y : actualAuxiliaryTarget S) :
    Integrable (actualReferenceLogSourcePhysicalPairing S hS hphi b y) S.measure ∧
      (∫ q, actualReferenceLogSourcePhysicalPairing S hS hphi b y q ∂S.measure) =
        inner ℝ v (actualReferenceLogAdjointSourceMap S hS hphi y) := by
  let w := actualReferenceLogAdjointSourceMap S hS hphi y
  have he : actualReferenceLogSourcePhysicalPairing S hS hphi b y =ᵐ[S.measure]
      (fun q => inner ℝ (v.val 0 q) (w.val 0 q)) := by
    filter_upwards [hb] with q hq
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b q =
      (1 : ℝ) • v.val 0 q at hq
    simpa only [actualReferenceLogSourcePhysicalPairing,nativeTensorCoefficient,
      actualCanonicalTensor_weighted,one_smul,w] using congrArg
        (fun a => inner ℝ a (w.val 0 q)) hq
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (v.val 0) (w.val 0)).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  change inner ℝ (v.val 0) (w.val 0) = inner ℝ v.val w.val
  exact (singletonPiLp_inner v.val w.val).symm

include hS hphi in
/-- The exact core-annihilator equation with the bounded logarithmic
source moved to the right. No derivative of the rough target appears. -/
theorem actualReferenceCore_annihilator_unweighted_integral
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    Integrable (actualReferenceUnweightedPhysicalPairing S b.val.val b.val.property.1 y) S.measure ∧
    Integrable (actualReferenceLogSourcePhysicalPairing S hS hphi b.val.val y) S.measure ∧
      (∫ q, actualReferenceUnweightedPhysicalPairing S b.val.val b.val.property.1 y q ∂S.measure) =
        -(∫ q, actualReferenceLogSourcePhysicalPairing S hS hphi b.val.val y q ∂S.measure) := by
  let v := actualBracketCoreElement S 1 0 (actualZeroCoreRestriction S 1 S.order b)
  have hv := originalCore_physical_self S 1 0 (actualZeroCoreRestriction S 1 S.order b)
  have htotal := actualReferenceCore_annihilator_integral_zero S hS hphi D0 hD0 y hy b
  have hlog := actualReferenceLogPhysicalPairing_integral S hS hphi v b.val.val hv y
  have hsource := actualReferenceLogSourcePhysicalPairing_integral S hS hphi v b.val.val hv y
  have he : actualReferenceUnweightedPhysicalPairing S b.val.val b.val.property.1 y =
      actualReferencePhysicalPairing S b.val.val b.val.property.1 y -
        actualReferenceLogPhysicalPairing S b.val.val y := by
    rw [actualReferencePhysicalPairing_split]
    exact (add_sub_cancel_right _ _).symm
  rw [he]
  refine ⟨htotal.1.sub hlog.1,hsource.1,?_⟩
  exact (integral_sub htotal.1 hlog.1).trans
    ((congrArg₂ (fun a b : ℝ => a-b) htotal.2 hlog.2).trans
      ((zero_sub _).trans (congrArg (fun a : ℝ => -a) hsource.2.symm)))

include hS hphi in
/-- Every compact smooth physical test is still admitted through the
original m-core, including its original normal extension condition. -/
theorem actualReference_annihilator_compact_unweighted_integral
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel b)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, b q = 0) :
    Integrable (actualReferenceUnweightedPhysicalPairing S b hb y) S.measure ∧
    Integrable (actualReferenceLogSourcePhysicalPairing S hS hphi b y) S.measure ∧
      (∫ q, actualReferenceUnweightedPhysicalPairing S b hb y q ∂S.measure) =
        -(∫ q, actualReferenceLogSourcePhysicalPairing S hS hphi b y q ∂S.measure) :=
  actualReferenceCore_annihilator_unweighted_integral S hS hphi D0 hD0 y hy
    (actualCompactOffAxisOriginalCore S hS b hb C hC hzero S.order)

#print axioms actualReferencePhysicalPairing_split
#print axioms actualReferenceLogSourcePhysicalPairing_integral
#print axioms actualReferenceCore_annihilator_unweighted_integral
#print axioms actualReference_annihilator_compact_unweighted_integral
end KnotHolonomy.ContractRevision20261030.ActualReferenceUnweightedCorePairing
end
