import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualCommonCut
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4

def filledSign (p : Fc) (z : E4) : ℝ :=
  actualFilledCoordinateCalibration x d n p ((IF).symm z)

theorem filled_extendedTarget_image (p : Fc) :
    letI := capFilledChartedSpace x d n hn
    (extChartAt IF p).target = (IF) '' (capFilledChartAt x d n hn p).target := by
  letI := capFilledChartedSpace x d n hn
  ext z
  constructor
  · intro hz
    have hr : z ∈ range (IF) := extChartAt_target_subset_range p hz
    have hIn : (IF).symm z ∈ (capFilledChartAt x d n hn p).target := hz.2
    exact ⟨(IF).symm z,hIn,(IF).right_inv hr⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q.property, ?_⟩
    change (IF).symm ((IF) q) ∈ (capFilledChartAt x d n hn p).target
    simpa only [(IF).left_inv] using hq

theorem filled_extendedTarget_measurable (p : Fc) :
    letI := capFilledChartedSpace x d n hn
    MeasurableSet (extChartAt IF p).target := by
  letI := capFilledChartedSpace x d n hn
  rw [filled_extendedTarget_image x d n hn p]
  have h : MeasurableSet {z : E4 | 0 ≤ EuclideanSpace.proj (0 : Fin 4) z} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous).measurableSet
  letI : MeasurableSpace (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  letI : BorelSpace (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  change MeasurableSet (Subtype.val '' (capFilledChartAt x d n hn p).target)
  exact (MeasurableEmbedding.subtype_coe h).measurableSet_image'
    (capFilledChartAt x d n hn p).open_target.measurableSet

theorem filledSign_germ (p : Fc) (z : E4) :
    letI := capFilledChartedSpace x d n hn
    z ∈ (extChartAt IF p).target →
    filledSign x d n p =ᶠ[𝓝[(extChartAt IF p).target] z] fun _ => filledSign x d n p z := by
  letI := capFilledChartedSpace x d n hn
  intro hz
  have ht : (extChartAt IF p).target ⊆ range (IF) := extChartAt_target_subset_range p
  have hv : (IF).symm z ∈ (capFilledChartAt x d n hn p).target := hz.2
  have hloc := actualFilledCoordinateCalibration_locallyConstant x d n hn p ((IF).symm z) hv
  exact (((IF).continuousOn_symm z (ht hz)).mono ht).eventually hloc

#print axioms filled_extendedTarget_measurable
#print axioms filledSign_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
