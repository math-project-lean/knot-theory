import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapAnnularLift
import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceCapFullDiskTransition SourceActualCapPositiveDeck SourceFiniteFourier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualNativeFullPositiveRotation_continuous (n : ℕ) (r : ℝ) :
    Continuous (nativeFullDiskPositiveDeck n r) :=
  (Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_const.mul (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val))).subtype_mk _

/-- Continuity on the ACTUAL full cap final topology, including the branch
axis. The old chart formula is consumed, not a smooth seam postulated. -/
theorem actualFullCapPositiveDeck_continuous (n : ℕ) (hn : 0<n) :
    Continuous (capFilledPositiveDeck x d n) := by
  apply (continuous_from_capFilled_iff x d n _).mpr
  constructor
  · exact (capCoverInclusion_continuous x d n).comp (capPositiveDeck x d n).continuous
  · intro p
    have he : capFilledPositiveDeck x d n ∘ capFullChartMap x d n p =
        capFullChartMap x d n p ∘
          (fun q : CapFullChartDomain x d p =>
            (q.1,nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) q.2)) := by
      funext q
      exact capFilledPositiveDeck_chart x d n hn p q.1 q.2
    rw [he]
    exact (capFullChartMap_continuous x d n p).comp
      (continuous_fst.prodMk ((actualNativeFullPositiveRotation_continuous n
        (capLocalNativeRadius x d)).comp continuous_snd))

theorem actualFullCapPositiveDeck_projection (n : ℕ) (e : CapFilledCarrier x d n) :
    capBranchedProjection x d n (capFilledPositiveDeck x d n e)=capBranchedProjection x d n e := by
  cases e with
  | inl a =>
    exact congrArg Subtype.val (capPositiveDeck_projection x d n a)
  | inr p => rfl

theorem actualFullCapPositiveDeck_axis (n : ℕ) (p : CapSurface x) :
    capFilledPositiveDeck x d n (capBranchInclusion x d n p)=capBranchInclusion x d n p :=
  capFilledPositiveDeck_axis x d n p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapPositiveDeck_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapPositiveDeck_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapPositiveDeck_axis
