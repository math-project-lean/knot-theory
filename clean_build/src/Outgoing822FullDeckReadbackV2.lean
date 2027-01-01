import Outgoing813ActualWindow

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam IncomingNativeFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001



theorem outgoing822_full_iterate_parameter {a : axisPlane} {δ : ℝ}
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (iter : ∀ (q : axisBox a δ) (j : ℕ),(L ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (L q).val.2) :
    ∀ (q : axisBox a δ) (j : ℕ),(L ((full779_positive n)^[j] q)).val.1=(L q).val.1 := by
  have step (q : axisBox a δ) : (L (full779_positive n q)).val.2=capFilledPositiveDeck x d n (L q).val.2 := by
    simpa only [Function.iterate_one] using iter q 1
  have whole := outgoing779_whole_seam_equivariance x d n L step
  intro q j
  rw [whole]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem outgoing822_full_inverse_deck (hn : 0<n) {a : axisPlane} {δ : ℝ}
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n)) (inj : Injective L)
    (iter : ∀ (q : axisBox a δ) (j : ℕ),(L ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (L q).val.2) :
    (∀ q : axisBox a δ,(full779_positive n)^[n] q=q) ∧
    (∀ q : axisBox a δ,full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q) ∧
    (∀ q : axisBox a δ,(L ((full779_positive n)^[n-1] q)).val.2=
      (actualFullCapPositiveDeckHomeomorph x d n hn).symm (L q).val.2) := by
  have per := outgoing779_full_extension_period x d n L inj iter
  have one : n-1+1=n := Nat.sub_add_cancel hn
  have inv (q : axisBox a δ) : full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q := by
    have h : (full779_positive n)^[n-1+1] q=q := by simpa only [one] using per q
    exact ⟨(Function.iterate_succ_apply' (full779_positive n) (n-1) q).symm.trans h,
      (Function.iterate_succ_apply (full779_positive n) (n-1) q).symm.trans h⟩
  refine ⟨per,inv,?_⟩
  intro q
  have step := iter ((full779_positive n)^[n-1] q) 1
  simp only [Function.iterate_one,(inv q).1] at step
  exact ((actualFullCapPositiveDeckHomeomorph x d n hn).symm_apply_eq.mpr step).symm
#print axioms outgoing822_full_inverse_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
