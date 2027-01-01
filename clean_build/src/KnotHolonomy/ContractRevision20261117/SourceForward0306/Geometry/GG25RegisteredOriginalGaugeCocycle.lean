import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegisteredNormalizedOpenChartOfEveryBranch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalGaugeGluingAtTheSameCoverPoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance centreDescentCompositionsGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance centreDescentCompositionsGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance centreDescentCompositionsGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance centreDescentCompositionsGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
theorem registered_center_physical (T : TC) :
    uniformizingMap S.completion n (S.atlas.charts T.p).chart T.a.val=
      originalCollarAmbient x d S.completion true (registeredCenter x d S hS hAb anchor T).val.1 := by
  have h := T.X.physical (boxIncl T.A.le (boxCenter T.a T.A.hr))
  exact (congrArg (uniformizingMap S.completion n (S.atlas.charts T.p).chart) (boxPost_center T.a T.A.hr)).symm.trans h.symm
def registeredTransitionAtCenter (A B : TC) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (registeredFrameAtCenter x d S hS hAb anchor A).symm.trans (registeredFrameAtCenter x d S hS hAb anchor B)
include hPositive D20 in
theorem original_corrected_gauge_realizes_registered_transition (A B : TC)
    (same : registeredCenter x d S hS hAb anchor A=registeredCenter x d S hS hAb anchor B) :
    ∃ P : PhysicalOutgoingWindow x d S A.p B.p hS hAb anchor A.a,∃ k : ℕ,k<n ∧
      ∀ W : AdjointModel, GG26.originalFiniteIsometry S.bundle (S.atlas.charts B.p) ((n-k:ℕ):ZMod n)
        (P.J A.a.val W)=registeredTransitionAtCenter x d S hS hAb anchor A B W := by
  have common := (registered_center_physical x d S hS hAb anchor A).trans ((congrArg (fun z : ActualOutgoingFilledSeam x d n=>originalCollarAmbient x d S.completion true z.val.1) same).trans
    (registered_center_physical x d S hS hAb anchor B).symm)
  obtain ⟨P,r,hr,le,θ,k,kn,locations,read⟩ := two_matched_original_frames_over_literal_same_points x d S hS hAb hPositive anchor D20 A.p B.p A.a B.a A.A B.A common A.outbound
  let c := boxCenter A.a hr
  have sameB : θ c=boxCenter B.a B.A.hr := B.embedding.injective ((locations c).symm.trans same)
  refine ⟨P,k,kn,?_⟩; intro W
  let EA := registeredFrameAtCenter x d S hS hAb anchor A
  let v := EA.symm W
  have chosen := read c v
  rw [sameB,boxPost_center] at chosen
  change GG26.originalFiniteIsometry S.bundle (S.atlas.charts B.p) ((n-k:ℕ):ZMod n) (P.J A.a.val (EA (EA.symm W)))=registeredTransitionAtCenter x d S hS hAb anchor A B W at chosen
  simpa only [LinearIsometryEquiv.apply_symm_apply] using chosen
theorem registered_true_transition_triple (A B C : TC) (W : AdjointModel) :
    registeredTransitionAtCenter x d S hS hAb anchor B C (registeredTransitionAtCenter x d S hS hAb anchor A B W)=
      registeredTransitionAtCenter x d S hS hAb anchor A C W := by
  simp only [registeredTransitionAtCenter,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
#print axioms original_corrected_gauge_realizes_registered_transition
#print axioms registered_true_transition_triple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
