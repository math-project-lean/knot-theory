import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegisteredOriginalGaugeCocycle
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
local instance registeredActualFibreQuotGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance registeredActualFibreQuotGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance registeredActualFibreQuotGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance registeredActualFibreQuotGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
variable (z : ActualOutgoingFilledSeam x d n)
abbrev RegisteredAt := {T : TC // registeredCenter x d S hS hAb anchor T=z}
abbrev ActualBranchReps := RegisteredAt x d S hS hAb anchor z × AdjointModel
def trueBranchRepValue (u : ActualBranchReps x d S hS hAb anchor z) : V S hS hAb anchor :=
  (registeredFrameAtCenter x d S hS hAb anchor u.1.val).symm u.2
def trueBranchRepSetoid : Setoid (ActualBranchReps x d S hS hAb anchor z) :=
  Setoid.ker (trueBranchRepValue x d S hS hAb anchor z)
abbrev ActualRegisteredBranchFibre := Quotient (trueBranchRepSetoid x d S hS hAb anchor z)
def branchFibreReadback : ActualRegisteredBranchFibre x d S hS hAb anchor z → V S hS hAb anchor :=
  Quotient.lift (trueBranchRepValue x d S hS hAb anchor z) (fun _ _ h=>h)
def inTrueChart (u : RegisteredAt x d S hS hAb anchor z) (W : AdjointModel) : ActualRegisteredBranchFibre x d S hS hAb anchor z :=
  Quotient.mk _ (u,W)
theorem true_chart_classes_equal_iff (u v : RegisteredAt x d S hS hAb anchor z) (W Y : AdjointModel) :
    inTrueChart x d S hS hAb anchor z u W=inTrueChart x d S hS hAb anchor z v Y ↔
      registeredTransitionAtCenter x d S hS hAb anchor u.val v.val W=Y := by
  constructor
  · intro eq
    have Value := congrArg (branchFibreReadback x d S hS hAb anchor z) eq
    change (registeredFrameAtCenter x d S hS hAb anchor u.val).symm W=(registeredFrameAtCenter x d S hS hAb anchor v.val).symm Y at Value
    change (registeredFrameAtCenter x d S hS hAb anchor v.val) _=Y
    exact (congrArg (registeredFrameAtCenter x d S hS hAb anchor v.val) Value).trans ((registeredFrameAtCenter x d S hS hAb anchor v.val).apply_symm_apply Y)
  · intro eq; apply Quotient.sound
    change (registeredFrameAtCenter x d S hS hAb anchor u.val).symm W=(registeredFrameAtCenter x d S hS hAb anchor v.val).symm Y
    rw [←eq]; exact ((registeredFrameAtCenter x d S hS hAb anchor v.val).symm_apply_apply _).symm
include hPositive D20 in
theorem quotient_agrees_with_actual_physical_gauge (u v : RegisteredAt x d S hS hAb anchor z) :
    ∃ P : PhysicalOutgoingWindow x d S u.val.p v.val.p hS hAb anchor u.val.a,∃ k : ℕ,k<n ∧ ∀ W Y,
      (inTrueChart x d S hS hAb anchor z u W=inTrueChart x d S hS hAb anchor z v Y ↔
        GG26.originalFiniteIsometry S.bundle (S.atlas.charts v.val.p) ((n-k:ℕ):ZMod n) (P.J u.val.a.val W)=Y) := by
  obtain ⟨P,k,kn,rd⟩ := original_corrected_gauge_realizes_registered_transition x d S hS hAb hPositive anchor D20 u.val v.val (u.property.trans v.property.symm)
  exact ⟨P,k,kn,fun W Y=> (true_chart_classes_equal_iff x d S hS hAb anchor z u v W Y).trans (by rw [rd])⟩
include hPositive D20 in
def genuineNormalizedFrameOnBranch (br : z.val.2∈range (capBranchInclusion x d n)) :
    V S hS hAb anchor ≃ ActualRegisteredBranchFibre x d S hS hAb anchor z := by
  let H := original_divisor_covered_by_registered_frame x d S hS hAb hPositive anchor D20 z br
  let T := H.choose
  have ht := H.choose_spec
  let T' : RegisteredAt x d S hS hAb anchor z := ⟨T,ht⟩
  let E := registeredFrameAtCenter x d S hS hAb anchor T
  refine ⟨fun w=>inTrueChart x d S hS hAb anchor z T' (E w),branchFibreReadback x d S hS hAb anchor z,?_,?_⟩
  · intro w; exact E.symm_apply_apply w
  · intro u; induction u using Quotient.inductionOn with
    | h u =>
      apply Quotient.sound
      exact E.symm_apply_apply (trueBranchRepValue x d S hS hAb anchor z u)
#print axioms quotient_agrees_with_actual_physical_gauge
#print axioms genuineNormalizedFrameOnBranch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
