import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25CanonicalFullPhysicalFrameBothStrata
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25UniqueGlobalBranchFrameInEveryPosting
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
local instance allFiberReadbackRegGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance allFiberReadbackRegGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance allFiberReadbackRegGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance allFiberReadbackRegGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
variable (z : ActualOutgoingFilledSeam x d n)
open KnotHolonomy.Dots.Development.ReferenceConnection
private theorem cast_true_posted_equiv_value {α : Type*} {β γ : Type u}
    (type_eq : β=γ) (equiv_eq : (α ≃ β)=(α ≃ γ)) (e : α ≃ γ) (v : α) :
    HEq ((equiv_eq.mpr e) v) (e v) := by
  subst β; rfl
include hPositive D20 in
theorem one_actual_frame_regular_readback (reg : z.val.1.1∉range d.representative) (v : V S hS hAb anchor) :
    HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 z v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion ⟨z,reg⟩) v) := by
  classical
  simp only [actualFullPhysicalFrame,actualFullPhysicalFibre,dif_pos reg,id_eq]
  apply cast_true_posted_equiv_value
  simp only [dif_pos reg]
include hPositive D20 in
theorem one_actual_frame_original_chart_readback (br : z.val.2∈range (capBranchInclusion x d n))
    (u : RegisteredAt x d S hS hAb anchor z) (v : V S hS hAb anchor) :
    HEq (actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 z v)
      (inTrueChart x d S hS hAb anchor z u (registeredFrameAtCenter x d S hS hAb anchor u.val v)) := by
  classical
  have hz := (capBranchedProjection_divisor_iff x d n _).mpr br
  rw [z.property] at hz
  have knot := (collarKnot_divisor x d _).mp hz
  have no : ¬ z.val.1.1∉range d.representative := fun reg=>reg knot
  simp only [actualFullPhysicalFrame,actualFullPhysicalFibre,dif_neg no,id_eq]
  have e : actualFullPhysicalFibre x d S hS hAb anchor z=ActualRegisteredBranchFibre x d S hS hAb anchor z := by simp only [actualFullPhysicalFibre,dif_neg no]
  apply HEq.trans (cast_true_posted_equiv_value e _ (genuineNormalizedFrameOnBranch x d S hS hAb hPositive anchor D20 z br) v)
  exact heq_of_eq (normalized_branch_frame_reads_every_original_chart x d S hS hAb hPositive anchor D20 z br u v).symm
include hPositive D20 in
theorem every_spatial_filled_boundary_has_the_same_frame (τ : capAttachmentTimeOpen x d) (b : originalFullBoundary x d n) :
    Nonempty (V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor (originalFullCollarForward x d n (b,τ))) :=
  ⟨actualFullPhysicalFrame x d S hS hAb hPositive anchor D20 _⟩
#print axioms one_actual_frame_regular_readback
#print axioms one_actual_frame_original_chart_readback
#print axioms every_spatial_filled_boundary_has_the_same_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
