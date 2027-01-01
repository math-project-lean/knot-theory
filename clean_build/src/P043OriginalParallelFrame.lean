import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ExactOneIsometryOnWholePosting
import P043InitialFibreInstances
import P026OriginalContext

/-! Full-axis extension of the actual original parallel colour columns.
The smooth metric frame is the already verified original GG16 frame; its
normalizing isometry is fixed by one actual regular physical fibre.
The open punctured sheet need only lie at original time greater than one,
with no upper bound on the end clock. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalParallelFrame
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap Geometry.GG25Canonical
open Geometry.GG15Transport Geometry.GG22 Geometry.GG24
open Geometry.GG25Axis
open Geometry.GG26CanonicalFibre Geometry.GG20
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (p : Completion.Surface d.disk) (a : Model 4) (ha : a∈actualStrictTail S p)
local notation "W" => fixedNativeBox a (actualFlatMetricRadius S hS hAb p a ha)
local notation "V0" => V S hS hAb anchor
local instance : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace

/-- A regular physical frame whose genuine original connection equation
holds on a connected open punctured sheet has one smooth full-axis
extension through the original local metric frame. -/
theorem normalize_columns (U : Set (Model 4)) (hU : IsOpen U)
    (hconn : IsPreconnected U) (hUW : U⊆W) (z0 : U)
    (F : U→V0≃ₗᵢ[ℝ]AdjointModel)
    (columns : ∀ v : V0, ∃ G : Model 4→AdjointModel,
      ContDiffOn ℝ ∞ G U ∧ (∀z : U,G z.val=F z v) ∧
      ∀z∈U,∀w,fderiv ℝ G z w+actualReferenceCoverCoefficients S hS p z w (G z)=0) :
    ∃ E : V0≃ₗᵢ[ℝ]AdjointModel, ∀z : U,∀v : V0,
      actualLocalColourField S hS p a z.val (E v)=F z v := by
  let J := actualFlatMetricFrame S hS hAb p a ha z0.val (hUW z0.property)
  let E := (F z0).trans J.symm
  refine ⟨E,?_⟩
  intro z v
  obtain ⟨G,hGs,hG,hGp⟩ := columns v
  have he := actualComparedColumnExtension_eq S hS hAb p a ha U hU hconn hUW
    G hGs hGp z0.val z0.property
  have hb : J.symm (G z0.val)=E v := by rw [hG];rfl
  have hz := he z.property
  change G z.val=actualLocalColourField S hS p a z.val (J.symm (G z0.val)) at hz
  rw [hb] at hz
  exact hz.symm.trans (hG z)

/-- The resulting full-axis field, in the original native colour model. -/
def field (E : V0≃ₗᵢ[ℝ]AdjointModel) (z : Model 4) : V0→L[ℝ]AdjointModel :=
  (actualLocalColourField S hS p a z).comp E.toContinuousLinearEquiv.toContinuousLinearMap

def frame (E : V0≃ₗᵢ[ℝ]AdjointModel) (z : Model 4) (hz : z∈W) :
    V0≃ₗᵢ[ℝ]AdjointModel := E.trans (actualFlatMetricFrame S hS hAb p a ha z hz)

theorem field_frame (E : V0≃ₗᵢ[ℝ]AdjointModel) (z : Model 4) (hz : z∈W) :
    field x d S hS hAb anchor p a E z =
      (frame x d S hS hAb anchor p a ha E z hz).toContinuousLinearEquiv.toContinuousLinearMap := rfl

theorem field_smooth (E : V0≃ₗᵢ[ℝ]AdjointModel) :
    ContDiffOn ℝ ∞ (field x d S hS hAb anchor p a E) W :=
  ((actualLocalColourField_smooth S hS p a ha.1).mono
    (actualFlatMetricBox_in_metric S hS hAb p a ha)).clm_comp contDiffOn_const

/-- The actual inverse is also a smooth field on the entire original
native box, including its axis. -/
def inverseField (E : V0≃ₗᵢ[ℝ]AdjointModel) (z : Model 4) : AdjointModel→L[ℝ]V0 :=
  (field x d S hS hAb anchor p a E z).inverse

theorem inverseField_frame (E : V0≃ₗᵢ[ℝ]AdjointModel) (z : Model 4) (hz : z∈W) :
    inverseField x d S hS hAb anchor p a E z=
      (frame x d S hS hAb anchor p a ha E z hz).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [inverseField,field_frame x d S hS hAb anchor p a ha E z hz]
  exact ContinuousLinearMap.inverse_equiv _

theorem inverseField_smooth (E : V0≃ₗᵢ[ℝ]AdjointModel) :
    ContDiffOn ℝ ∞ (inverseField x d S hS hAb anchor p a E) W := by
  intro z hz
  have hf := field_smooth x d S hS hAb anchor p a ha E z hz
  have hi : (field x d S hS hAb anchor p a E z).IsInvertible :=
    ⟨(frame x d S hS hAb anchor p a ha E z hz).toContinuousLinearEquiv,
      (field_frame x d S hS hAb anchor p a ha E z hz).symm⟩
  exact hi.contDiffAt_map_inverse.comp_contDiffWithinAt z hf

theorem field_parallel (E : V0≃ₗᵢ[ℝ]AdjointModel) (z : Model 4) (hz : z∈W)
    (w : Model 4) (v : V0) :
    fderiv ℝ (fun y=>field x d S hS hAb anchor p a E y v) z w+
      actualReferenceCoverCoefficients S hS p z w
        (field x d S hS hAb anchor p a E z v)=0 :=
  actualFlatMetricVector_parallel S hS hAb p a ha z hz w (E v)

section Outgoing
variable (hPositive : ASDNormalConventions.PositiveNormalConvention S)

/-- The regular frame is the exact original outgoing physical frame
read through the original chart's fibre isometry. -/
def postedFrame (U : Set (Model 4)) (L : C(U,ActualPulledEndCover x d S))
    (read : ∀z : U,(L z).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart z.val ∧
      z.val∈OffAxisSource n (S.atlas.charts p).chart) (z : U) : V0≃ₗᵢ[ℝ]AdjointModel :=
  prescribed_regular_seed_frame x d S hS hAb anchor p ⟨z.val,(read z).2⟩ (L z)
    (Subtype.ext (read z).1)

include hPositive in
theorem posted_columns (U : Set (Model 4)) (hU : IsOpen U) (z0 : U)
    (L : C(U,ActualPulledEndCover x d S))
    (read : ∀z : U,(L z).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart z.val ∧
      z.val∈OffAxisSource n (S.atlas.charts p).chart)
    (time : ∀z∈U,1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart z))
    (v : V0) : ∃ G : Model 4→AdjointModel,
      ContDiffOn ℝ ∞ G U ∧ (∀z : U,G z.val=postedFrame x d S hS hAb anchor p U L read z v) ∧
      ∀z∈U,∀w,fderiv ℝ G z w+actualReferenceCoverCoefficients S hS p z w (G z)=0 := by
  obtain ⟨G,hGs,hG,hGp⟩ := actual_sheet_columns_solve_on_whole_window
    x d S hS hAb hPositive anchor (P026OriginalContext.originalD20 x d n S anchor) p U hU z0 L read v
  refine ⟨G,hGs,?_,fun z hz=>hGp z hz (time z hz)⟩
  intro z
  let e := (S.atlas.charts p).fiberIsometry ⟨z.val,(read z).2⟩
  have hp : (L z).val.2.val=coverPoint n (S.atlas.charts p).chart ⟨z.val,(read z).2⟩ :=
    Subtype.ext (read z).1
  have hcast := realFibrePathIso_apply x d S hp
    (actualCanonicalPhysicalFrame x d S hS hAb anchor (L z) v)
  apply e.symm.injective
  exact (eq_of_heq ((hG z).trans hcast.symm)).trans (e.symm_apply_apply _).symm

/-- All hypotheses supplied here refer to the actual punctured posting;
the conclusion is full-axis smoothness, not an assumed extension. -/
def outgoing_normalized (U : Set (Model 4)) (hU : IsOpen U)
    (hconn : IsPreconnected U) (hUW : U⊆W) (z0 : U)
    (L : C(U,ActualPulledEndCover x d S))
    (read : ∀z : U,(L z).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart z.val ∧
      z.val∈OffAxisSource n (S.atlas.charts p).chart)
    (time : ∀z∈U,1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart z)) :=
  normalize_columns x d S hS hAb anchor p a ha U hU hconn hUW z0
    (postedFrame x d S hS hAb anchor p U L read)
    (posted_columns x d S hS hAb anchor p hPositive U hU z0 L read time)
end Outgoing

#print axioms normalize_columns
#print axioms inverseField_smooth
#print axioms field_parallel
#print axioms outgoing_normalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalParallelFrame
