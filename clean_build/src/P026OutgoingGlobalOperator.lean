import P026IncomingGlobalOperator

/-! Actual GG24 outgoing physical frame in the same globally constructed
original frame, retaining its original initial-fibre normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingGlobal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG20 GG22 GG24 GG21PhysicalCoefficient GG26CanonicalFibre
open P026Ordinary GG28Construction
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)

local instance outgoingEndGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance outgoingEndSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace

def point (e : ActualPulledEndCover x d S) : Complement S.completion := e.val.2.val

/-- Cap model → exact original global model. -/
def isometry (e : ActualPulledEndCover x d S) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  ((initialFrame S hS hAb anchor).trans (actualCanonicalPhysicalFrame x d S hS hAb anchor e)).trans
    (actualOriginalFrame S.bundle (point x d S e)).symm

theorem physical_read (e : ActualPulledEndCover x d S) (A : AdjointModel) :
    actualOriginalFrame S.bundle (point x d S e) (isometry x d S hS hAb anchor e A) =
      actualCanonicalPhysicalFrame x d S hS hAb anchor e (initialFrame S hS hAb anchor A) :=
  (actualOriginalFrame S.bundle (point x d S e)).apply_symm_apply _

theorem endFrame_eq (e : ActualPulledEndCover x d S) (A : Fiber S.bundle (point x d S e)) :
    actualEndAdjointFrame S.bundle true (point x d S e) e.val.2.property A =
      originalAdjointEndFrame S.bundle true (point x d S e) e.val.2.property A := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact (nativeEndAdjointValue_eq_actualFrame S.bundle true _ e.val.2.property A v).symm.trans
    (originalAdjointEndFrame_column S.bundle true _ e.val.2.property A v).symm

theorem isometry_end_read (e : ActualPulledEndCover x d S) (A : AdjointModel) :
    isometry x d S hS hAb anchor e A =
      (actualGlobalToEndFrame S.bundle true (point x d S e)).symm
        (actualChosenCoverModelFrame x d S hAb e.val.1
          (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A))) := by
  apply (actualGlobalToEndFrame S.bundle true (point x d S e)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  calc
    _ = actualEndAdjointFrame S.bundle true (point x d S e) e.val.2.property
        (actualOriginalFrame S.bundle (point x d S e) (isometry x d S hS hAb anchor e A)) :=
      actualGlobalToEndFrame_read S.bundle true (point x d S e) e.val.2.property _
    _ = actualEndAdjointFrame S.bundle true (point x d S e) e.val.2.property
        (actualCanonicalPhysicalFrame x d S hS hAb anchor e (initialFrame S hS hAb anchor A)) :=
      congrArg (actualEndAdjointFrame S.bundle true (point x d S e) e.val.2.property)
        (physical_read x d S hS hAb anchor e A)
    _ = originalAdjointEndFrame S.bundle true (point x d S e) e.val.2.property
        (actualCanonicalPhysicalFrame x d S hS hAb anchor e (initialFrame S hS hAb anchor A)) :=
      endFrame_eq x d S e _
    _ = _ := actualCanonicalPhysicalFrame_coefficient x d S hS hAb anchor e _

theorem isometry_bracket (e : ActualPulledEndCover x d S) (A B : AdjointModel) :
    isometry x d S hS hAb anchor e (nativeBracket A B) =
      nativeBracket (isometry x d S hS hAb anchor e A) (isometry x d S hS hAb anchor e B) := by
  apply (actualOriginalFrame S.bundle (point x d S e)).injective
  rw [physical_read, actualOriginalFrame_bracket, physical_read, physical_read]
  change actualCanonicalPhysicalFrame x d S hS hAb anchor e
      (initialFrame S hS hAb anchor (Geometry.GG16.actualModelBracket A B)) = _
  rw [initialFrame_bracket, actualCanonicalPhysicalFrame_bracket]
  rfl

theorem isometry_orientation (e : ActualPulledEndCover x d S) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun j => isometry x d S hS hAb anchor e (v j)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (isometry_bracket x d S hS hAb anchor e) v

theorem pair_read (e : ActualPulledEndCover x d S) (A T : AdjointModel) :
    inner ℝ (isometry x d S hS hAb anchor e A) T =
      inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor e (initialFrame S hS hAb anchor A))
        (originalFrameSection S.bundle (actualAmbientSection S.bundle) (actualAmbientSection_smooth S.bundle) T
          (point x d S e)) := by
  rw [actualOriginalFrame_section]
  have h := (actualOriginalFrame S.bundle (point x d S e)).inner_map_map
    (isometry x d S hS hAb anchor e A) T
  rw [physical_read] at h
  exact h.symm

variable (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
section Parameter
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (e : P → ActualPulledEndCover x d S) (z : P) (he : ContinuousAt e z)

include he hPositive D20 in
theorem column_smoothAt (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun y => point x d S (e y)) z →
    ContDiffAt ℝ ∞ (fun y => isometry x d S hS hAb anchor (e y) A) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP
  let aEnd := (e z).val.2
  let L := fun y => (e y).val.1
  have hL : ContinuousAt L z := (continuous_fst.comp continuous_subtype_val).continuousAt.comp he
  have hbeta := (endBoundary_contMDiffAt S.completion true aEnd (point x d S (e z))
    (e z).val.2.property).comp z hP
  have hproj : (fun y => actualBoundaryCoverProjection x d n (L y)) =
      (fun y => endBoundary S.completion true aEnd (point x d S (e y))) := by
    funext y
    exact (e y).property.trans (actualPhysicalProjection_originalBoundary S.completion true aEnd (e y).val.2)
  have hbase : ContMDiffAt 𝓘(ℝ,P) (𝓡 3) ∞ (fun y => actualBoundaryCoverProjection x d n (L y)) z := by
    rw [hproj]
    exact hbeta
  have hK := actualChosenCoverModelFrame_comp_smoothAt x d S hS hAb hPositive anchor D20 L z hL hbase
    (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A))
  have hH := ((actualEndToGlobalFrame_smoothAt S.bundle S.adjoint true (point x d S (e z))
    (e z).val.2.property).comp z hP).contDiffAt
  have hs := hH.clm_apply hK
  have hh : (fun y => isometry x d S hS hAb anchor (e y) A) =
      (fun y => (actualGlobalToEndFrame S.bundle true (point x d S (e y))).symm
        (actualChosenCoverModelFrame x d S hAb (L y)
          (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A)))) :=
    funext (fun y => isometry_end_read x d S hS hAb anchor (e y) A)
  rw [hh]
  exact hs

include he hPositive D20 in
theorem isometry_smoothAt :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun y => point x d S (e y)) z →
    ContDiffAt ℝ ∞ (fun y => (isometry x d S hS hAb anchor (e y)).toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro A
  exact (column_smoothAt x d S hS hAb anchor hPositive D20 e z he A hP).contDiffWithinAt

include he hPositive D20 in
theorem inverse_smoothAt :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun y => point x d S (e y)) z →
    ContDiffAt ℝ ∞ (fun y => (isometry x d S hS hAb anchor (e y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP
  let F := fun y => (isometry x d S hS hAb anchor (e y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hF := isometry_smoothAt x d S hS hAb anchor hPositive D20 e z he hP
  have hi : (F z).IsInvertible := ⟨(isometry x d S hS hAb anchor (e z)).toContinuousLinearEquiv, rfl⟩
  have hs := hi.contDiffAt_map_inverse.comp z hF
  have hh : (fun y => (F y).inverse) =
      (fun y => (isometry x d S hS hAb anchor (e y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv _
  change ContDiffAt ℝ ∞ (fun y => (F y).inverse) z at hs
  rwa [hh] at hs
end Parameter

#print axioms isometry_smoothAt
#print axioms physical_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingGlobal
