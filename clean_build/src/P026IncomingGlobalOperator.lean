import P026EndGaugeParallel
import P026MixedIncomingOperators

/-! The actual incoming cap gauge in the one original global frame.
This operator is defined directly at every original complement point,
without choosing a retained chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open NativeCoverCoefficientCurvature NativeEndHilbertAlongMap NativeProductEndAdjointFrame PositiveWeightSupply
open NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection SourceActualTwoCapEndReference
open SourceActualTwoCapAdjointParallelGauge SourceActualIncomingNativeCapGauge001
open SourceActualTwoCapComplement
open SourceActualIncomingRadialProjection001 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG28Construction P026GG28MixedPhysical P026Ordinary

universe u
namespace P026Ordinary
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem actualGlobalToEndFrame_bracket (side : Bool) (q : Complement G) (A B : AdjointModel) :
    actualGlobalToEndFrame E side q (nativeBracket A B) =
      nativeBracket (actualGlobalToEndFrame E side q A) (actualGlobalToEndFrame E side q B) := by
  classical
  by_cases hq : q.val ∈ actualEndOpen G side
  · rw [actualGlobalToEndFrame_read E side q hq,
      actualGlobalToEndFrame_read E side q hq, actualGlobalToEndFrame_read E side q hq,
      actualOriginalFrame_bracket]
    exact nativeUnitaryAdjointConjugate_commutator (actualEndUnitaryFrame E side q hq) _ _
  · simp only [actualGlobalToEndFrame, dite_eq_right hq]
    rfl

theorem actualEndToGlobalFrame_bracket (side : Bool) (q : Complement G) (A B : AdjointModel) :
    (actualGlobalToEndFrame E side q).symm (nativeBracket A B) =
      nativeBracket ((actualGlobalToEndFrame E side q).symm A) ((actualGlobalToEndFrame E side q).symm B) := by
  apply (actualGlobalToEndFrame E side q).injective
  rw [LinearIsometryEquiv.apply_symm_apply, actualGlobalToEndFrame_bracket,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
end P026Ordinary

namespace P026IncomingGlobal
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance globalEndGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance globalEndSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace

/-- Incoming cap model to the same original global model. -/
def isometry (p : Complement S.completion) (q : incomingComplementOpen) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (actualModelGaugeIsometry (actualIncomingNativeCapGauge S hS anchor hR hAb q)).trans
    (actualGlobalToEndFrame S.bundle false p).symm

theorem isometry_apply (p : Complement S.completion) (q : incomingComplementOpen) (A : AdjointModel) :
    isometry x d S hS hAb anchor hR p q A =
    (actualGlobalToEndFrame S.bundle false p).symm
      (actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q) A) := rfl

theorem isometry_bracket (p : Complement S.completion) (q : incomingComplementOpen) (A B : AdjointModel) :
    isometry x d S hS hAb anchor hR p q (nativeBracket A B) =
      nativeBracket (isometry x d S hS hAb anchor hR p q A)
        (isometry x d S hS hAb anchor hR p q B) := by
  simp only [isometry_apply, actualModelGaugeOperator_bracket, actualEndToGlobalFrame_bracket]

theorem isometry_orientation (p : Complement S.completion) (q : incomingComplementOpen)
    (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun j => isometry x d S hS hAb anchor hR p q (v j)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (isometry_bracket x d S hS hAb anchor hR p q) v

theorem isometry_smoothAt (P : Model 4 → Complement S.completion)
    (Q : Model 4 → incomingComplementOpen) (z : Model 4)
    (hq : (P z).val ∈ actualEndOpen S.completion false) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z → ContMDiffAt (𝓡 4) (𝓡 4) ∞ Q z →
    ContDiffAt ℝ ∞ (fun y => (isometry x d S hS hAb anchor hR (P y) (Q y)).toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP hQ
  have hH := ((actualEndToGlobalFrame_smoothAt S.bundle S.adjoint false (P z) hq).comp z hP).contDiffAt
  have hK := ((actualIncomingNativeCapGauge_operator_smooth S hS anchor hR hAb).contMDiffAt.comp z hQ).contDiffAt
  exact hH.clm_comp hK

theorem inverse_smoothAt (P : Model 4 → Complement S.completion)
    (Q : Model 4 → incomingComplementOpen) (z : Model 4)
    (hq : (P z).val ∈ actualEndOpen S.completion false) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z → ContMDiffAt (𝓡 4) (𝓡 4) ∞ Q z →
    ContDiffAt ℝ ∞ (fun y => (isometry x d S hS hAb anchor hR (P y) (Q y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP hQ
  let F := fun y => (isometry x d S hS hAb anchor hR (P y) (Q y)).toContinuousLinearEquiv.toContinuousLinearMap
  have hF := isometry_smoothAt x d S hS hAb anchor hR P Q z hq hP hQ
  have hi : (F z).IsInvertible := ⟨(isometry x d S hS hAb anchor hR (P z) (Q z)).toContinuousLinearEquiv, rfl⟩
  have hs := hi.contDiffAt_map_inverse.comp z hF
  have he : (fun y => (F y).inverse) =
      (fun y => (isometry x d S hS hAb anchor hR (P y) (Q y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv _
  change ContDiffAt ℝ ∞ (fun y => (F y).inverse) z at hs
  rwa [he] at hs

/-- Exact original physical frame reading on the actual punctured collar. -/
theorem physical_read (r : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d) (A : AdjointModel) :
    actualOriginalFrame S.bundle (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion r)
      (isometry x d S hS hAb anchor hR
        (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion r)
        (incomingAttachmentComplementPoint x d r) A) =
      Geometry.P012IncomingFrame.frame x d S hS anchor hR hAb r A := by
  let p := Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion r
  have hp := Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion r
  apply (actualEndAdjointFrame S.bundle false p hp).injective
  rw [← actualGlobalToEndFrame_read S.bundle false p hp,
    isometry_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (Geometry.P012IncomingFrame.frame_readback x d S hS anchor hR hAb r A).symm

#print axioms isometry_smoothAt
#print axioms inverse_smoothAt
#print axioms physical_read
end P026IncomingGlobal
end KnotHolonomy.ContractRevision20261117.SourceForward0306
