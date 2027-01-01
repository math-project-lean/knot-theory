import P026IncomingGlobalOperator
import P026IncomingCollarParameter

/-! The exact incoming P012 gauge is parallel in the one actual global
original frame along every smooth literal collar/physical posting. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026IncomingGlobal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open NativeCoverCoefficientCurvature NativeEndHilbertAlongMap NativeProductEndAdjointFrame PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection SourceActualTwoCapEndReference
open SourceActualTwoCapAdjointParallelGauge SourceActualIncomingNativeCapGauge001
open SourceActualTwoCapComplement
open SourceActualIncomingRadialProjection001 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open P026Ordinary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance incomingParallelEndGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance incomingParallelEndSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace

/-- Actual P012 all-tangent equation through the SAME physical map. -/
theorem gauge_parallel_along (aEnd : physicalEndOpen S.completion false)
    (P : Model 4 → Complement S.completion)
    (R : Model 4 → Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)
    (z : Model 4)
    (hRmap : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ R z) (v : Model 4) (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ((Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R) =ᶠ[𝓝 z] P) →
    fderiv ℝ (fun y => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A) z v +
      actualEndBoundaryCoefficient (G := S.completion) S.boundary false aEnd (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v)
        (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R z) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro he
  have hp : Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion (R z) = P z :=
    he.self_of_nhds
  have hW := (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_smooth
    x d n S.completion (R z)).mdifferentiableAt (by simp)
  have hleft := (hW.hasMFDerivAt.comp z
    (hRmap.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hpush :
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4)
        (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion)
        (R z) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R z v) =
      mfderiv (𝓡 4) (𝓡 4) P z v :=
    congrArg (fun L : Model 4 →L[ℝ] Model 4 => L v) (hleft.symm.trans hd)
  have hg := Geometry.P012IncomingFrame.frame_all_tangent_slots x d S hS anchor hR hAb
    aEnd (R z) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R z v) A
  have hcol := (Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
    (contMDiff_const (c := A))
  have hdcol := (((hcol (R z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hRmap.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hdv : fderiv ℝ (fun y => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A) z v =
      mvfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun r => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb r A)
        (R z) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R z v) :=
    congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hdcol.fderiv
  rw [hdv]
  dsimp only at hg
  erw [hpush, hp] at hg
  exact hg

/-- No retained chart, PDE, or extra frame is an input. The actual P012
parallel law supplies the end input, and the original frame change is the
one constructed from S.bundle. -/
theorem parallel_along (P : Model 4 → Complement S.completion)
    (R : Model 4 → Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)
    (z : Model 4)
    (hRmap : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ R z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z →
    ((Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R) =ᶠ[𝓝 z] P) →
    ∀ (v : Model 4) (A : AdjointModel),
    fderiv ℝ (fun y => isometry x d S hS hAb anchor hR (P y) (incomingAttachmentComplementPoint x d (R y)) A) z v +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v)
        (isometry x d S hS hAb anchor hR (P z) (incomingAttachmentComplementPoint x d (R z)) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP he v A
  have hp : Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion (R z) = P z :=
    he.self_of_nhds
  have hq : (P z).val ∈ actualEndOpen S.completion false := by
    rw [← hp]
    exact Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion (R z)
  have ht : 1 < actualAttachedTime d.disk (P z).val := by
    rw [← hp]
    exact P026IncomingCollarParameter.posting_deep x d n S (R z)
  let aEnd : physicalEndOpen S.completion false := ⟨P z, hq⟩
  let K := fun y => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A
  have hK : ContDiffAt ℝ ∞ K z :=
    (((Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
      (contMDiff_const (c := A))).contMDiffAt.comp z hRmap).contDiffAt
  have hk := gauge_parallel_along x d S hS hAb anchor hR aEnd P R z hRmap v A he
  exact actualEndParallel_toGlobal S.bundle S.adjoint S.reference S.nativeAdjoint S.boundary hS.ends
    false aEnd P K z hq ht hP hK v hk

#print axioms gauge_parallel_along
#print axioms parallel_along
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026IncomingGlobal
