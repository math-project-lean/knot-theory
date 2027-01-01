import P026MixedIncomingOperators

/-! The canonical regular incoming operator is parallel in every true
source tangent slot. The only geometric inputs here describe an actual
smooth collar parameterization and its literal physical posting. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingOperators
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG13 Geometry.GG17 Geometry.GG20 Geometry.GG25Canonical
open Geometry.GG26CanonicalFibre Window812 P012Original GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapComplement
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingRadialProjection001 SourceActualTwoCapFrameConnection
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open NativeProductEndAdjointFrame PositiveWeightSupply NativeOrbifoldBaseDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (p : Completion.Surface d.disk)
local instance : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

/-- The exact pullback tangent of a genuine incoming collar parameter map
is the tangent of the same original covering point map. -/
theorem regularPosting_derivative (aEnd : physicalEndOpen S.completion false)
    (T : Model 4 → Model 4) (R : Model 4 → (Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)) (y : Model 4)
    (hy : T y ∈ OffAxisSource n (S.atlas.charts p).chart)
    (hT : ContDiffAt ℝ ∞ T y) (hRmap : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ R y) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ((Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R)
      =ᶠ[𝓝 y] (coverBaseExtension S.bundle (S.atlas.charts p) aEnd.val ∘ T)) →
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting
        x d n S.completion) (R y) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R y v) =
      coverTangent n (S.atlas.charts p).chart ⟨T y, hy⟩ (fderiv ℝ T y v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro he
  let W := Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion
  let F := coverBaseExtension S.bundle (S.atlas.charts p) aEnd.val
  have hW := (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_smooth
    x d n S.completion (R y)).mdifferentiableAt (by simp)
  have hF := (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts p) aEnd.val
    ⟨T y, hy⟩).mdifferentiableAt (by simp)
  have hleft := (hW.hasMFDerivAt.comp y
    (hRmap.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hright := (hF.hasMFDerivAt.comp y
    (hT.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hv := congrArg (fun L : Model 4 →L[ℝ] Model 4 => L v)
    (hleft.symm.trans (hd.trans hright))
  change mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) W (R y) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R y v) =
    mfderiv (𝓡 4) (𝓡 4) F (T y) (fderiv ℝ T y v) at hv
  exact hv.trans (coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts p) aEnd.val
    ⟨T y, hy⟩ (fderiv ℝ T y v))

/-- The original incoming gauge equation pulled through an actual smooth
collar lift, with the original boundary coefficient in every tangent slot. -/
theorem regularGauge_parallel (aEnd : physicalEndOpen S.completion false)
    (T : Model 4 → Model 4) (R : Model 4 → (Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)) (y : Model 4)
    (hy : T y ∈ OffAxisSource n (S.atlas.charts p).chart)
    (hT : ContDiffAt ℝ ∞ T y) (hRmap : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ R y)
    (v : Model 4) (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ((Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R)
      =ᶠ[𝓝 y] (coverBaseExtension S.bundle (S.atlas.charts p) aEnd.val ∘ T)) →
    fderiv ℝ (fun t => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R t) A) y v +
      originalEndTangentCoefficient S p false aEnd ⟨T y, hy⟩ (fderiv ℝ T y v)
        (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro he
  let W := Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion
  have hp : W (R y) = coverPoint n (S.atlas.charts p).chart ⟨T y, hy⟩ :=
    he.self_of_nhds.trans (coverBaseExtension_apply S.bundle (S.atlas.charts p) aEnd.val ⟨T y, hy⟩)
  dsimp only [W] at hp
  have hpush := regularPosting_derivative x d S p aEnd T R y hy hT hRmap v he
  have hg := Geometry.P012IncomingFrame.frame_all_tangent_slots x d S hS anchor hR hAb
    aEnd (R y) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R y v) A
  have hcol := (Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
    (contMDiff_const (c := A))
  have hd := (((hcol (R y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    (hRmap.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hdv : fderiv ℝ (fun t => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R t) A) y v =
      mvfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun r => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb r A)
        (R y) (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) R y v) :=
    congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hd.fderiv
  rw [hdv]
  dsimp only at hg
  erw [hpush, hp] at hg
  exact hg

/-- Full canonical regular reference PDE, derived from the original end
frame connection and the actual incoming native gauge. -/
theorem regularOperator_parallel (aEnd : physicalEndOpen S.completion false)
    (T : Model 4 → Model 4) (R : Model 4 → (Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)) (y : Model 4)
    (hy : T y ∈ OffAxisSource n (S.atlas.charts p).chart)
    (hend : (coverPoint n (S.atlas.charts p).chart ⟨T y, hy⟩).val ∈ actualEndOpen S.completion false)
    (ht : 1 < actualAttachedTime d.disk (coverPoint n (S.atlas.charts p).chart ⟨T y, hy⟩).val)
    (hT : ContDiffAt ℝ ∞ T y) (hRmap : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ R y)
    (v : Model 4) (a : V S hS hAb anchor) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ((Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R)
      =ᶠ[𝓝 y] (coverBaseExtension S.bundle (S.atlas.charts p) aEnd.val ∘ T)) →
    fderiv ℝ (fun t => regularOperator x d S hS hAb anchor hR p (T t)
        (incomingAttachmentComplementPoint x d (R t)) a) y v +
      referenceCoverCoefficients S hS p (T y) (fderiv ℝ T y v)
        (regularOperator x d S hS hAb anchor hR p (T y)
          (incomingAttachmentComplementPoint x d (R y)) a) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro he
  let A := (initialFrame S hS hAb anchor).symm a
  let H := actualEndToOriginalModelField S.bundle (S.atlas.charts p) false
  let K := fun t => Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R t) A
  have hH := (actualEndToOriginalModelField_contDiffAt S.bundle (S.atlas.charts p)
    false ⟨T y, hy⟩ hend).differentiableAt (by simp)
  have hHt := hH.hasFDerivAt.comp y (hT.differentiableAt (by simp)).hasFDerivAt
  have hK : ContDiffAt ℝ ∞ K y :=
    (((Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
      (contMDiff_const (c := A))).contMDiffAt.comp y hRmap).contDiffAt
  have hprod := hHt.clm_apply (hK.differentiableAt (by simp)).hasFDerivAt
  have hdv : fderiv ℝ (fun t => H (T t) (K t)) y v =
      H (T y) (fderiv ℝ K y v) + fderiv ℝ H (T y) (fderiv ℝ T y v) (K y) := by
    have hh := congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hprod.fderiv
    exact hh
  have hg := regularGauge_parallel x d S hS hAb anchor hR p aEnd T R y hy hT hRmap v A he
  have hc := actualEndToOriginalModelField_referencePDE S hS p false aEnd
    ⟨T y, hy⟩ hend ht (fderiv ℝ T y v) (K y)
  change fderiv ℝ (fun t => H (T t) (K t)) y v +
    referenceCoverCoefficients S hS p (T y) (fderiv ℝ T y v) (H (T y) (K y)) = 0
  rw [hdv]
  calc
    _ = H (T y) (fderiv ℝ K y v) +
        (fderiv ℝ H (T y) (fderiv ℝ T y v) (K y) +
          referenceCoverCoefficients S hS p (T y) (fderiv ℝ T y v) (H (T y) (K y))) :=
      add_assoc _ _ _
    _ = H (T y) (fderiv ℝ K y v) +
        H (T y) (originalEndTangentCoefficient S p false aEnd ⟨T y, hy⟩ (fderiv ℝ T y v) (K y)) :=
      congrArg (fun b => H (T y) (fderiv ℝ K y v) + b) hc
    _ = H (T y) (fderiv ℝ K y v +
        originalEndTangentCoefficient S p false aEnd ⟨T y, hy⟩ (fderiv ℝ T y v) (K y)) :=
      (H (T y)).map_add _ _ |>.symm
    _ = 0 := by rw [hg]; exact (H (T y)).map_zero

#print axioms regularPosting_derivative
#print axioms regularGauge_parallel
#print axioms regularOperator_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingOperators
