import P026OrdinaryRetainedConnection

/-! The one original global adjoint frame compared with the genuine
original product-end frame. This construction works at every end point,
without passing through a retained surface chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open NativeCoverCoefficientCurvature NativeEndHilbertAlongMap NativeProductEndAdjointFrame PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection SourceActualTwoCapEndReference
open SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
local instance endFrameGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance endFrameSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace

/-- Global original-frame coordinates to actual end-frame coordinates.
The value outside the end is immaterial to every local readback below. -/
def actualGlobalToEndFrame (side : Bool) (q : Complement G) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if hq : q.val ∈ actualEndOpen G side then
    (actualOriginalFrame E q).trans (actualEndAdjointFrame E side q hq)
  else LinearIsometryEquiv.refl ℝ _

theorem actualGlobalToEndFrame_read (side : Bool) (q : Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : AdjointModel) :
    actualGlobalToEndFrame E side q A =
      actualEndAdjointFrame E side q hq (actualOriginalFrame E q A) := by
  simp only [actualGlobalToEndFrame, dite_eq_left hq, LinearIsometryEquiv.trans_apply]

theorem actualGlobalToEndFrame_physical (side : Bool) (q : Complement G)
    (hq : q.val ∈ actualEndOpen G side) (T : Fiber E q) :
    actualGlobalToEndFrame E side q ((actualOriginalFrame E q).symm T) =
      actualEndModelValue E side q T := by
  rw [actualGlobalToEndFrame_read E side q hq,
    LinearIsometryEquiv.apply_symm_apply, actualEndModelValue_frame E side q hq]

theorem actualGlobalToEndFrame_column_germ (side : Bool) (q : Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : AdjointModel) :
    (fun r => actualGlobalToEndFrame E side r A) =ᶠ[𝓝 q]
      actualEndModelSection E side
        (originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) A) := by
  filter_upwards [(physicalEndOpen G side).isOpen.mem_nhds hq] with r hr
  rw [actualGlobalToEndFrame_read E side r hr]
  change actualEndAdjointFrame E side r hr (actualOriginalFrame E r A) =
    actualEndModelValue E side r
      (originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) A r)
  rw [actualOriginalFrame_section, actualEndModelValue_frame E side r hr]

theorem actualGlobalToEndFrame_smoothAt (J : ASDAdjoint.Geometry E)
    (side : Bool) (q : Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ModelEnd) ∞
      (fun r => (actualGlobalToEndFrame E side r).toContinuousLinearEquiv.toContinuousLinearMap) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply P026TruthAudit.contMDiffAt_clm_apply_iff.mpr
  intro A
  apply (actualEndModelSection_contMDiffAt E J side _ (actualOriginalFrame_smooth E J A) q hq).congr_of_eventuallyEq
  exact actualGlobalToEndFrame_column_germ E side q hq A

theorem actualEndToGlobalFrame_smoothAt (J : ASDAdjoint.Geometry E)
    (side : Bool) (q : Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ModelEnd) ∞
      (fun r => (actualGlobalToEndFrame E side r).symm.toContinuousLinearEquiv.toContinuousLinearMap) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := fun r => (actualGlobalToEndFrame E side r).toContinuousLinearEquiv.toContinuousLinearMap
  have hH := actualGlobalToEndFrame_smoothAt E J side q hq
  have hi : (H q).IsInvertible := ⟨(actualGlobalToEndFrame E side q).toContinuousLinearEquiv, rfl⟩
  have hs := hi.contDiffAt_map_inverse.comp_contMDiffAt hH
  have heq : (fun r => (H r).inverse) =
      (fun r => (actualGlobalToEndFrame E side r).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext r
    exact ContinuousLinearMap.inverse_equiv _
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, ModelEnd) ∞ (fun r => (H r).inverse) q at hs
  rw [heq] at hs
  exact hs

variable (J : ASDAdjoint.Geometry E) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (boundary : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E boundary Aref)

/-- The original end connection coefficient on its literal ambient tangent. -/
def actualEndBoundaryCoefficient (side : Bool) (anchor : physicalEndOpen G side)
    (q : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) q → ModelEnd := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X
  exact actualEndModelCoefficient
    ⟨(boundary side).val (endBoundary G side anchor q)
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X), (boundary side).property.1 _ _⟩

include hA
/-- The actual same global frame obeys the full original end connection law. -/
theorem actualGlobalToEndFrame_referencePDE (side : Bool) (anchor : physicalEndOpen G side)
    (q : Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (X : TangentSpace (𝓡 4) q) (A : AdjointModel),
    mvfderiv (𝓡 4) (fun r => actualGlobalToEndFrame E side r A) q X +
      actualEndBoundaryCoefficient (G := G) boundary side anchor q X (actualGlobalToEndFrame E side q A) =
    actualGlobalToEndFrame E side q (actualOriginalCoefficients E J Aref Dref q X A) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X A
  let T := originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E) A
  have hg := actualGlobalToEndFrame_column_germ E side q hq A
  have hd : mvfderiv (𝓡 4) (fun r => actualGlobalToEndFrame E side r A) q =
      mvfderiv (𝓡 4) (actualEndModelSection E side T) q := hg.mfderiv_eq
  have hv : actualGlobalToEndFrame E side q A = actualEndModelValue E side q (T q) :=
    hg.self_of_nhds
  have he := actualEndModelReference_physical E J Aref Dref boundary hA side anchor
    T (actualOriginalFrame_smooth E J A) q hq ht X
  rw [hd, hv, actualOriginalCoefficients_read]
  exact he.symm.trans (actualGlobalToEndFrame_physical E side q hq _).symm

/-- Pull the same PDE along any actual smooth physical point map. -/
theorem actualGlobalToEndFrame_referencePDE_along (side : Bool) (anchor : physicalEndOpen G side)
    (P : Model 4 → Complement G) (z : Model 4)
    (hq : (P z).val ∈ actualEndOpen G side) (ht : 1 < actualAttachedTime d (P z).val) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z → ∀ (v : Model 4) (A : AdjointModel),
    fderiv ℝ (fun y => actualGlobalToEndFrame E side (P y) A) z v +
      actualEndBoundaryCoefficient (G := G) boundary side anchor (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) (actualGlobalToEndFrame E side (P z) A) =
    actualGlobalToEndFrame E side (P z)
      (actualOriginalCoefficients E J Aref Dref (P z) (mfderiv (𝓡 4) (𝓡 4) P z v) A) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hP v A
  have hH := (actualGlobalToEndFrame_smoothAt E J side (P z) hq).clm_apply
    (contMDiffAt_const (c := A))
  have hd := ((hH.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hP.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hdv : fderiv ℝ (fun y => actualGlobalToEndFrame E side (P y) A) z v =
      mvfderiv (𝓡 4) (fun q => actualGlobalToEndFrame E side q A) (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) :=
    congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hd.fderiv
  rw [hdv]
  exact actualGlobalToEndFrame_referencePDE E J Aref Dref boundary hA side anchor
    (P z) hq ht _ A

#print axioms actualGlobalToEndFrame_smoothAt
#print axioms actualEndToGlobalFrame_smoothAt
#print axioms actualGlobalToEndFrame_referencePDE_along
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
