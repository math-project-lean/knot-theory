import P026TruthAuditOrdinaryCoefficientReadback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Smoothness of the actual ordinary coefficients, with the derivative of
the unchanged physical point map and the original adjoint connection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
section GenericFrame
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
  (σ : ∀ q, E.AmbientFiber q) (hσ : ASDReference.SmoothAmbientSection E σ)
  (J : ASDAdjoint.Geometry E)

theorem originalFrameCoordinatesAlong_contMDiffAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (P : M → originalSectionOpen E σ hσ)
    (T : ∀ z, ASDAdjoint.Fiber E (P z).val) (z : M) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z →
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨(P p).val, T p⟩ : TotalSpace AdjointModel (ASDAdjoint.Fiber E))) z →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞
      (fun p => (originalSectionAdjointFrame E σ hσ (P p)).symm (T p)) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hP hT
  let e := trivializationAt AdjointModel (ASDAdjoint.Fiber E) (P z).val
  have hz : (P z).val ∈ e.baseSet :=
    mem_baseSet_trivializationAt AdjointModel (ASDAdjoint.Fiber E) (P z).val
  rw [Bundle.contMDiffAt_totalSpace] at hT
  have hprod := ((originalAdjointFrameMatrix_inverse_smooth E σ hσ J (P z).val (P z) hz).comp z hP).clm_apply hT.2
  apply hprod.congr_of_eventuallyEq
  have hnear : ∀ᶠ p in 𝓝 z, (P p).val ∈ e.baseSet :=
    (continuous_subtype_val.continuousAt.comp hP.continuousAt) (e.open_baseSet.mem_nhds hz)
  filter_upwards [hnear] with p hp
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
  exact (originalAdjointFrameMatrix_inverse_read E σ hσ J (P z).val (P p) hp (T p)).symm

theorem originalFrameDerivative_contMDiffAt
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (T : AdjointModel) (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] AdjointModel)) ∞
      (fun p => (⟨p, Dref.val (originalFrameSection E σ hσ T) p⟩ :
        TotalSpace (Model 4 →L[ℝ] AdjointModel)
          (fun p => TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p))) q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  apply nativeSmoothConnection_contMDiffAt_of_local AdjointModel Dref.val
    Dref.property.1 (originalFrameSection E σ hσ T)
    (originalSectionOpen E σ hσ) (originalSectionOpen E σ hσ).isOpen
  · intro p hp
    exact (originalFrameSection_contMDiffAt E σ hσ J T ⟨p, hp⟩).contMDiffWithinAt
  · exact q.property

end GenericFrame

theorem modelDerivativeAction_contMDiffAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (P : Model 4 → M) (z : Model 4) (w : Model 4)
    (hP : ContMDiffAt (𝓡 4) (𝓡 4) ∞ P z) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod (𝓡 4)) ∞
      (fun p => (⟨P p, mfderiv (𝓡 4) (𝓡 4) P p w⟩ : TangentBundle (𝓡 4) M)) z := by
  have hconst : ContMDiffAt (𝓡 4) ((𝓡 4).prod (𝓡 4)) ∞
      (fun p : Model 4 => (⟨p, w⟩ : TangentBundle (𝓡 4) (Model 4))) z := by
    rw [← contMDiffWithinAt_univ]
    exact contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mpr contDiffWithinAt_const
  exact (hP.mfderiv_const (by simp)).clm_apply_of_inCoordinates hconst hP

open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem ordinaryCoefficients_smooth (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel) ∞
      (ordinaryCoefficients x d S β q v W) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro z
  apply P026TruthAudit.contMDiffAt_clm_apply_iff.mpr
  intro w
  apply P026TruthAudit.contMDiffAt_clm_apply_iff.mpr
  intro T
  let P := ordinaryPoint x d S q v
  have hP := ordinaryPoint_contMDiffAt x d S β q v z.val z.property
  have hD := originalFrameDerivative_contMDiffAt S.bundle W.sectionValue W.smooth S.adjoint
    S.reference S.nativeAdjoint T (ordinaryNonzeroPoint x d S β q v W z)
  have hAction := (hD.comp z.val hP).clm_bundle_apply
    (modelDerivativeAction_contMDiffAt P z.val w hP)
  have hActionO := hAction.comp z contMDiff_subtype_val.contMDiffAt
  exact originalFrameCoordinatesAlong_contMDiffAt S.bundle W.sectionValue W.smooth S.adjoint
    (ordinaryNonzeroPoint x d S β q v W) _ z
    (ordinaryNonzeroPoint_smooth x d S β q v W).contMDiffAt hActionO

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
