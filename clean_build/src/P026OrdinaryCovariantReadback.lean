import P026OriginalFrameLeibniz
import P026OrdinaryGlobalFrame
import P026OrdinaryCurvature

/-! Exact original native derivative in the actual once-chosen global
frame, then in every unchanged ordinary chart through its true mfderiv. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026OrdinaryCurvature P026Connection

universe u
section Original
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem actualOriginalPoint_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualOriginalPoint E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff
    (originalSectionOpen E (actualAmbientSection E) (actualAmbientSection_smooth E))
    (actualOriginalPoint E)).1
  exact contMDiff_id

def actualOriginalCoordinates (T : Section E) (q : Complement G) : AdjointModel :=
  (actualOriginalFrame E q).symm (T q)

theorem actualOriginalCoordinates_contMDiffAt (J : ASDAdjoint.Geometry E)
    (T : Section E) (q : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, T p⟩ : TotalSpace AdjointModel (Fiber E))) q →
    ContMDiffAt (𝓡 4) 𝓘(ℝ, AdjointModel) ∞ (actualOriginalCoordinates E T) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  exact originalFrameCoordinatesAlong_contMDiffAt E (actualAmbientSection E)
    (actualAmbientSection_smooth E) J (actualOriginalPoint E) T q
    (actualOriginalPoint_smooth E).contMDiffAt hT

theorem actualOriginalFrameField_coordinates (T : Section E) :
    originalFrameField E (actualAmbientSection E) (actualAmbientSection_smooth E)
      (actualOriginalCoordinates E T) = T := by
  funext q
  change originalFrameSection E (actualAmbientSection E) (actualAmbientSection_smooth E)
    (actualOriginalCoordinates E T q) q = T q
  rw [actualOriginalFrame_section]
  exact (actualOriginalFrame E q).apply_symm_apply (T q)

theorem actualOriginalCoordinates_covariant (J : ASDAdjoint.Geometry E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (T : Section E) (q : Complement G) (w : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, T p⟩ : TotalSpace AdjointModel (Fiber E))) q →
    (actualOriginalFrame E q).symm (Dref.val T q w) =
      mvfderiv (𝓡 4) (actualOriginalCoordinates E T) q w +
        originalFrameConnection E (actualAmbientSection E) (actualAmbientSection_smooth E)
          J Aref Dref (actualOriginalPoint E q) w (actualOriginalCoordinates E T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hT
  have h := originalFrameField_covariant E (actualAmbientSection E)
    (actualAmbientSection_smooth E) J Aref Dref (actualOriginalCoordinates E T)
    (actualOriginalPoint E q) w (actualOriginalCoordinates_contMDiffAt E J T q hT)
  rw [actualOriginalFrameField_coordinates E T] at h
  exact h
end Original

open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def actualOrdinaryLift (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (T : Section S.bundle) :
    Model 4 → AdjointModel :=
  fun z => actualOriginalCoordinates S.bundle T (ordinaryPoint x d S q v z)

theorem actualOrdinaryLift_smooth (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T) :
    ContDiffOn ℝ ∞ (actualOrdinaryLift x d S q v T) (ordinarySource x d S β q v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro z hz
  have hP := ordinaryPoint_contMDiffAt x d S β q v z hz
  have hC := actualOriginalCoordinates_contMDiffAt S.bundle S.adjoint T
    (ordinaryPoint x d S q v z) hT.contMDiffAt
  exact (hC.comp z hP).contDiffAt.contDiffWithinAt

/-- Every genuine smooth original section obeys the literal chart d+A
formula, with the derivative of the same unchanged physical point map. -/
theorem actualOrdinaryDirection_original (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    localDerivative (actualCoefficients x d S β q v) (actualOrdinaryLift x d S q v T) z w =
      (actualOrdinaryAdjointFrame x d S β q v z hz).symm
        (S.nativeAdjoint.val T (ordinaryPoint x d S q v z)
          (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z w)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ordinaryPoint x d S q v
  let f := actualOriginalCoordinates S.bundle T
  have hP := ordinaryPoint_contMDiffAt x d S β q v z hz
  have hf := actualOriginalCoordinates_contMDiffAt S.bundle S.adjoint T (P z) hT.contMDiffAt
  have hdf : HasFDerivAt (actualOrdinaryLift x d S q v T)
      ((mfderiv (𝓡 4) 𝓘(ℝ, AdjointModel) f (P z)).comp
        (mfderiv (𝓡 4) (𝓡 4) P z)) z :=
    ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hP.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hn := actualOriginalCoordinates_covariant S.bundle S.adjoint S.reference S.nativeAdjoint
    T (P z) (mfderiv (𝓡 4) (𝓡 4) P z w) hT.contMDiffAt
  have hd : fderiv ℝ (actualOrdinaryLift x d S q v T) z w =
      mvfderiv (𝓡 4) f (P z) (mfderiv (𝓡 4) (𝓡 4) P z w) := by
    exact congrArg (fun R : Model 4 →L[ℝ] AdjointModel => R w) hdf.fderiv
  unfold localDerivative
  rw [hd, actualCoefficients_on x d S β q v ⟨z, hz⟩]
  exact hn.symm

#print axioms actualOriginalCoordinates_covariant
#print axioms actualOrdinaryDirection_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
