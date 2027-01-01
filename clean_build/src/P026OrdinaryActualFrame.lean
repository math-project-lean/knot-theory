import P026TrivialityActualAmbientNonzero
import P026TruthAuditOrdinaryCoefficientSmooth

/-! Whole-chart ordinary frames and coefficients from the proved original
ambient bundle construction. One section is chosen once for the original
bundle and used throughout the unchanged ordinary atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809

universe u
section Ambient
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def actualAmbientSection : ∀ q, E.AmbientFiber q :=
  (P026Triviality.exists_originalAmbient_smooth_nonzero G E).choose

theorem actualAmbientSection_smooth :
    ASDReference.SmoothAmbientSection E (actualAmbientSection E) :=
  (P026Triviality.exists_originalAmbient_smooth_nonzero G E).choose_spec.1

theorem actualAmbientSection_nonzero (q : Completion.Ambient d) :
    actualAmbientSection E q ≠ 0 :=
  (P026Triviality.exists_originalAmbient_smooth_nonzero G E).choose_spec.2 q
end Ambient

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- No section or frame is an extra premise of this ordinary constructor. -/
def actualOrdinaryWitness (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :
    OrdinarySectionWitness x d S β q v where
  sectionValue := actualAmbientSection S.bundle
  smooth := actualAmbientSection_smooth S.bundle
  nonzero := by
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    intro z _hz
    exact actualAmbientSection_nonzero S.bundle (ordinaryPoint x d S q v z).val

def actualOrdinaryUnitaryFrame (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    SU2Model ≃ₗᵢ[ℂ] S.bundle.Fiber (ordinaryPoint x d S q v z) :=
  ordinaryUnitaryFrame x d S β q v (actualOrdinaryWitness x d S β q v) z hz

def actualOrdinaryAdjointFrame (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    AdjointModel ≃ₗᵢ[ℝ] Fiber S.bundle (ordinaryPoint x d S q v z) :=
  ordinaryAdjointFrame x d S β q v (actualOrdinaryWitness x d S β q v) z hz

def actualOrdinaryCoefficients (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :
    ordinarySource x d S β q v → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  ordinaryCoefficients x d S β q v (actualOrdinaryWitness x d S β q v)

theorem actualOrdinaryCoefficients_smooth (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel) ∞
      (actualOrdinaryCoefficients x d S β q v) :=
  ordinaryCoefficients_smooth x d S β q v (actualOrdinaryWitness x d S β q v)

theorem actualOrdinaryCoefficients_original_read (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ (w : Model 4) (T : AdjointModel),
    actualOrdinaryCoefficients x d S β q v z w T =
      (actualOrdinaryAdjointFrame x d S β q v z.val z.property).symm
        (S.nativeAdjoint.val
          (originalFrameSection S.bundle (actualAmbientSection S.bundle)
            (actualAmbientSection_smooth S.bundle) T)
          (ordinaryPoint x d S q v z.val)
          (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z.val w)) :=
  ordinaryCoefficients_actual_read x d S β q v (actualOrdinaryWitness x d S β q v) z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
