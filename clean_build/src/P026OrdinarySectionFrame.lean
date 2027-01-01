import P012WholeOriginal
import Ordinary1040RegularPiece

/-! Actual ordinary-chart frames from an internally constructed section.
The section witness is an intermediate construction interface.  Its existence
on every unchanged selected ordinary chart remains a proof obligation of the
whole P026 constructor and is not an added external premise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026
open NativeActualSectionUnitaryFrame NativeActualSectionUnitaryFrameRegularity
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
section NativeSection
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (B : NativeSU2Bundle.{u} M)
  (σ : ∀ q, B.Fiber q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model B.Fiber)))

def sectionNonzeroOpen : TopologicalSpace.Opens M :=
  ⟨{q | 0 < ‖σ q‖ ^ 2},
    isOpen_lt continuous_const (B.normSquare_smooth.comp hσ).continuous⟩

theorem sectionNonzeroOpen_mem (q : M) :
    q ∈ sectionNonzeroOpen B σ hσ ↔ σ q ≠ 0 := by
  change 0 < ‖σ q‖ ^ 2 ↔ σ q ≠ 0
  rw [sq_pos_iff, norm_ne_zero_iff]

theorem sectionNonzeroOpen_nonzero (q : sectionNonzeroOpen B σ hσ) : σ q.val ≠ 0 :=
  (sectionNonzeroOpen_mem B σ hσ q.val).1 q.property

def sectionUnitaryFrame (q : sectionNonzeroOpen B σ hσ) : SU2Model ≃ₗᵢ[ℂ] B.Fiber q.val :=
  actualNativeUnitFrame B q.val
    (actualNativeSectionWeight B σ (sectionNonzeroOpen B σ hσ) q • σ q.val)
    (actualNativeSectionWeight_norm B σ (sectionNonzeroOpen B σ hσ)
      (sectionNonzeroOpen_nonzero B σ hσ) q)

theorem sectionUnitaryFrame_inner (q : sectionNonzeroOpen B σ hσ) (v w : SU2Model) :
    inner ℂ (sectionUnitaryFrame B σ hσ q v) (sectionUnitaryFrame B σ hσ q w) =
      inner ℂ v w := (sectionUnitaryFrame B σ hσ q).inner_map_map v w

theorem sectionUnitaryFrame_determinant (q : sectionNonzeroOpen B σ hσ) (v w : SU2Model) :
    B.determinant q.val ![sectionUnitaryFrame B σ hσ q v, sectionUnitaryFrame B σ hσ q w] =
      v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0 :=
  actualNativeUnitFrame_determinant B q.val _ _ v w

variable [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

theorem sectionUnitaryFrame_total_contMDiff :
    let U := sectionNonzeroOpen B σ hσ
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun z : U × SU2Model =>
        (⟨z.1, sectionUnitaryFrame B σ hσ z.1 z.2⟩ :
          TotalSpace SU2Model (Bundle.Pullback inc B.Fiber))) := by
  exact actualNativeSectionFrame_total_contMDiff B σ hσ (sectionNonzeroOpen B σ hσ)
    (sectionNonzeroOpen_nonzero B σ hσ)

theorem sectionUnitaryFrame_symm_total_contMDiff :
    let U := sectionNonzeroOpen B σ hσ
    let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun z : TotalSpace SU2Model (Bundle.Pullback inc B.Fiber) =>
        (z.proj, (sectionUnitaryFrame B σ hσ z.proj).symm z.snd)) := by
  exact actualNativeSectionCoordinates_total_contMDiff B σ hσ (sectionNonzeroOpen B σ hσ)
    (sectionNonzeroOpen_nonzero B σ hσ)

end NativeSection

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG08Reentry1032 GG08Reentry1040
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The exact ordinary physical point, with the frozen normalization gauge. -/
def ordinaryPoint (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    Model 4 → ASDGeometry.Complement S.completion := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact fun z => ordinary1032Parameter x d n S q v
    ((Geometry.GG02.Reentry983.retained950NativeGauge
      (retained809OrdinaryWeight x d n S q v.val)).symm z)

theorem ordinaryPoint_val (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (ordinaryPoint x d S q v z).val = retained949OrdinaryParameter x d n S q
      ((Geometry.GG02.Reentry983.retained950NativeGauge
        (retained809OrdinaryWeight x d n S q v.val)).symm z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact ordinary1040_parameter_val x d n S q v _ hz.1

/-- Internal witness to be constructed from the original assumptions.  The
nonzero condition is over the entire unchanged ordinary chart. -/
structure OrdinarySectionWitness (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) where
  sectionValue : ∀ a, S.bundle.AmbientFiber a
  smooth : ASDReference.SmoothAmbientSection S.bundle sectionValue
  nonzero :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ z, z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain →
      sectionValue (ordinaryPoint x d S q v z).val ≠ 0

/-- Literal unitary frame in the original rank-two fibre at the unchanged
ordinary physical point. -/
def ordinaryUnitaryFrame (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : Model 4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    SU2Model ≃ₗᵢ[ℂ] S.bundle.Fiber (ordinaryPoint x d S q v z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact sectionUnitaryFrame S.bundle.bundle W.sectionValue W.smooth
    ⟨(ordinaryPoint x d S q v z).val,
      (sectionNonzeroOpen_mem S.bundle.bundle W.sectionValue W.smooth _).2 (W.nonzero z hz)⟩

/-- The induced original skew-traceless fibre, with its original metric. -/
def ordinaryAdjointFrame (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : Model 4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.Fiber S.bundle (ordinaryPoint x d S q v z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact nativeUnitaryAdjointIsometry (ordinaryUnitaryFrame x d S β q v W z hz)

theorem ordinaryAdjointFrame_actual_endomorphism
    (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : Model 4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ (T : AdjointModel) (w : S.bundle.Fiber (ordinaryPoint x d S q v z)),
    AdjointFiber.toEnd _ (ordinaryAdjointFrame x d S β q v W z hz T) w =
      ordinaryUnitaryFrame x d S β q v W z hz
        (AdjointFiber.toEnd SU2Model T ((ordinaryUnitaryFrame x d S β q v W z hz).symm w)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro T w
  rfl

theorem ordinaryAdjointFrame_commutator
    (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : Model 4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ T R : AdjointModel,
    ordinaryAdjointFrame x d S β q v W z hz (actualCommutator SU2Model T R) =
      actualCommutator (S.bundle.Fiber (ordinaryPoint x d S q v z))
        (ordinaryAdjointFrame x d S β q v W z hz T)
        (ordinaryAdjointFrame x d S β q v W z hz R) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro T R
  exact nativeUnitaryAdjointConjugate_commutator _ T R

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
