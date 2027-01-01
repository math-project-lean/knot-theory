import P026TruthAuditOriginalFrameRegularity

/-! Exact original ordinary-chart coefficient binding, using its unchanged
domain and the derivative of its literal physical point map. -/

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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open GG08Reentry1032 GG08Reentry1040
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def ordinarySource (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) : TopologicalSpace.Opens (Model 4) :=
  ⟨(retained809OrdinaryNormalizedChart x d n S β q v).domain,
    (retained809OrdinaryNormalizedChart x d n S β q v).domain_open⟩

theorem ordinaryPoint_contMDiffAt (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain) (z : Model 4)
    (hz : z ∈ ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ordinaryPoint x d S q v) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let P := ordinary1032Parameter x d n S q v
  let Q := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
  have hsource : Q z ∈ P.source := ordinary1032_source x d n S q v _ hz.1
  have hp := (P.contMDiffOn_toFun (Q z) hsource).contMDiffAt (P.open_source.mem_nhds hsource)
  exact hp.comp z Q.contDiff.contMDiff.contMDiffAt

def ordinaryNonzeroPoint (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : ordinarySource x d S β q v) :
    originalSectionOpen S.bundle W.sectionValue W.smooth := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact ⟨ordinaryPoint x d S q v z.val,
    (sectionNonzeroOpen_mem S.bundle.bundle W.sectionValue W.smooth _).2
      (W.nonzero z.val z.property)⟩

theorem ordinaryNonzeroPoint_smooth (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ContMDiff (𝓡 4) (𝓡 4) ∞ (ordinaryNonzeroPoint x d S β q v W) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  apply (ContMDiff.subtypeVal_comp_iff (originalSectionOpen S.bundle W.sectionValue W.smooth)
    (ordinaryNonzeroPoint x d S β q v W)).1
  intro z
  exact (ordinaryPoint_contMDiffAt x d S β q v z.val z.property).comp z
    contMDiff_subtype_val.contMDiffAt

def ordinaryCoefficients (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : ordinarySource x d S β q v) :
    Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let dp : Model 4 →L[ℝ] TangentSpace (𝓡 4) (ordinaryPoint x d S q v z.val) :=
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z.val
  exact (originalFrameConnection S.bundle W.sectionValue W.smooth S.adjoint S.reference S.nativeAdjoint
    (ordinaryNonzeroPoint x d S β q v W z)).comp dp

theorem ordinaryFrameSection_read (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : ordinarySource x d S β q v) (T : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    originalFrameSection S.bundle W.sectionValue W.smooth T (ordinaryPoint x d S q v z.val) =
      ordinaryAdjointFrame x d S β q v W z.val z.property T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact originalFrameSection_on S.bundle W.sectionValue W.smooth T
    (ordinaryNonzeroPoint x d S β q v W z)

theorem ordinaryCoefficients_actual_read (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ (w : Model 4) (T : AdjointModel),
    ordinaryCoefficients x d S β q v W z w T =
      (ordinaryAdjointFrame x d S β q v W z.val z.property).symm
        (S.nativeAdjoint.val (originalFrameSection S.bundle W.sectionValue W.smooth T)
          (ordinaryPoint x d S q v z.val)
          (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z.val w)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro w T
  rfl

theorem ordinaryCoefficients_derivation (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : ordinarySource x d S β q v)
    (w : Model 4) (T R : AdjointModel) :
    ordinaryCoefficients x d S β q v W z w (actualCommutator SU2Model T R) =
      actualCommutator SU2Model (ordinaryCoefficients x d S β q v W z w T) R +
        actualCommutator SU2Model T (ordinaryCoefficients x d S β q v W z w R) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact originalFrameConnection_derivation S.bundle W.sectionValue W.smooth S.adjoint S.reference
    S.nativeAdjoint (ordinaryNonzeroPoint x d S β q v W z) _ T R

theorem ordinaryCoefficients_skew (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (v : (retained949RegularChart x d n S q).domain)
    (W : OrdinarySectionWitness x d S β q v) (z : ordinarySource x d S β q v)
    (w : Model 4) (T R : AdjointModel) :
    inner ℝ (ordinaryCoefficients x d S β q v W z w T) R +
      inner ℝ T (ordinaryCoefficients x d S β q v W z w R) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact originalFrameConnection_skew S.bundle W.sectionValue W.smooth S.adjoint S.reference
    S.nativeAdjoint (ordinaryNonzeroPoint x d S β q v W z) _ T R

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
