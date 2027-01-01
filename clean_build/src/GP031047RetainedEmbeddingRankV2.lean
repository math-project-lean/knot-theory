import GP031047ActualOpenRank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "I4" => 𝓘(ℝ,V4)
local notation "I2" => 𝓡 2

theorem originalSurfacePointInX_isEmbedding :
    IsEmbedding (originalSurfacePointInX x d G) := by
  let := G.surfaceCharts; let := G.ambientCharts
  let j := originalSurfacePointInPiece x d G
  let N := capAttachmentOriginalPiece x d G
  have hu : IsEmbedding (Subtype.val : N → Completion.Ambient d.disk) :=
    N.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have hs : IsEmbedding ((Completion.surfaceMap d.disk) ∘ (Subtype.val : originalSurfacePortion x d G → Completion.Surface d.disk)) :=
    G.surfaceEmbedding.isEmbedding.comp
      (originalSurfacePortion x d G).isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have hj : IsEmbedding j := hu.of_comp_iff.mp hs
  exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).isEmbedding.comp hj

theorem originalSurfacePointInX_derivative (P : GP01Data x d G) (p : originalSurfacePortion x d G) :
    let := G.surfaceCharts; let := G.ambientCharts
    let := actualPieceChartedSpace x d G
    mfderiv I2 I4 (originalSurfacePointInX x d G) p =
      (mfderiv I4 I4 (rightInclusion (actualTwoCapOverlap x d G))
        (originalSurfacePointInPiece x d G p)).comp
        (mfderiv I2 I4 (Completion.surfaceMap d.disk) p.val) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.ambientCharts; let := G.ambientManifold
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  let f := originalSurfacePointInPiece x d G
  let g := rightInclusion (actualTwoCapOverlap x d G)
  let a : originalSurfacePortion x d G → Completion.Surface d.disk := Subtype.val
  let b : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk := Subtype.val
  let j := Completion.surfaceMap d.disk
  have hj := G.surfaceEmbedding.contMDiff
  have hf : ContMDiff I2 I4 ∞ f := (ContMDiff.subtypeVal_comp_iff _ _).mp (hj.comp contMDiff_subtype_val)
  have hg : ContMDiff I4 I4 ∞ g := contMDiff_subtype_val.comp (originalPieceDiffeomorph x d G P).contMDiff
  have h₁ : mfderiv I2 I4 (b ∘ f) p = mfderiv I2 I4 f p := by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞) (f p)).mdifferentiableAt (by simp))
      ((hf p).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
    rfl
  have h₂ : mfderiv I2 I4 (j ∘ a) p = mfderiv I2 I4 j p.val := by
    rw [mfderiv_comp p ((hj _).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
    rfl
  have hEq : mfderiv I2 I4 f p = mfderiv I2 I4 j p.val := h₁.symm.trans h₂
  change mfderiv I2 I4 (g ∘ f) p = _
  rw [mfderiv_comp p ((hg _).mdifferentiableAt (by simp)) ((hf p).mdifferentiableAt (by simp)),hEq]

theorem originalSurfacePointInX_tangent_injective (P : GP01Data x d G) (p : originalSurfacePortion x d G) :
    let := G.surfaceCharts
    let := actualPieceChartedSpace x d G
    Injective (mfderiv I2 I4 (originalSurfacePointInX x d G) p) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.ambientCharts; let := G.ambientManifold
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  change Injective (mfderiv I2 I4 (originalSurfacePointInX x d G) p)
  rw [originalSurfacePointInX_derivative x d G P p]
  exact (openPiece_mfderiv_bijective (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G))
    (originalPieceDiffeomorph x d G P) (fun _ => rfl) (originalSurfacePointInPiece x d G p)).1.comp
    (G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p.val)

#print axioms originalSurfacePointInX_isEmbedding
#print axioms originalSurfacePointInX_tangent_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
