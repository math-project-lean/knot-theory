import GP031049OpenDivisor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)
def outgoingParameterToCap (p : outgoingParameterOpen x d) : capAttachmentBall x d := (pushedOutgoing x d p).val
theorem outgoingParameterToCap_smooth : ContMDiff boundaryModel I4 ∞ (outgoingParameterToCap x d) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp ((sourceCap x d).map.contMDiff.comp contMDiff_subtype_val)
theorem outgoingFull_ambient_smooth (P : GP01Data x d G) :
    letI := actualPieceChartedSpace x d G
    ContMDiff boundaryModel I4 ∞ (fun p : outgoingParameterOpen x d => (pushedOutgoingToFull x d G p).val) := by
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  have hg : ContMDiff I4 I4 ∞ (outgoingInclusion x d G) := contMDiff_subtype_val.comp (outgoingPieceDiffeomorph x d G P).contMDiff
  exact hg.comp (outgoingParameterToCap_smooth x d)
theorem outgoingFull_ambient_injective_derivative (P : GP01Data x d G) (p : outgoingParameterOpen x d) :
    letI := actualPieceChartedSpace x d G
    Function.Injective (mfderiv boundaryModel I4 (fun q : outgoingParameterOpen x d => (pushedOutgoingToFull x d G q).val) p) := by
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  let f := outgoingParameterToCap x d
  let g := outgoingInclusion x d G
  let a : outgoingParameterOpen x d → (sourceCapSurface x).core.carrier := Subtype.val
  let b : capAttachmentBall x d → V4 := Subtype.val
  let j := (sourceCap x d).map
  have hj := j.contMDiff
  have hf := outgoingParameterToCap_smooth x d
  have hg : ContMDiff I4 I4 ∞ g := contMDiff_subtype_val.comp (outgoingPieceDiffeomorph x d G P).contMDiff
  have h₁ : mfderiv boundaryModel I4 (b ∘ f) p = mfderiv boundaryModel I4 f p := by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞) (f p)).mdifferentiableAt (by simp))
      ((hf p).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
    rfl
  have h₂ : mfderiv boundaryModel I4 (b ∘ f) p =
      (mfderiv boundaryModel I4 j p.val).comp (mfderiv boundaryModel boundaryModel a p) := by
    change mfderiv boundaryModel I4 (j ∘ a) p = _
    rw [mfderiv_comp p ((hj _).mdifferentiableAt (by simp)) ((contMDiff_subtype_val (n:=∞) p).mdifferentiableAt (by simp))]
  change Function.Injective (mfderiv boundaryModel I4 (g ∘ f) p)
  rw [mfderiv_comp p ((hg _).mdifferentiableAt (by simp)) ((hf p).mdifferentiableAt (by simp)),h₁.symm.trans h₂]
  exact (openPiece_mfderiv_bijective (outgoingInclusion_open x d G) (outgoingPieceDiffeomorph x d G P)
    (fun _ => rfl) (f p)).1.comp ((j.isImmersion.mfderiv_injective (by simp) _).comp
    ((Manifold.IsSmoothEmbedding.of_opens (I:=boundaryModel) (n:=∞) (outgoingParameterOpen x d)).isImmersion.mfderiv_injective (by simp) p))
#print axioms outgoingFull_ambient_smooth
#print axioms outgoingFull_ambient_injective_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
