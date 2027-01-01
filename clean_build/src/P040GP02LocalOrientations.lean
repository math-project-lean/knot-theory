import P040GP02InverseRay
import P040GP02OrientationNonzero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02WeightedSmoothOrientation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
open Geometry.GP02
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
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open _root_.Topology Metric
attribute [local instance] quotientTopology
local notation "I4" => 𝓘(ℝ,V4)
local notation "TopForm" => V4 [⋀^Fin 4]→L[ℝ] ℝ

def capPhysicalOrientation (s : Bool) : SmoothOrientation (n := 4) V4 where
  topForm := fun _ => physicalCalibratedVolume s
  nonvanishing := fun _ => physicalCalibratedVolume_ne_zero s
  coefficients_smooth a := by
    have hs : (⇑(extChartAt I4 a).symm : V4 → V4) = id := rfl
    have hmf (z : V4) : (mfderiv I4 I4 (⇑(extChartAt I4 a).symm) z : V4 →L[ℝ] V4) =
        ContinuousLinearMap.id ℝ V4 := by
      rw [hs]
      exact mfderiv_id
    have hf (z : V4) : (chartFrame a z : Fin 4 → V4) = (fun i => EuclideanSpace.basisFun (Fin 4) ℝ i) := by
      funext i
      change (mfderiv I4 I4 (⇑(extChartAt I4 a).symm) z : V4 →L[ℝ] V4)
        (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
      rw [hmf]
      rfl
    let C : ℝ := physicalCalibratedVolume s (fun i => EuclideanSpace.basisFun (Fin 4) ℝ i)
    refine (contDiffOn_const (c := C)).congr ?_
    intro z hz
    exact congrArg (fun w : Fin 4 → V4 => physicalCalibratedVolume s w) (hf z)

structure ActualOrientedPatch (X : Type*) [TopologicalSpace X] [ChartedSpace V4 X]
    (R : X → (Fin 4 → V4) → Prop) where
  domain : TopologicalSpace.Opens X
  form : X → TopForm
  agrees (p : X) (hp : p ∈ domain) (w : Fin 4 → V4) : 0 < form p w ↔ R p w
  weightedSmooth (ψ : X → ℝ) (hψ : ContMDiff I4 𝓘(ℝ,ℝ) ∞ ψ)
    (hs : tsupport ψ ⊆ domain) (a : X) :
    let e := extChartAt I4 a
    ContDiffOn ℝ ∞ (fun z => ψ (e.symm z) * form (e.symm z) (chartFrame a z)) e.target

def makeActualOrientedPatch {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace V4 X] [ChartedSpace V4 M] [IsManifold I4 ∞ X] [IsManifold I4 ∞ M] [T2Space M]
    (R : X → (Fin 4 → V4) → Prop) (U : TopologicalSpace.Opens X)
    (O : SmoothOrientation (n := 4) M) (f : X → M) (hf : ContMDiffOn I4 I4 ∞ f U)
    (hA : ∀ p ∈ U, ∀ w, 0 < localOrientationForm O f p w ↔ R p w) : ActualOrientedPatch X R where
  domain := U
  form := localOrientationForm O f
  agrees := hA
  weightedSmooth := weightedLocalOrientation_chartSmooth O f U U.isOpen hf

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (P : GP01Data x d G)
local notation "X" => ActualTwoCapAttachment x d G
local notation "R" => positiveQuotientFrame x d G

include P in
def outgoingOrientationPatch :
    letI := actualPieceChartedSpace x d G
    ActualOrientedPatch X R := by
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  let h := outgoingInclusion_open x d G
  let D := outgoingPieceDiffeomorph x d G P
  let a₀ : capAttachmentBall x d := ⟨0,by change (0 : V4) ∈ ball 0 1; simp⟩
  let j : capAttachmentBall x d → V4 := Subtype.val
  let f := inverseExtended h D a₀ j
  have hj : ContMDiff I4 I4 ∞ j := contMDiff_subtype_val
  refine makeActualOrientedPatch R (pieceImage h) (capPhysicalOrientation true) f
    (inverseExtended_smooth h D a₀ j hj) ?_
  rintro p ⟨q,rfl⟩ w
  have he := positiveQuotientFrame_piece x d G P (Sum.inl (Sum.inl q)) w
  exact (inverseExtended_positive_iff h D a₀ j (fun _ => rfl) hj
    (openInclusion_mfderiv_eq_id _) (capPhysicalOrientation true) q w).trans he.symm

include P in
def incomingOrientationPatch :
    letI := actualPieceChartedSpace x d G
    ActualOrientedPatch X R := by
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  let h := incomingInclusion_open x d G
  let D := incomingPieceDiffeomorph x d G P
  let a₀ : incomingCapBall := ⟨0,by change (0 : V4) ∈ ball 0 1; simp⟩
  let j : incomingCapBall → V4 := Subtype.val
  let f := inverseExtended h D a₀ j
  have hj : ContMDiff I4 I4 ∞ j := contMDiff_subtype_val
  refine makeActualOrientedPatch R (pieceImage h) (capPhysicalOrientation false) f
    (inverseExtended_smooth h D a₀ j hj) ?_
  rintro p ⟨q,rfl⟩ w
  have he := positiveQuotientFrame_piece x d G P (Sum.inl (Sum.inr q)) w
  exact (inverseExtended_positive_iff h D a₀ j (fun _ => rfl) hj
    (openInclusion_mfderiv_eq_id _) (capPhysicalOrientation false) q w).trans he.symm

include P in
def originalOrientationPatch :
    letI := actualPieceChartedSpace x d G
    ActualOrientedPatch X R := by
  letI := actualPieceChartedSpace x d G
  letI := actualOrdinaryIsManifold x d G P
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  let h := rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)
  let D := originalPieceDiffeomorph x d G P
  let a₀ : capAttachmentOriginalPiece x d G :=
    capAttachmentOriginalPoint x d G (capAttachmentAnchor x d)
  let j : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk := Subtype.val
  let f := inverseExtended h D a₀ j
  have hj : ContMDiff I4 I4 ∞ j := contMDiff_subtype_val
  refine makeActualOrientedPatch R (pieceImage h) G.ambientOrientation f
    (inverseExtended_smooth h D a₀ j hj) ?_
  rintro p ⟨q,rfl⟩ w
  have he := positiveQuotientFrame_piece x d G P (Sum.inr q) w
  exact (inverseExtended_positive_iff h D a₀ j (fun _ => rfl) hj
    (openInclusion_mfderiv_eq_id _) G.ambientOrientation q w).trans he.symm

#print axioms outgoingOrientationPatch
#print axioms incomingOrientationPatch
#print axioms originalOrientationPatch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
