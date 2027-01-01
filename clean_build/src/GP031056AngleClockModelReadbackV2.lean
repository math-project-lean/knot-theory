import GP031056IncomingRetainedTangentOrientationV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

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
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)
def pairClock (z : ℝ × capAttachmentTimeOpen x d) : ℝ × ℝ := (z.1,z.2.val)
theorem pairClock_model (p : ℝ × capAttachmentTimeOpen x d) :
    ContMDiff J RP ∞ (pairClock x d) ∧ ∀ v : ℝ×ℝ, mfderiv J RP (pairClock x d) p v = v := by
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  let R := ContinuousLinearMap.inr ℝ ℝ ℝ
  let a : ℝ × capAttachmentTimeOpen x d → ℝ := Prod.fst
  let b : ℝ × capAttachmentTimeOpen x d → ℝ := fun z => z.2.val
  have ha : ContMDiff J 𝓘(ℝ,ℝ) ∞ a := contMDiff_fst
  have hb : ContMDiff J 𝓘(ℝ,ℝ) ∞ b := contMDiff_subtype_val.comp contMDiff_snd
  have hL : ContMDiff J RP ∞ (L ∘ a) := L.contMDiff.comp ha
  have hR : ContMDiff J RP ∞ (R ∘ b) := R.contMDiff.comp hb
  have e : pairClock x d = (L ∘ a)+(R ∘ b) := by funext z; ext <;> simp [pairClock,L,R,a,b]
  rw [e]
  refine ⟨hL.add hR,?_⟩
  intro v
  have ea : mfderiv J 𝓘(ℝ,ℝ) a p v = v.1 := by
    dsimp only [SurfaceAngleTimeModel]
    rw [show a = Prod.fst from rfl,mfderiv_fst]; rfl
  have eb : mfderiv J 𝓘(ℝ,ℝ) b p v = v.2 := by
    change mfderiv J 𝓘(ℝ,ℝ) ((Subtype.val : capAttachmentTimeOpen x d → ℝ) ∘ Prod.snd) p v = _
    dsimp only [SurfaceAngleTimeModel]
    rw [mfderiv_comp p ((contMDiff_subtype_val (n:=∞) p.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd,
      mfderiv_snd]
    exact actualOpenTime_mfderiv_val _ _ _
  rw [mfderiv_add ((hL p).mdifferentiableAt (by simp)) ((hR p).mdifferentiableAt (by simp)),
    mfderiv_comp p ((L.contMDiff (n:=∞) _).mdifferentiableAt (by simp)) ((ha p).mdifferentiableAt (by simp)),
    mfderiv_comp p ((R.contMDiff (n:=∞) _).mdifferentiableAt (by simp)) ((hb p).mdifferentiableAt (by simp))]
  have l : mfderiv 𝓘(ℝ,ℝ) RP L (a p) = L := (show mfderiv 𝓘(ℝ,ℝ) RP L (a p) = fderiv ℝ L (a p) from mfderiv_eq_fderiv).trans L.fderiv
  have r : mfderiv 𝓘(ℝ,ℝ) RP R (b p) = R := (show mfderiv 𝓘(ℝ,ℝ) RP R (b p) = fderiv ℝ R (b p) from mfderiv_eq_fderiv).trans R.fderiv
  rw [l,r]
  change L (mfderiv J 𝓘(ℝ,ℝ) a p v) + R (mfderiv J 𝓘(ℝ,ℝ) b p v) = _
  rw [ea,eb]
  ext <;> simp [L,R]
#print axioms pairClock_model
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
