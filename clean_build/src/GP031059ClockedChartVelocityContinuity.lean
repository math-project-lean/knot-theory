import GP031059TruePositiveSeifertTransition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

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


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open Filter Topology
open scoped Topology
def clockBack (t : capAttachmentTimeOpen x d) (q : ℝ×ℝ) : ℝ × capAttachmentTimeOpen x d :=
by
  classical
  exact (q.1,if h : q.2 ∈ capAttachmentTimeOpen x d then ⟨q.2,h⟩ else t)
theorem clockBack_clock (t : capAttachmentTimeOpen x d) (p : ℝ × capAttachmentTimeOpen x d) :
    clockBack x d t (pairClock x d p) = p := by
  rcases p with ⟨a,b⟩; simp [clockBack,pairClock,b.property]
theorem clockBack_smoothAt (t : capAttachmentTimeOpen x d) (q : ℝ×ℝ) (hq : q.2 ∈ capAttachmentTimeOpen x d) :
    ContMDiffAt RP J ∞ (clockBack x d t) q := by
  let h : ℝ×ℝ → capAttachmentTimeOpen x d := fun w => (clockBack x d t w).2
  have hs : ContMDiffAt RP 𝓘(ℝ,ℝ) ∞ h q := by
    apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
    apply ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff (n:=∞) q).congr_of_eventuallyEq
    filter_upwards [((capAttachmentTimeOpen x d).isOpen.preimage continuous_snd).mem_nhds hq] with w hw
    change w.2 ∈ capAttachmentTimeOpen x d at hw
    simp [h,clockBack,hw]
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff (n:=∞) q).prodMk hs
theorem clockedVelocity_continuousAt (F : ℝ × capAttachmentTimeOpen x d → V2)
    (p : ℝ × capAttachmentTimeOpen x d) (v : ℝ×ℝ) (h : ContMDiffAt J I2 ∞ F p) :
    ContinuousAt (fun q => mfderiv J I2 F q v) p := by
  let B := clockBack x d p.2
  let A := F ∘ B
  let C := pairClock x d
  have hb : ContMDiffAt RP J ∞ B (C p) := clockBack_smoothAt x d p.2 _ p.2.property
  have hp : B (C p) = p := clockBack_clock x d p.2 p
  have ha : ContDiffAt ℝ ∞ A (C p) := contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt J I2 ∞ F (B (C p)) by rwa [hp]).comp _ hb)
  have hc : ContMDiff J RP ∞ C := (pairClock_model x d p).1
  have fe : F = A ∘ C := funext (fun q => congrArg F (clockBack_clock x d p.2 q).symm)
  have hh : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ A (C q) :=
    hc.continuous.continuousAt.eventually ((ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp) |>.mono (fun _ hz => hz.differentiableAt (by simp)))
  have he : (fun q => mfderiv J I2 F q v) =ᶠ[𝓝 p] (fun q => fderiv ℝ A (C q) v) := by
    filter_upwards [hh] with q hq
    rw [fe,mfderiv_comp q (mdifferentiableAt_iff_differentiableAt.mpr hq) ((hc q).mdifferentiableAt (by simp))]
    change mfderiv RP I2 A (C q) (mfderiv J RP C q v) = _
    rw [(pairClock_model x d q).2 v]
    exact congrArg (fun L : (ℝ×ℝ) →L[ℝ] V2 => L v) (show mfderiv RP I2 A (C q) = fderiv ℝ A (C q) from mfderiv_eq_fderiv)
  have hr : ContinuousAt (fun q => fderiv ℝ A (C q) v) p :=
    ((ha.fderiv_right (m:=0) (by simp)).continuousAt.comp hc.continuous.continuousAt).clm_apply continuousAt_const
  exact hr.congr_of_eventuallyEq he
#print axioms clockedVelocity_continuousAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
