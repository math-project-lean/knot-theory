import FrameFacts036
import TravelAt036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness NativeFiniteJets

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "PT" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "TF" => P038Geometry.originalTargetFrame x d n S hS hAb pos anchor hn w.Q hR
local notation "Pr" => P038Commutator.originalPrimal x d n S hS hAb pos anchor hn w.Q hR
local notation "Sym" => P038Commutator.originalSymbol x d n S hS hAb pos anchor hn w.Q hR
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native


local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR

private theorem chart_det_cancel (R : Frame4) (h ρ c : ℝ)
    (hsq : h ^ 2 = ρ) (hval : c * volumeFactor R = ρ)
    (hpos : 0 < LinearMap.det R.toLinearEquiv.toLinearMap) :
    h ^ 2 * (planeMatrix R.toContinuousLinearMap).det = c := by
  rw [hsq,frame_det_matrix,←hval]
  unfold volumeFactor
  rw [abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

private theorem chart_pair_inv (R : Frame4) (v u : Plane) (a : ℝ)
    (h : inner ℝ (R.symm (R v)) (R.symm (R u)) = a) : a = inner ℝ v u := by
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

def actual_frames (i : w.Q.D7.native.Chart) :=
  let g₀ : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ := (g).tensor i
  let R : Plane → Frame4 := (RFr) i
  let Γ : TangentConn := (ΓFr) i
  let U : Set Plane := (A).domain i
  let e := (EuclideanSpace.basisFun (Fin (A).dimension) ℝ).toBasis
  let hu : IsOpen U := (A).domain_open i
  let hγ : ContDiffOn ℝ ∞ Γ U := P026LC.nativeLC_smooth (A) (g) i
  let hg : ContDiffOn ℝ ∞ g₀ U := (g).smooth i
  let hF : ContDiffOn ℝ ∞ (frameMap R) U := by
    k036_done P038Geometry.coframeField_inverse_smooth U ((g).tensor i) ((g).symmetric i)
      ((g).positive i) e ((g).smooth i)
  let hI : ContDiffOn ℝ ∞ (frameInv R) U := by
    k036_done P038Geometry.coframeField_smooth U ((g).tensor i) ((g).symmetric i)
      ((g).positive i) e ((g).smooth i)
  let hO : ∀ z ∈ U, ∀ v u, g₀ z (R z v) (R z u) = inner ℝ v u := by
    intro z hz v u
    let hh : inner ℝ ((R z).symm (R z v)) ((R z).symm (R z u)) =
        g₀ z (R z v) (R z u) := by
      k036_done P038Geometry.coframeField_pairing U ((g).tensor i)
        ((g).symmetric i) ((g).positive i) e z hz (R z v) (R z u)
    exact chart_pair_inv (R z) v u _ hh
  let hS : skewOn (frameConn Γ R) U := by
    k036_bind (frameConn_skew g₀ Γ R U) from_slots
      [hu,hg,hγ,hF,hI,native_metric (A) (g) i,hO]
  let ht : symmetricConn Γ U := by k036_done native_torsion (A) (g) i
  let hm : (((A).order i : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast ((A).order_pos i).ne')
  @FrameFacts.mk U R Γ ((HH) i) hu hF hI hγ ht hS
    (P038Geometry.originalHalfDensity_smooth x d n S anchor hn w.Q i)
    (fun y hy => (P038Geometry.originalHalfDensity_pos x d n S anchor hn w.Q i y hy).ne')
    ⟨(↑((A).order i) : ℝ)⁻¹,hm,fun y hy =>
      let hd := P038Geometry.originalHalfDensity_sq x d n S anchor hn w.Q i y hy
      let hj := actual_jacobian x d n S anchor hn w.Q i y hy
      chart_det_cancel (R y) ((HH) i y)
        (Analytic.W04.originalDensity x d n S anchor hn w.Q i y)
        (↑((A).order i) : ℝ)⁻¹ hd hj.2.2.2 hj.1⟩
#print axioms actual_frames
end Knot036.Chart
end
