import FourierForm036
import NativeIterate036
import MP05985OrderedThresholdHomotopy
import MP05986ActualNumberedClockV3
import SC36SourceInertia
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC28
import P040MP07SignedPairing
import NativeHeights036
import StarSlots036
import RetainedLift
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import MinusSwitch036
import PlusSwitch036
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import EndSpecial036
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option debug.skipKernelTC false
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000
namespace Knot036.Tail
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG26CanonicalFibre Geometry.GG16 Geometry.GG17 Geometry.GG26
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P037OriginalFlat P037SameWitness SC36P035
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
open Knot036.Neck
def sumColour : (ℝ × ℂ) →ₗ[ℝ] AdjointModel where
  toFun a := a.1 • originalNativeH + originalNativeLowerRootIsometry a.2
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
    abel
  map_smul' r a := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,smul_assoc,RingHom.id_apply]

theorem unit_diag : inner ℝ originalNativeH originalNativeH = 1 := by
  rw [← nativeHilbertEquiv_inner,originalNativeH,LinearEquiv.apply_symm_apply,
    originalHilbert_inner_coordinates]
  change (1:ℝ)*1 + (0:ℂ).re*(0:ℂ).re + (0:ℂ).im*(0:ℂ).im = 1
  norm_num

theorem sum_inner (a b : ℝ × ℂ) :
    inner ℝ (sumColour a) (sumColour b) = a.1*b.1 + inner ℝ a.2 b.2 := by
  have hx (v : ℂ) : inner ℝ originalNativeH (originalNativeLowerRootIsometry v) = 0 := by
    rw [originalNativeLowerRootIsometry_apply, originalNativeLowerRoot_orthogonal]
  have hy (v : ℂ) : inner ℝ (originalNativeLowerRootIsometry v) originalNativeH = 0 :=
    (real_inner_comm _ _).trans (hx _)
  change inner ℝ (a.1 • originalNativeH + originalNativeLowerRootIsometry a.2)
    (b.1 • originalNativeH + originalNativeLowerRootIsometry b.2) = _
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,hx,hy,unit_diag,LinearIsometry.inner_map_map]
  ring

theorem sum_bijective : Function.Bijective sumColour := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    have h := sum_inner a a
    rw [ha,inner_zero_left,real_inner_self_eq_norm_sq] at h
    have h₁ : a.1 = 0 := by nlinarith [sq_nonneg ‖a.2‖]
    have h₂ : ‖a.2‖ = 0 := by nlinarith [sq_nonneg a.1]
    exact Prod.ext h₁ (norm_eq_zero.mp h₂)
  intro a
  refine ⟨((nativeHilbertEquiv a).fst,Geometry.GG13Physical.rootFlip (nativeHilbertEquiv a).snd),?_⟩
  exact (originalNative_Cartan_root_decomposition a).symm

def assembleColour := (LinearEquiv.ofBijective sumColour sum_bijective).toContinuousLinearEquiv

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle)
local notation "V₁" => InitialFibre x d S hS hAb anchor
local notation "e₁" => initialFrame S hS hAb anchor
local notation "G₁" => deck x d n S hS hAb pos anchor
local notation "R₁" => signedTransport x d S hS hAb anchor G₁

def assembleCap : (ℝ × ℂ) ≃L[ℝ] V₁ := assembleColour.trans (e₁).toContinuousLinearEquiv

local notation "J" => assembleCap x d n S hS hAb anchor
theorem assemble_inner (a b : ℝ × ℂ) :
    inner ℝ (J a) (J b) = a.1 * b.1 + inner ℝ a.2 b.2 := by
  change inner ℝ (e₁ (sumColour a)) (e₁ (sumColour b)) = _
  rw [LinearIsometryEquiv.inner_map_map,sum_inner]

theorem assemble_action (k : ZMod n) (a : ℝ × ℂ) :
    R₁ k (J a) = J (a.1,zeta x ^ k.val * a.2) := by
  let C := S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface anchor)
  change e₁ (originalFiniteIsometry S.bundle C k ((e₁).symm (e₁ (sumColour a)))) =
    e₁ (sumColour (a.1,zeta x ^ k.val * a.2))
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply congrArg (e₁)
  change originalFiniteIsometry S.bundle C k (a.1 • originalNativeH +
    originalNativeLowerRoot a.2) = a.1 • originalNativeH +
      originalNativeLowerRoot (zeta x ^ k.val * a.2)
  rw [map_add,map_smul,originalFiniteIsometry_lower,originalFiniteIsometry_Cartan]
  rfl

theorem split_action (k : ZMod n) (v : V₁) :
    (J).symm (R₁ k v) = (((J).symm v).1, zeta x ^ k.val * ((J).symm v).2) := by
  apply (J).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← assemble_action x d n S hS hAb pos anchor,
    ContinuousLinearEquiv.apply_symm_apply]

#print axioms sumColour
#print axioms unit_diag
#print axioms sum_inner
#print axioms sum_bijective
#print axioms assembleColour
#print axioms assembleCap
#print axioms assemble_inner
#print axioms assemble_action
#print axioms split_action
end Knot036.Tail
end
