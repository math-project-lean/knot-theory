import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import OrdinarySlots
import SlidePoint036
import TwoOrientation036
import AbsolutePair036
import TwoLinear036
import SectionPath036
import ClassEquivalence036
import PointSplit036
import SurfaceRep036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import UnitCup036
import BallAngles036
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040Sigma P040SigmaCup
open scoped TensorProduct
universe u
attribute [local implicit_reducible] OriginalRationalCocycle SigmaTop SurfaceProduct
local instance (X : TopCat.{0}) (r : ℕ) :
    CoeFun (RationalFunctional X r) (fun _ => (chainComplexQ X).X r → ℚ) :=
  ⟨fun a => (fun f : (chainComplexQ X).X r →ₗ[ℚ] ℚ => ⇑f) a⟩
local instance (D : SSet.{0}) (r : ℕ) : Zero (SC20Actual.Cochain D r) :=
  ⟨(0 : (D.chainComplex SC20Actual.rationalCoeff).X r ⟶ ModuleCat.of ℚ ℂ)⟩



open TE02


theorem odd_swap (X : TopCat.{0}) (a b : RF X 1) (ha : OriginalRationalCocycle X 1 a)
    (hb : OriginalRationalCocycle X 1 b) (z : (chainComplexQ X).X 2)
    (hz : (chainComplexQ X).d 2 1 z = 0) :
    originalRawCupFunctional X 1 1 b a z = -originalRawCupFunctional X 1 1 a b z := by
  let L : RF X 2 := originalRawCupFunctional X 1 1 a b
  have h : OriginalCohomologous X 2 (originalRawCupFunctional X 1 1 b a)
      (((-1:ℤ)^(1*1:ℕ)) • L) := by
    k036_done originalRawCupAt_cohomologous_reversal X 2 ⟨(1,1),rfl⟩ a b ha hb
  have e := cohomologous_eval_on_closed X 1 (originalRawCupFunctional X 1 1 b a)
    (((-1:ℤ)^(1*1:ℕ)) • L) h z hz
  norm_num [LinearMap.neg_apply] at e
  exact e

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "cc" => actualSurfaceDualCycle x d n S

local notation "H₁" => (actualOrdinaryCohomology (Σ₀) 1 : Type)
local notation "B₁" => actualSurfaceCupPairing x d n S

def middle_form : (H₁) →ₗ[ℚ] (H₁) →ₗ[ℚ] ℚ := by k036_done (B₁)
theorem mid_value (a b : RF (Σ₀) 1) (ha : OriginalRationalCocycle (Σ₀) 1 a)
    (hb : OriginalRationalCocycle (Σ₀) 1 b) :
    middle_form x d n S (ordinaryClassOfRationalCocycle (Σ₀) 1 a ha)
      (ordinaryClassOfRationalCocycle (Σ₀) 1 b hb) =
        originalRawCupFunctional (Σ₀) 1 1 a b (uu) := by
  let g := ordinaryRationalCocycleCycle (Σ₀) 1 a ha
  let j := ordinaryRationalCocycleCycle (Σ₀) 1 b hb
  have h : middle_form x d n S (ordinaryClassOfRationalCocycle (Σ₀) 1 a ha)
      (ordinaryClassOfRationalCocycle (Σ₀) 1 b hb) =
        originalRawCupFunctional (Σ₀) 1 1 (ordinaryCocycleFunctional (Σ₀) 1 g)
          (ordinaryCocycleFunctional (Σ₀) 1 j) (uu) := by
    k036_done actualSurfaceCupPairing_rawCup_on_representatives x d n S (by k036_done g) (by k036_done j) (by k036_done (cc).cycle) (by k036_done (cc).class_eq)
  exact h.trans (congrArg₂ (fun s t : RationalFunctional (Σ₀) 1 =>
    originalRawCupFunctional (Σ₀) 1 1 s t (uu))
      (ordinaryRationalCocycleCycle_functional (Σ₀) 1 a ha)
      (ordinaryRationalCocycleCycle_functional (Σ₀) 1 b hb))
#print axioms odd_swap
#print axioms middle_form
#print axioms mid_value
end Knot036.Two
end
