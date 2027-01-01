import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S
local notation "uu" => surfaceRepresentative x d n S
local notation "om" => surfaceOmega x d n S
local notation "one₀" => cup_one (Σ₀)
local notation "N₁" => actualSurfaceBetti1 x d n S
local notation "pair₁" => fun (a b : RF (Σ₀) 1) => originalRawCupFunctional (Σ₀) 1 1 a b (uu)

local notation "T₄" => square_value x d n S
local notation "cr" => originalRawCrossFunctional (Σ₀) (Σ₀)

local notation "X₂" => (cr) 2 0 (om) (one₀)
local notation "X₀" => (cr) 0 2 (one₀) (om)
local notation "X₁" => (cr) 1 1
local notation "J" => Fin (N₁)
local notation "U₁" => (J) → RF (Σ₀) 1

def test_sum (E D : U₁) (F : RF (P₀) 2) : ℚ :=
  (T₄) F (X₂) + (T₄) F (X₀) + ∑ i : J, (T₄) F ((X₁) (E i) (D i))

local notation "test" => test_sum x d n S

theorem test_plus (E D : U₁) (F G : RF (P₀) 2) :
    (test) E D (F + G) = (test) E D F + (test) E D G := by
  unfold test_sum
  simp only [square_plus,Finset.sum_add_distrib]
  ring

theorem test_same (E D : U₁) (hE : ∀ i, OriginalRationalCocycle (Σ₀) 1 (E i))
    (hD : ∀ i, OriginalRationalCocycle (Σ₀) 1 (D i)) (F G : RF (P₀) 2)
    (h : OriginalCohomologous (P₀) 2 F G) : (test) E D F = (test) E D G := by
  have he := square_same x d n S F G (X₂) h (originalRawCross_is_cocycle _ _ _ _
    _ _ (omega_cycle x d n S) (cup_one_closed (Σ₀)))
  have hf := square_same x d n S F G (X₀) h (originalRawCross_is_cocycle _ _ _ _
    _ _ (cup_one_closed (Σ₀)) (omega_cycle x d n S))
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) he hf) (Finset.sum_congr rfl ?_)
  intro i _
  exact square_same x d n S F G _ h
    (originalRawCross_is_cocycle _ _ _ _ _ _ (hE i) (hD i))

theorem trace_on_delta (E D : U₁) (hE : ∀ i, OriginalRationalCocycle (Σ₀) 1 (E i))
    (hD : ∀ i, OriginalRationalCocycle (Σ₀) 1 (D i))
    (ht : (∑ i, (pair₁) (E i) (D i)) = -2)
    (F : RF (P₀) 2)
    (hf₂ : (T₄) F (X₂) = originalRawCupFunctional (Σ₀) 2 0 (om) (one₀) (uu))
    (hf₀ : (T₄) F (X₀) = originalRawCupFunctional (Σ₀) 0 2 (one₀) (om) (uu))
    (hf₁ : ∀ i, (T₄) F ((X₁) (E i) (D i)) = (pair₁) (E i) (D i)) :
    (test) E D F = 0 := by
  have hs : (∑ i, (T₄) F ((X₁) (E i) (D i))) = -2 :=
    (Finset.sum_congr rfl (fun i _ => hf₁ i)).trans ht
  unfold test_sum
  rw [hf₂,hf₀,hs,cup_one_right,cup_one_left,omega_read]
  norm_num
#print axioms test_sum
#print axioms test_plus
#print axioms test_same
#print axioms trace_on_delta
end Knot036.Two
end
