import JetLinear
import ReindexJet
import AffineTwist
import SpinDerivative
import TwistedMatrix
import SpinAlgebra
import WindowShell

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


def oneField (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (k : Fin 4) (x : Plane) : FlatOp :=
  B x * a k x + A k x * b x + ∑ j, A j x * fderiv ℝ (a k) x (unit j)

def zeroField (A : FirstMatrix) (B b : ZeroMatrix) (x : Plane) : FlatOp :=
  B x * b x + ∑ j, A j x * fderiv ℝ b x (unit j)

def extra (A : FirstMatrix) (c : Colours) : ZeroMatrix :=
  fun z => ∑ j, A j z * spread (c j z)

def blockJet (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix) :
    Jet Row :=
  smoothJet (fun i l j k x => sqTwo A a (pack i) (pack l) j k (rectPlane x))
    (fun i l k x => sqOne A B a b (pack i) (pack l) k (rectPlane x))
    (fun i l x => sqZero A B b (pack i) (pack l) (rectPlane x))

def withColour (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) : Jet Row :=
  blockJet A (coupled A B c) a (coupled a b c)

theorem blockJet_affine (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (R : Plane → Frame4) (y : Plane) :
    (affineJet A B a b R y).rename pack =
      blockJet (changeA A (R y) y) (changeB B (R y) y)
        (changeA a (R y) y) (changeB b (R y) y) := rfl

theorem coupled_eq (A : FirstMatrix) (B : ZeroMatrix) (c : Colours) (x : Plane) :
    coupled A B c x = B x + extra A c x := rfl

theorem oneField_entry (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (k : Fin 4) (x : Plane) (i l : Row) :
    sqOne A B a b (pack i) (pack l) k x = fibreMatrix (oneField A B a b k x) i l := by
  unfold oneField fibreMatrix sqOne
  simp only [Matrix.of_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sum_apply]

theorem zeroField_entry (A : FirstMatrix) (B b : ZeroMatrix) (x : Plane) (i l : Row) :
    sqZero A B b (pack i) (pack l) x = fibreMatrix (zeroField A B b x) i l := by
  unfold zeroField fibreMatrix sqZero
  simp only [Matrix.of_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sum_apply]

theorem second_same (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) (r : ℕ) :
    (withColour A B a b c).second r = (blockJet A B a b).second r := rfl

def regularSpin (A : FirstMatrix) (B : ZeroMatrix) (W : Set Plane) : Prop :=
  (∀ j, ContDiffOn ℝ ∞ (A j) W) ∧ ContDiffOn ℝ ∞ B W ∧
  (∀ j z, z ∈ W → IsSpin (A j z)) ∧ (∀ z, z ∈ W → IsSpin (B z))

def atSymbol (A : FirstMatrix) (P : Fin 4 → Spin) : Prop :=
  ∀ k, fibreMatrix (A k 0) = P k ⊗ₖ (1 : Hue)

def atCurvature (c : Colours) (F : Fin 6 → Hue) : Prop :=
  (∀ k, c k 0 = 0) ∧ (∀ j k, colourMatrix (fderiv ℝ (c k) 0 (unit j)) =
    (1 / 2 : ℝ) • (Matrix.of (skewSix F j k) : Hue))

def symbolProduct (P Q : Fin 4 → Spin) : Prop :=
  ∀ i j, P i * Q j + P j * Q i = if i = j then -((2 : ℕ) • (1 : Spin)) else 0
#print axioms oneField
#print axioms zeroField
#print axioms extra
#print axioms blockJet
#print axioms withColour
#print axioms blockJet_affine
#print axioms coupled_eq
#print axioms oneField_entry
#print axioms zeroField_entry
#print axioms second_same
#print axioms regularSpin
#print axioms atSymbol
#print axioms atCurvature
#print axioms symbolProduct
end Knot036.Chart
end
