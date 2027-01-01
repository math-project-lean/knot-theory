import PlaneEntries
import LaplaceData036
import FieldJet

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


abbrev TangentConn := Connection Plane
abbrev ScalarForm := Plane → Plane →L[ℝ] ℝ
abbrev TangentMat := Plane →L[ℝ] Plane

def diracTerm (A : FirstMatrix) (C : FibreConn) : ZeroMatrix :=
  fun z => ∑ i, A i z * C z (unit i)

def christ (Γ : TangentConn) (x : Plane) (i j k : Fin 4) : ℝ :=
  Γ x (unit i) (unit j) k

def symmetricConn (Γ : TangentConn) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v w, Γ x v w = Γ x w v

def parallelSymbol (a : FirstMatrix) (C D : FibreConn) (Γ : TangentConn)
    (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ i k, fderiv ℝ (a k) x (unit i) + D x (unit i) * a k x =
    a k x * C x (unit i) - ∑ j, christ Γ x i j k • a j x

def geometricDrift (G : MetricArray) (Γ : TangentConn) : DriftArray :=
  fun k x => ∑ i, ∑ j, G i j x * christ Γ x i j k

def symbolPotential (A a : FirstMatrix) (C : FibreConn) : FlatOp :=
  ∑ p, A (diracPairFirst p) 0 * a (diracPairSecond p) 0 *
    connectionField C 0 (unit (diracPairFirst p)) (unit (diracPairSecond p))

def frameMetric (r : Plane → TangentMat) : MetricArray :=
  fun k l x => ∑ j, r x (unit j) k * r x (unit j) l

def frameSymbol (σ : Fin 4 → FlatOp) (r : Plane → TangentMat) : FirstMatrix :=
  fun k x => ∑ j, r x (unit j) k • σ j

def frameCompatible (r : Plane → TangentMat) (B Γ : TangentConn) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v, fderiv ℝ r x v = r x * B x v - Γ x v * r x

def spinCompatible (σ : Fin 4 → FlatOp) (C D : FibreConn) (B : TangentConn)
    (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ v k, D x v * σ k - σ k * C x v =
    ∑ j, planeMatrix (B x v) j k • σ j

def flatClifford (σ τ : Fin 4 → FlatOp) : Prop :=
  ∀ i j, σ i * τ j + σ j * τ i = if i=j then -((2:ℝ) • (1:FlatOp)) else 0

def pullForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Connection E) (R : Frame4) (y : Plane) : Connection E :=
  fun x => (C (y + R x)).comp R.toContinuousLinearMap

def pullFrame (r : Plane → TangentMat) (R : Frame4) (y : Plane) : Plane → TangentMat :=
  fun x => R.symm.toContinuousLinearMap * r (y + R x)

def pullChrist (Γ : TangentConn) (R : Frame4) (y : Plane) : TangentConn :=
  fun x => (ContinuousLinearMap.compL ℝ Plane Plane Plane R.symm.toContinuousLinearMap).comp
    (((ContinuousLinearMap.compL ℝ Plane Plane Plane).flip R.toContinuousLinearMap).comp
      (pullForm Γ R y x))
#print axioms TangentConn
#print axioms ScalarForm
#print axioms TangentMat
#print axioms diracTerm
#print axioms christ
#print axioms symmetricConn
#print axioms parallelSymbol
#print axioms geometricDrift
#print axioms symbolPotential
#print axioms frameMetric
#print axioms frameSymbol
#print axioms frameCompatible
#print axioms spinCompatible
#print axioms flatClifford
#print axioms pullForm
#print axioms pullFrame
#print axioms pullChrist
end Knot036.Chart
end
