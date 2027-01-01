import FramePull
import CommonTravel
import BlockJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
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


abbrev MetricArray := Fin 4 → Fin 4 → Plane → ℝ
abbrev DriftArray := Fin 4 → Plane → ℝ
abbrev FibreConn := Connection Fibre

def scalarSecond (A a : FirstMatrix) (G : MetricArray) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ j k, A j x * a k x + A k x * a j x = (-(2:ℝ) * G j k x) • (1:FlatOp)

def connLine (G : MetricArray) (C : FibreConn) (k : Fin 4) (x : Plane) : FlatOp :=
  ∑ j, G k j x • C x (unit j)

def scalarFirst (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (G : MetricArray) (β : DriftArray) (C : FibreConn) (W : Set Plane) : Prop :=
  ∀ x ∈ W, ∀ k, oneField A B a b k x =
    β k x • (1 : FlatOp) - (2:ℝ) • connLine G C k x

def scalarValue (A : FirstMatrix) (B b : ZeroMatrix)
    (β : DriftArray) (C : FibreConn) (V : FlatOp) : Prop :=
  zeroField A B b 0 = V + (∑ j, β j 0 • C 0 (unit j)) -
    (∑ j, C 0 (unit j) * C 0 (unit j)) - ∑ j, fderiv ℝ C 0 (unit j) (unit j)

def laplaceData (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (G : MetricArray) (β : DriftArray) (C : FibreConn) (V : FlatOp) (W : Set Plane) : Prop :=
  scalarSecond A a G W ∧ scalarFirst A B a b G β C W ∧ scalarValue A B b β C V

def metricJet (G : MetricArray) (m : ℕ) : Geo :=
  fun j k => homogeneous m (fun z => G j k (rectPlane z) - if j=k then 1 else 0)

def driftJet (β : DriftArray) : Fin 4 → Poly :=
  fun j => homogeneous 1 (fun z => β j (rectPlane z))

def driftVal (β : DriftArray) : Drift := fun j => β j 0
def connMatrix (C : FibreConn) : M4 Row := fun k => fibreMatrix (C 0 (unit k))
def connDerivative (C : FibreConn) : M44 Row :=
  fun j k => fibreMatrix (fderiv ℝ C 0 (unit j) (unit k))

def standardMetric (G : MetricArray) : Prop :=
  ∀ j k, G j k 0 = if j=k then 1 else 0

def smoothData (G : MetricArray) (β : DriftArray) (C : FibreConn) (W : Set Plane) : Prop :=
  (∀ j k, ContDiffOn ℝ ∞ (G j k) W) ∧ (∀ k, ContDiffOn ℝ ∞ (β k) W) ∧
    ContDiffOn ℝ ∞ C W
#print axioms MetricArray
#print axioms DriftArray
#print axioms FibreConn
#print axioms scalarSecond
#print axioms connLine
#print axioms scalarFirst
#print axioms scalarValue
#print axioms laplaceData
#print axioms metricJet
#print axioms driftJet
#print axioms driftVal
#print axioms connMatrix
#print axioms connDerivative
#print axioms standardMetric
#print axioms smoothData
end Knot036.Chart
end
