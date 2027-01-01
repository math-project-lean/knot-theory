import CoordinateIndex
import ObservationBound
import ObservationLimit
import RowEvolution
import GaussianPanel
import PrimalAverage

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

open Filter
open Topology
open Set
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Knot036.Chart
open ShortIndex

def runField (A : FirstMatrix) (B : ZeroMatrix) (F : Kernel) : Kernel :=
  fun t y => operate A B (F t y)

def backField (A : FirstMatrix) (B : ZeroMatrix) (F : Kernel) : Kernel :=
  fun t y => reverseOp A B (F t y)

def heatError (F L : Kernel) : Kernel :=
  fun t y z => deriv (fun s => F s y z) t + L t y z

def HeatTests (U K : Set Plane) (b : Plane → ℝ) (k : Fin 12)
    (A : FirstMatrix) (B : ZeroMatrix) (F G : Kernel) : Prop :=
  GaussianPanel U K b k F (runField A B F)
    (backField A B (runField A B F)) (heatError F (backField A B (runField A B F))) ∧
  GaussianPanel U K b k G (backField A B G)
    (runField A B (backField A B G)) (heatError G (runField A B (backField A B G)))

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (P : Excision.Piece σ τ)

/-- Primal and dual charts, including the precise readback of the lifted column. -/
structure ModelRow where
  U : Set Plane
  b : Plane → ℝ
  k : Fin 12
  A : FirstMatrix
  B : ZeroMatrix
  S : LocalL2 →L[ℝ] P.H
  T : LocalL2 →L[ℝ] P.Y
  f : σ → Plane → Fibre
  g : τ → Plane → Fibre
  D : Reading
  E : Reading
  localPair : LocalPair P U A B S T
  source : Observation U (fun x => P.J (P.src x)) S f D
  target : Observation U P.tgt T g E

structure RowTests (a : ModelRow P) where
  K : Set Plane
  F : Kernel
  G : Kernel
  tests : HeatTests a.U K a.b a.k a.A a.B F G

namespace RowTests
variable {P} {a : ModelRow P} (q : RowTests P a)

def u : Panel P.H := q.tests.1.value.push a.S
def l : Panel P.H := q.tests.1.laplace.push a.S
def r : Panel P.H := q.tests.1.remainder.push a.S
def c : Panel P.Y := q.tests.1.cross.push a.T
def v : Panel P.Y := q.tests.2.value.push a.T
def m : Panel P.Y := q.tests.2.laplace.push a.T
def w : Panel P.Y := q.tests.2.remainder.push a.T
def e : Panel P.H := q.tests.2.cross.push a.S

def d : ℝ → Plane → ℝ := rowTrace a.D a.b a.k q.F
def d' : ℝ → Plane → ℝ := rowTrace a.E a.b a.k q.G

theorem represented : in_coordinates P q.u q.l q.c q.v q.m q.e := by
  intro t y
  exact ⟨a.U,a.A,a.B,a.S,a.T,q.F t y,q.G t y,a.localPair,
    q.tests.1.test t y,q.tests.2.test t y,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RowTests
#print axioms runField
#print axioms backField
#print axioms heatError
#print axioms HeatTests
#print axioms ModelRow
#print axioms RowTests
#print axioms RowTests.u
#print axioms RowTests.l
#print axioms RowTests.r
#print axioms RowTests.c
#print axioms RowTests.v
#print axioms RowTests.m
#print axioms RowTests.w
#print axioms RowTests.e
#print axioms RowTests.d
#print axioms RowTests.d'
#print axioms RowTests.represented
end Knot036.Chart
end
