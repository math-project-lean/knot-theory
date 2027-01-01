import RotatedSecond

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2340000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Matrix
namespace Knot036.Gaussian


open MvPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev M4 (I : Type*) := Fin 4 → Matrix I I ℝ
abbrev M44 (I : Type*) := Fin 4 → Fin 4 → Matrix I I ℝ
abbrev Geo := Fin 4 → Fin 4 → Poly
abbrev Drift := Fin 4 → ℝ

def diagP (p : Poly) (i j : I) : Poly := if i=j then p else 0

def linearP (W : M4 I) (i j : I) : Poly :=
  ∑ k, C (W k i j) * X k

def quadraticP (U : M44 I) (i j : I) : Poly :=
  ∑ k, ∑ l, C (U k l i j) * (X k * X l)

def wprod (W : M4 I) : M44 I := fun k l => W k * W l
def wdiag (U : M44 I) : Matrix I I ℝ := ∑ k, U k k
def wmixed (D : Geo) (W : M4 I) (i j : I) (k : Fin 4) : Poly :=
  ∑ l, D k l * C (W l i j)
def wdrift (b : Drift) (W : M4 I) : Matrix I I ℝ := ∑ k, b k • W k

def connDrift (D : Geo) (W : M4 I) (U : M44 I) (i j : I) (k : Fin 4) : Poly :=
  wmixed D W i j k + ∑ l, C (U l k i j) * X l

def connValue (b : Drift) (W : M4 I) (U : M44 I) (V : Matrix I I ℝ) : Matrix I I ℝ :=
  V + wdrift b W - wdiag (wprod W) - wdiag U

def parallelOne (a : ℝ) (p : Poly) (W : M4 I) : KernelMatrix I :=
  fun i j => diagP p i j - C a * linearP W i j

def parallelTwo (a : ℝ) (p : Poly) (W : M4 I) (U : M44 I) (V : Matrix I I ℝ) :
    KernelMatrix I :=
  fun i j => -(linearP W i j * p) + C a *
    (C (1/2:ℝ) * (quadraticP (wprod W) i j - quadraticP U i j) - C (V i j))

def connZero (J : Jet I) (D : Geo) (b : Drift) (W : M4 I) : Prop :=
  (∀ i j k l, J.second 0 i j k l = diagP (D k l) i j) ∧
  (∀ i j k, J.first 0 i j k = diagP (C (b k)) i j - C 2 * C (W k i j))

def connOne (J : Jet I) (D D' : Geo) (b : Drift) (b' : Fin 4 → Poly) (W : M4 I)
    (U : M44 I) (V : Matrix I I ℝ) : Prop :=
  (∀ i j k l, J.second 1 i j k l = diagP (D' k l) i j) ∧
  (∀ i j k, J.first 1 i j k = diagP (b' k) i j - C 2 * connDrift D W U i j k) ∧
  (∀ i j, J.potential 0 i j = C (connValue b W U V i j))

theorem matrixSolved.early {L : Corrections I} {a : ℝ} {P : ℕ → KernelMatrix I}
    (h : matrixSolved L a P) (i j : I) :
    transport 1 (P 1 i j) + applyRows L 0 (scalarId a) i j = 0 ∧
    transport 2 (P 2 i j) + (applyRows L 0 (P 1) i j +
      applyRows L 1 (scalarId a) i j) = 0 := by
  rw [← h.initial_eq]
  constructor
  · have he := congrFun ((h j).2 1 (by decide)) i
    norm_num [Finset.sum_range_succ,Pi.add_apply, vectorTransport,applyRows] at he ⊢
    exact he
  · have he := congrFun ((h j).2 2 (by decide)) i
    norm_num [Finset.sum_range_succ,Pi.add_apply, vectorTransport,applyRows] at he ⊢
    first | exact he | rw [add_comm (L 0 _ i)] ; exact he
#print axioms M4
#print axioms M44
#print axioms Geo
#print axioms Drift
#print axioms diagP
#print axioms linearP
#print axioms quadraticP
#print axioms wprod
#print axioms wdiag
#print axioms wmixed
#print axioms wdrift
#print axioms connDrift
#print axioms connValue
#print axioms parallelOne
#print axioms parallelTwo
#print axioms connZero
#print axioms connOne
#print axioms matrixSolved.early
end Knot036.Gaussian
end
