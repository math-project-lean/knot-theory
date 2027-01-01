import UniqueTransport
import SmoothColumn

/-! Read the first two even coefficients from the actual recursion.
Normal coordinates and a synchronous frame remove the order-one operator.
The order-three correction need not vanish. -/
noncomputable section
namespace Knot036.Gaussian
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1050000

abbrev KernelMatrix (I : Type*) := I → I → Poly
variable {I : Type*}

def mt (k : ℕ) (P : KernelMatrix I) : KernelMatrix I := fun i j => transport k (P i j)

def applyRows (L : Corrections I) (k : ℕ) (P : KernelMatrix I) : KernelMatrix I :=
  fun i j => L k (fun b => P b j) i

def scalarId [DecidableEq I] (a : ℝ) : KernelMatrix I :=
  fun i j => MvPolynomial.C (if i = j then a else 0)

def matrixSolved [DecidableEq I] (L : Corrections I) (a : ℝ) (P : ℕ → KernelMatrix I) : Prop :=
  ∀ j, solved 5 L (fun i => if i=j then a else 0) (fun m i => P m i j)

theorem mt_injective (k : ℕ) (hk : 0 < k) : Function.Injective (mt (I := I) k) := by
  intro P Q h
  funext i j
  exact transport_injective k hk (congrFun (congrFun h i) j)

theorem mt_sub (k : ℕ) (P Q : KernelMatrix I) : mt k (P-Q) = mt k P - mt k Q := by
  funext i j
  exact (transport_linear k).map_sub (P i j) (Q i j)

theorem Jet.correct_zero [Fintype I] (J : Jet I) (k : ℕ) : J.correct k 0 = 0 := by
  funext i
  simp [Jet.correct,grad]

theorem Jet.first_vanish [Fintype I] (J : Jet I)
    (hs : ∀ i b j k, J.second 0 i b j k = 0)
    (hf : ∀ i b j, J.first 0 i b j = 0) (p : I → Poly) :
    J.correct 0 p = 0 := by
  funext i
  simp [Jet.correct,hs,hf]

variable [DecidableEq I] {L : Corrections I} {a : ℝ} {P : ℕ → KernelMatrix I}

theorem matrix_exists (L : Corrections I) (a : ℝ) : ∃ P, matrixSolved L a P := by
  choose p hp using fun j : I =>
    finite_transport L (fun i => if i=j then a else 0) 5
  exact ⟨fun m i j => p j m i, hp⟩

namespace matrixSolved

theorem initial_eq (h : matrixSolved L a P) : P 0 = scalarId a := by
  funext i j
  exact congrFun (h j).1 i

theorem one_eq (h : matrixSolved L a P) (h0 : ∀ p, L 0 p = 0) : P 1 = 0 := by
  funext i j
  have he := congrFun ((h j).2 1 (by decide)) i
  apply transport_injective 1 (by decide)
  simpa [vectorTransport,h0, show transport 1 0 = 0 from (transport_linear 1).map_zero] using he

theorem two (h : matrixSolved L a P) (h0 : ∀ p, L 0 p = 0) :
    mt 2 (P 2) + applyRows L 1 (scalarId a) = 0 := by
  rw [← h.initial_eq]
  funext i j
  have he := congrFun ((h j).2 2 (by decide)) i
  norm_num [Finset.sum_range_succ,Pi.add_apply,vectorTransport,h0,mt,applyRows] at he ⊢
  exact he

theorem four (h : matrixSolved L a P) (h0 : ∀ p, L 0 p = 0) (h2 : L 2 0 = 0) :
    mt 4 (P 4) + (applyRows L 3 (scalarId a) + applyRows L 1 (P 2)) = 0 := by
  rw [← h.initial_eq]
  funext i j
  have he := congrFun ((h j).2 4 (by decide)) i
  have h1 : (fun b => P 1 b j) = 0 := by rw [h.one_eq h0]; rfl
  norm_num [Finset.sum_range_succ,Pi.add_apply,vectorTransport,h0,h1,h2,mt,applyRows] at he ⊢
  exact he

end matrixSolved

#print axioms matrix_exists
#print axioms mt_sub
#print axioms Jet.correct_zero
#print axioms Jet.first_vanish
#print axioms matrixSolved.one_eq
#print axioms matrixSolved.two
#print axioms matrixSolved.four
end Knot036.Gaussian
end
