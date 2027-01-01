import AD05_H_1051.ActualOrderedRowsV2
import Mathlib.Data.Fin.Tuple.Basic
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {ι : Type} [LinearOrder ι]

def actualPrependLabel {n : ℕ} (a : ι) (l : actualOrderedLabels (ι:=ι) n)
 (h : ∀ j, a < l j) : actualOrderedLabels (ι:=ι) (n+1) :=
 OrderEmbedding.ofStrictMono (Fin.cons a l) (by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exfalso; omega
    | succ j => simpa using h j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le i.succ)) hij)
    | succ j => simpa using l.strictMono (Fin.succ_lt_succ_iff.mp hij))

@[simp] theorem actual_prepend_zero {n : ℕ} (a : ι) (l : actualOrderedLabels (ι:=ι) n)
 (h : ∀ j, a < l j) : actualPrependLabel a l h 0 = a := rfl
@[simp] theorem actual_prepend_succ {n : ℕ} (a : ι) (l : actualOrderedLabels (ι:=ι) n)
 (h : ∀ j, a < l j) (j : Fin n) : actualPrependLabel a l h j.succ = l j := rfl

@[simp] theorem actual_delete_prepend_zero {n : ℕ} (a : ι)
 (l : actualOrderedLabels (ι:=ι) n) (h : ∀ j, a < l j) :
 actualDeleteLabel (actualPrependLabel a l h) 0 = l := by
 ext j
 change (Fin.cons a (fun k : Fin n => l k) : Fin (n+1) → ι) ((0 : Fin (n+1)).succAbove j) = l j
 simp

theorem actual_delete_prepend_succ {n : ℕ} (a : ι)
 (l : actualOrderedLabels (ι:=ι) (n+1)) (h : ∀ j, a < l j) (j : Fin (n+1)) :
 actualDeleteLabel (actualPrependLabel a l h) j.succ =
 actualPrependLabel a (actualDeleteLabel l j) (fun k => h (j.succAbove k)) := by
 ext k
 cases k using Fin.cases with
 | zero =>
   change (Fin.cons a (fun k : Fin (n+1) => l k) : Fin (n+2) → ι) (j.succ.succAbove 0) = a
   simp
 | succ k =>
   change (Fin.cons a (fun k : Fin (n+1) => l k) : Fin (n+2) → ι) (j.succ.succAbove k.succ) = l (j.succAbove k)
   simp
#print axioms actualPrependLabel
#print axioms actual_prepend_zero
#print axioms actual_prepend_succ
#print axioms actual_delete_prepend_zero
#print axioms actual_delete_prepend_succ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
