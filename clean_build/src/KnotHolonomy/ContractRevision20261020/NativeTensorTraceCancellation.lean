import KnotHolonomy.ContractRevision20261020.NativeMetricTraceCancellation
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast

/-! The complete finite cancellation for the last-two-slot trace.
All uncontracted tensor slots keep their original LC correction. The two
contracted slots cancel precisely the SAME inverse metric derivative. -/
noncomputable section
set_option autoImplicit false
open Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceCancellation
open NativeMetricTraceCancellation

variable {n p : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

def nativeTensorIndexTrace (H : Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin (p+2) → Fin n) → W) (index : Fin p → Fin n) : W :=
  ∑ i : Fin n, ∑ j : Fin n, H i j • T (Fin.snoc (Fin.snoc index i) j)

def nativeTensorIndexLC (C : Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin p → Fin n) → W) (index : Fin p → Fin n) : W :=
  ∑ slot : Fin p, ∑ i : Fin n, C i (index slot) • T (Function.update index slot i)

theorem nativeTensorIndexTrace_sub (H : Matrix (Fin n) (Fin n) ℝ)
    (T U : (Fin (p+2) → Fin n) → W) (index : Fin p → Fin n) :
    nativeTensorIndexTrace H (fun j => T j-U j) index =
      nativeTensorIndexTrace H T index-nativeTensorIndexTrace H U index := by
  simp only [nativeTensorIndexTrace,smul_sub,Finset.sum_sub_distrib]

theorem nativeTensorIndexLC_snoc (C : Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin (p+1) → Fin n) → W) (index : Fin p → Fin n) (i : Fin n) :
    nativeTensorIndexLC C T (Fin.snoc index i) =
      (∑ slot : Fin p, ∑ j : Fin n, C j (index slot) •
        T (Fin.snoc (Function.update index slot j) i)) +
      ∑ j : Fin n, C j i • T (Fin.snoc index j) := by
  classical
  rw [nativeTensorIndexLC,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,← Fin.snoc_update,Fin.update_snoc_last]

theorem nativeTensorIndexLC_lastTwo (C : Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin (p+2) → Fin n) → W) (index : Fin p → Fin n) (i j : Fin n) :
    nativeTensorIndexLC C T (Fin.snoc (Fin.snoc index i) j) =
      (∑ slot : Fin p, ∑ a : Fin n, C a (index slot) •
        T (Fin.snoc (Fin.snoc (Function.update index slot a) i) j)) +
      (∑ a : Fin n, C a i • T (Fin.snoc (Fin.snoc index a) j)) +
      ∑ a : Fin n, C a j • T (Fin.snoc (Fin.snoc index i) a) := by
  classical
  rw [nativeTensorIndexLC_snoc,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,← Fin.snoc_update,Fin.update_snoc_last]

theorem nativeTrace_fourSum_exchange {I J K L : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → W) :
    (∑ i : I, ∑ j : J, ∑ k : K, ∑ l : L, f i j k l) =
      ∑ k : K, ∑ l : L, ∑ i : I, ∑ j : J, f i j k l := by
  have h : (∑ ij : I × J, ∑ kl : K × L, f ij.1 ij.2 kl.1 kl.2) =
      ∑ kl : K × L, ∑ ij : I × J, f ij.1 ij.2 kl.1 kl.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem nativeTensorIndexTrace_freeSlots (H C : Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin (p+2) → Fin n) → W) (index : Fin p → Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, H i j •
      (∑ slot : Fin p, ∑ a : Fin n, C a (index slot) •
        T (Fin.snoc (Fin.snoc (Function.update index slot a) i) j))) =
      nativeTensorIndexLC C (nativeTensorIndexTrace H T) index := by
  simp only [nativeTensorIndexLC,nativeTensorIndexTrace,Finset.smul_sum,smul_smul]
  rw [nativeTrace_fourSum_exchange]
  apply Finset.sum_congr rfl
  intro slot _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem nativeTensorIndexTrace_LC_split (H C : Matrix (Fin n) (Fin n) ℝ)
    (T : (Fin (p+2) → Fin n) → W) (index : Fin p → Fin n) :
    nativeTensorIndexTrace H (nativeTensorIndexLC C T) index =
      nativeTensorIndexLC C (nativeTensorIndexTrace H T) index +
      nativeMetricMatrixTrace H (nativeMatrixLeftSlot C
        (fun i j => T (Fin.snoc (Fin.snoc index i) j))) +
      nativeMetricMatrixTrace H (nativeMatrixRightSlot C
        (fun i j => T (Fin.snoc (Fin.snoc index i) j))) := by
  unfold nativeTensorIndexTrace
  simp_rw [nativeTensorIndexLC_lastTwo]
  simp only [smul_add,Finset.sum_add_distrib]
  rw [nativeTensorIndexTrace_freeSlots]
  rfl

/-- Exact all-rank contraction/covariant-correction identity. -/
theorem nativeTensorTrace_covariant_cancellation
    (H C dH : Matrix (Fin n) (Fin n) ℝ)
    (hdH : ∀ i j, dH i j = -(∑ a : Fin n, C i a*H a j) - ∑ a : Fin n, H i a*C j a)
    (T U : (Fin (p+2) → Fin n) → W) (index : Fin p → Fin n) :
    nativeTensorIndexTrace dH T index + nativeTensorIndexTrace H U index -
        nativeTensorIndexLC C (nativeTensorIndexTrace H T) index =
      nativeTensorIndexTrace H (fun j => U j-nativeTensorIndexLC C T j) index := by
  let t : Matrix (Fin n) (Fin n) W := fun i j => T (Fin.snoc (Fin.snoc index i) j)
  have hmetric : nativeTensorIndexTrace dH T index =
      -nativeMetricMatrixTrace H (nativeMatrixLeftSlot C t) -
        nativeMetricMatrixTrace H (nativeMatrixRightSlot C t) := by
    have h := nativeMetricTrace_covariant_cancellation H C dH hdH t 0
    rw [nativeMetricMatrixTrace_sub,nativeMetricMatrixTrace_sub] at h
    have hz : nativeMetricMatrixTrace H (0 : Matrix (Fin n) (Fin n) W) = 0 := by
      simp only [nativeMetricMatrixTrace,Matrix.zero_apply,smul_zero,Finset.sum_const_zero]
    rw [hz,add_zero,zero_sub] at h
    simpa only [nativeTensorIndexTrace,nativeMetricMatrixTrace,t] using h
  rw [nativeTensorIndexTrace_sub,nativeTensorIndexTrace_LC_split,hmetric]
  dsimp only [t]
  abel

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceCancellation
