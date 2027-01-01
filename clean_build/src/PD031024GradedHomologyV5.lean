import PD031024PairLES
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
private theorem down_prev (n : ℕ) : (ComplexShape.down ℕ).prev n = n+1 :=
  (ComplexShape.down ℕ).prev_eq' (by simp)
private theorem down_next_succ (n : ℕ) : (ComplexShape.down ℕ).next (n+1) = n :=
  (ComplexShape.down ℕ).next_eq' (by simp)
private theorem down_next (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n with
  | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; simp)
  | succ n => exact down_next_succ n
variable (C D : ChainComplex (ModuleCat.{0} ℚ) ℕ) (p : ℕ)
variable (L : ∀ q, C.X (p+q) ⟶ D.X q)
variable (hL : ∀ q, L (q+1) ≫ D.d (q+1) q = ((-1:ℤ)^p) • (C.d (p+q+1) (p+q) ≫ L q))

include hL

theorem graded_signed_left (q : ℕ) :
    (((-1:ℤ)^p) • L (q+1)) ≫ D.d (q+1) q = C.d (p+q+1) (p+q) ≫ L q := by
  have hs : ((-1:ℤ)^p)*((-1:ℤ)^p) = 1 := by rw [← mul_pow]; simp
  rw [Preadditive.zsmul_comp,hL,← mul_smul,hs,one_smul]

def gradedPositiveShortMap (q : ℕ) :
    C.sc' (p+(q+1)+1) (p+(q+1)) (p+q) ⟶ D.sc' (q+2) (q+1) q :=
  ShortComplex.homMk (((-1:ℤ)^p) • L (q+2)) (L (q+1)) (((-1:ℤ)^p) • L q)
    (graded_signed_left C D p L hL (q+1))
    (by
      change L (q+1) ≫ D.d (q+1) q = C.d (p+q+1) (p+q) ≫ (((-1:ℤ)^p) • L q)
      rw [Preadditive.comp_zsmul]
      exact hL q)

def gradedZeroShortMap : C.sc' (p+1) p (p-1) ⟶ D.sc' 1 0 0 :=
  ShortComplex.homMk (((-1:ℤ)^p) • L 1) (L 0) 0
    (graded_signed_left C D p L hL 0)
    (by
      change L 0 ≫ D.d 0 0 = C.d p (p-1) ≫ 0
      rw [D.shape 0 0 (by simp)]
      simp only [comp_zero])

def gradedPositiveHomologyMap (q : ℕ) : C.homology (p+(q+1)) ⟶ D.homology (q+1) :=
  (C.homologyIsoSc' (p+(q+1)+1) (p+(q+1)) (p+q) (down_prev _) (by rw [down_next]; omega)).hom ≫
    ShortComplex.homologyMap (gradedPositiveShortMap C D p L hL q) ≫
      (D.homologyIsoSc' (q+2) (q+1) q (down_prev _) (down_next_succ _)).inv

def gradedZeroHomologyMap : C.homology p ⟶ D.homology 0 :=
  (C.homologyIsoSc' (p+1) p (p-1) (down_prev _) (down_next _)).hom ≫
    ShortComplex.homologyMap (gradedZeroShortMap C D p L hL) ≫
      (D.homologyIsoSc' 1 0 0 (down_prev _) (down_next _)).inv
#print axioms gradedPositiveHomologyMap
#print axioms gradedZeroHomologyMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
