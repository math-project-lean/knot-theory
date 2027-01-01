import KnotHolonomy.ContractRevision20261020.NativeFrozenMetricFrame

/-! The SAME alternating two-form coefficients in a constant frame.
The full four-by-four family and the original six oriented coefficients
are related by literal finite sums. Their actual distributional exterior
derivative transforms by the third tensor power of the SAME frame. -/
noncomputable section
set_option autoImplicit false
open Function MeasureTheory TemperedDistribution
open scoped Topology BigOperators Matrix SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeCovariantCalculus LineDeriv

section Algebra
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The literal alternating family in the original pair order
01,02,03,23,31,12. It only unpacks the same six coefficients. -/
def nativeAlternatingPairFamily (u : Fin 6 → W) : Fin 4 → Fin 4 → W :=
  ![![0,u 0,u 1,u 2],![-u 0,0,u 5,-u 4],
    ![-u 1,-u 5,0,u 3],![-u 2,u 4,-u 3,0]]

theorem nativeAlternatingPairFamily_pair (u : Fin 6 → W) (k : Fin 6) :
    nativeAlternatingPairFamily u (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) = u k := by
  fin_cases k <;> simp [nativeAlternatingPairFamily,ASDGeometry.pairFirst,ASDGeometry.pairSecond]

theorem nativeAlternatingPairFamily_diagonal (u : Fin 6 → W) (i : Fin 4) :
    nativeAlternatingPairFamily u i i = 0 := by
  fin_cases i <;> simp [nativeAlternatingPairFamily]

theorem nativeAlternatingPairFamily_skew (u : Fin 6 → W) (i j : Fin 4) :
    nativeAlternatingPairFamily u i j = -nativeAlternatingPairFamily u j i := by
  fin_cases i <;> fin_cases j <;> simp [nativeAlternatingPairFamily]

theorem nativeAlternatingPairFamily_reconstruct (F : Fin 4 → Fin 4 → W)
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F i j = -F j i) :
    nativeAlternatingPairFamily
      (fun k => F (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) = F := by
  have h10 := hskew 1 0
  have h20 := hskew 2 0
  have h30 := hskew 3 0
  have h21 := hskew 2 1
  have h32 := hskew 3 2
  have h13 := hskew 1 3
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeAlternatingPairFamily,ASDGeometry.pairFirst,ASDGeometry.pairSecond,
      hdiag,h10,h20,h30,h21,h32,h13]

def nativeConstantTwoFormPullback (P : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → W) (i j : Fin 4) : W :=
  ∑ a : Fin 4, ∑ b : Fin 4, (P a i*P b j) • F a b

/-- The full tensor sum equals exactly the original six-by-six minor
matrix acting on the same six entries. -/
theorem nativeConstantTwoFormPullback_alternating
    (P : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 6 → W) (i j : Fin 4) :
    nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u) i j =
      ∑ k : Fin 6,
        (P (ASDGeometry.pairFirst k) i*P (ASDGeometry.pairSecond k) j -
          P (ASDGeometry.pairFirst k) j*P (ASDGeometry.pairSecond k) i) • u k := by
  simp [nativeConstantTwoFormPullback,nativeAlternatingPairFamily,
    ASDGeometry.pairFirst,ASDGeometry.pairSecond,Fin.sum_univ_succ]
  module

theorem nativeConstantTwoFormPullback_pair
    (P : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 6 → W) (k : Fin 6) :
    nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u)
      (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) =
        nativeCoefficientMatrixAction (nativeExteriorTwoMatrix P) u k := by
  rw [nativeConstantTwoFormPullback_alternating]
  rfl

theorem nativeConstantTwoFormPullback_diagonal
    (P : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 6 → W) (i : Fin 4) :
    nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u) i i = 0 := by
  rw [nativeConstantTwoFormPullback_alternating]
  simp only [sub_self,zero_smul,Finset.sum_const_zero]

theorem nativeConstantTwoFormPullback_skew
    (P : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 6 → W) (i j : Fin 4) :
    nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u) i j =
      -nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u) j i := by
  rw [nativeConstantTwoFormPullback_alternating,nativeConstantTwoFormPullback_alternating,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← neg_smul,neg_sub]

theorem nativeConstantTwoFormPullback_eq_pairFamily
    (P : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 6 → W) :
    nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u) =
      nativeAlternatingPairFamily (nativeCoefficientMatrixAction (nativeExteriorTwoMatrix P) u) := by
  have h := nativeAlternatingPairFamily_reconstruct
    (nativeConstantTwoFormPullback P (nativeAlternatingPairFamily u))
    (nativeConstantTwoFormPullback_diagonal P u) (nativeConstantTwoFormPullback_skew P u)
  simpa only [nativeConstantTwoFormPullback_pair] using h.symm

end Algebra

section Distribution
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem nativeConstantTwoFormPullback_lineDeriv
    (P : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (m : Model 4) (i j : Fin 4) :
    ∂_{m} (nativeConstantTwoFormPullback P F i j) =
      nativeConstantTwoFormPullback P (fun a b => ∂_{m} (F a b)) i j := by
  simp only [nativeConstantTwoFormPullback,lineDerivOp_sum,lineDerivOp_smul]

theorem nativeConstantTwoFormPullback_frameDerivative
    (P : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (i j k : Fin 4) :
    ∂_{nativeConstantMatrixFrame P i} (nativeConstantTwoFormPullback P F j k) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (P a i*P b j*P c k) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ a} (F b c) := by
  rw [nativeConstantMatrixFrame_lineDeriv]
  simp only [nativeConstantTwoFormPullback,lineDerivOp_sum,lineDerivOp_smul,
    Finset.smul_sum,smul_smul,mul_assoc]

/-- The genuine exterior derivative transforms by the same constant
frame in all three slots. No coordinate invariance is assumed. -/
theorem nativeConstantTwoFormPullback_bianchi
    (P : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W))
    (i j k : Fin 4) :
    nativeFrameExteriorTwo (nativeConstantMatrixFrame P) (nativeConstantTwoFormPullback P F) i j k =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (P a i*P b j*P c k) • nativeDistributionExteriorTwo F a b c := by
  have hsecond :
      ∂_{nativeConstantMatrixFrame P j} (nativeConstantTwoFormPullback P F i k) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (P a i*P b j*P c k) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ b} (F a c) := by
    rw [nativeConstantTwoFormPullback_frameDerivative]
    calc
      _ = ∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (P a j*P b i*P c k) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ a} (F b c) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro c hc
        congr 1
        ring
  have hthird :
      ∂_{nativeConstantMatrixFrame P k} (nativeConstantTwoFormPullback P F i j) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (P a i*P b j*P c k) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ c} (F a b) := by
    rw [nativeConstantTwoFormPullback_frameDerivative]
    calc
      _ = ∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
          (P a k*P b i*P c j) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ a} (F b c) :=
        Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4,
          (P a k*P b i*P c j) • ∂_{EuclideanSpace.basisFun (Fin 4) ℝ a} (F b c) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro c hc
        congr 1
        ring
  rw [nativeFrameExteriorTwo,nativeConstantTwoFormPullback_frameDerivative P F i j k,
    hsecond,hthird]
  simp only [nativeDistributionExteriorTwo,smul_add,smul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem nativeConstantTwoFormPullback_memSobolev
    (P : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (s : ℝ)
    (hF : ∀ a b, MemSobolev s 2 (F a b)) (i j : Fin 4) :
    MemSobolev s 2 (nativeConstantTwoFormPullback P F i j) := by
  apply nativeSobolev_finsetSum Finset.univ s
  intro a ha
  apply nativeSobolev_finsetSum Finset.univ s
  intro b hb
  simpa only [Complex.coe_smul] using (hF a b).smul ((P a i*P b j : ℝ) : ℂ)

theorem nativeConstantTwoFormPullback_bianchi_memSobolev
    (P : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → 𝓢'(Model 4,W)) (s : ℝ)
    (hd : ∀ a b c, MemSobolev s 2 (nativeDistributionExteriorTwo F a b c)) (i j k : Fin 4) :
    MemSobolev s 2 (nativeFrameExteriorTwo (nativeConstantMatrixFrame P)
      (nativeConstantTwoFormPullback P F) i j k) := by
  rw [nativeConstantTwoFormPullback_bianchi]
  apply nativeSobolev_finsetSum Finset.univ s
  intro a ha
  apply nativeSobolev_finsetSum Finset.univ s
  intro b hb
  apply nativeSobolev_finsetSum Finset.univ s
  intro c hc
  simpa only [Complex.coe_smul] using (hd a b c).smul ((P a i*P b j*P c k : ℝ) : ℂ)

end Distribution
end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
