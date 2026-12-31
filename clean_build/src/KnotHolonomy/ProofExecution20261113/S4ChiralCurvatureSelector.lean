import KnotHolonomy.ProofExecution20261113.S4NativeClifford
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Draft: finite tensor expressions only; identification with connection curvature
is a separate obligation. No theorem in this file has yet been Lean checked. -/
noncomputable section
open scoped BigOperators InnerProductSpace Manifold Matrix ComplexConjugate
open Module
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector

abbrev E5 := S4StereographicMetric.E5
abbrev S4 := S4StereographicMetric.S4
abbrev M := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

run_cmd do let err ← IO.getStderr; err.putStrLn "B113:BEGIN:NOT_PASS"; err.flush

/-- The literal finite expression, not yet identified with any connection curvature. -/
def finiteCurvature (p : S4) (u v : TangentSpace (𝓡 4) p) : M :=
  (1 / 4 : ℂ) • (S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) *
    S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) -
    S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) *
    S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u))

theorem finiteCurvature_full_value : finiteCurvature =
  (fun (p : S4) (u v : TangentSpace (𝓡 4) p) =>
    (1 / 4 : ℂ) • (S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) -
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u))) := by rfl

private theorem ambient_pair (p : S4) (u v : TangentSpace (𝓡 4) p) :
    S4NativeClifford.nativeClifford p u * S4NativeClifford.nativeClifford p v =
    -(S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) *
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)) := by
  let n := S4AmbientClifford.G (p : E5)
  let a := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u)
  let b := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)
  have hn : n * n = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hna : n * a + a * n = 0 := by
    have h := S4AmbientClifford.ambient_clifford.1 (p : E5)
      (S4OutwardNativeOrientation.ambientColumn p u)
    have ht := S4NativeClifford.native_clifford_contract.1 p u
    have hh : n * a + a * n =
        ((2 : ℂ) * (⟪(p : E5), S4OutwardNativeOrientation.ambientColumn p u⟫_ℝ : ℂ)) • (1 : M) := by
      simpa [n, a, PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h
    simpa [ht] using hh
  have han : a * n = -(n * a) := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hna)
  change (n*a)*(n*b) = -(a*b)
  rw [mul_assoc, ← mul_assoc a n b, han, neg_mul, mul_neg,
    ← mul_assoc n (n*a) b, ← mul_assoc n n a, hn, one_mul]

theorem finiteCurvature_native (p : S4) (u v : TangentSpace (𝓡 4) p) :
    finiteCurvature p u v =
      (-(1 / 4 : ℂ)) • (S4NativeClifford.nativeClifford p u *
        S4NativeClifford.nativeClifford p v -
        S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p u) := by
  simp only [ambient_pair]
  simp only [finiteCurvature, neg_sub_neg, smul_sub, neg_smul]

run_cmd do let err ← IO.getStderr; err.putStrLn "B113:CURVATURE_FORMULA:NOT_PASS"; err.flush


private theorem frame_square (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (i : Fin 4) :
    S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b i) = -(1 : M) := by
  have h := (S4NativeClifford.native_clifford_contract.2.1 p (b i) (b i)).1
  rw [hb i i] at h
  norm_num at h
  ext x y
  have hxy := congrArg (fun A : M => A x y) h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hxy ⊢
  linear_combination (1 / 2 : ℂ) * hxy

private theorem frame_swap (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (i j : Fin 4) (hij : i ≠ j) :
    S4NativeClifford.nativeClifford p (b j) * S4NativeClifford.nativeClifford p (b i) =
    -(S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)) := by
  have h := (S4NativeClifford.native_clifford_contract.2.1 p (b i) (b j)).1
  rw [hb i j, if_neg hij] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_smul] at h
  exact add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using h)

private theorem frame_pair_square (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (i j : Fin 4) (hij : i ≠ j) :
    (S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)) *
      (S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)) = -(1 : M) := by
  let a := S4NativeClifford.nativeClifford p (b i)
  let c := S4NativeClifford.nativeClifford p (b j)
  have ha : a*a = -(1 : M) := frame_square p b hb i
  have hc : c*c = -(1 : M) := frame_square p b hb j
  have hca : c*a = -(a*c) := frame_swap p b hb i j hij
  change (a*c)*(a*c) = -(1 : M)
  rw [mul_assoc, ← mul_assoc c a c, hca, neg_mul, mul_neg,
    ← mul_assoc a (a*c) c, ← mul_assoc a a c, ha, neg_mul, one_mul, neg_mul, hc, neg_neg]

private theorem frame_curvature_term (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (i j : Fin 4) (hij : i ≠ j) :
    (S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)) *
      finiteCurvature p (b i) (b j) = (1 / 2 : ℂ) • (1 : M) := by
  have hs := frame_pair_square p b hb i j hij
  have hswap := frame_swap p b hb i j hij
  rw [finiteCurvature_native, hswap, sub_neg_eq_add]
  simp only [mul_smul_comm, mul_add, hs]
  first | module

/-- Six actual orthonormal-frame terms; this is finite algebra, not a Dirac-square theorem. -/
theorem finite_spin_contraction (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then
      (S4NativeClifford.nativeClifford p (b i) * S4NativeClifford.nativeClifford p (b j)) *
        finiteCurvature p (b i) (b j) else 0) = (3 : ℂ) • (1 : M) := by
  have h01 := frame_curvature_term p b hb 0 1 (by decide)
  have h02 := frame_curvature_term p b hb 0 2 (by decide)
  have h03 := frame_curvature_term p b hb 0 3 (by decide)
  have h12 := frame_curvature_term p b hb 1 2 (by decide)
  have h13 := frame_curvature_term p b hb 1 3 (by decide)
  have h23 := frame_curvature_term p b hb 2 3 (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.isValue, Nat.reduceAdd,
    Nat.reduceLT, ↓reduceIte, zero_add, add_zero]
  have fi1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  have fi2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := by decide
  have fi3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := by decide
  simp only [fi1, fi2, fi3]
  rw [h01, h02, h03, h12, h13, h23]
  first | module

run_cmd do let err ← IO.getStderr; err.putStrLn "B113:CONTRACTION:NOT_PASS"; err.flush

open S4NativeClifford
/-- Candidate B113 selector identities. Draft only: no Lean run has been performed. -/
theorem positive_chirality_selectors
    (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) =
      if i = j then 1 else 0) :
    let c := fun i : Fin 4 => nativeClifford p (b i)
    let P := S4AmbientClifford.Pplus p
    (c 0 * c 1 * P = c 2 * c 3 * P) ∧
    (c 0 * c 2 * P = -(c 1 * c 3 * P)) ∧
    (c 0 * c 3 * P = c 1 * c 2 * P) := by
  dsimp only
  let c : Fin 4 → M := fun i => nativeClifford p (b i)
  let P : M := S4AmbientClifford.Pplus p
  change (c 0 * c 1 * P = c 2 * c 3 * P) ∧
    (c 0 * c 2 * P = -(c 1 * c 3 * P)) ∧
    (c 0 * c 3 * P = c 1 * c 2 * P)
  have hsq (i : Fin 4) : c i * c i = -(1 : M) := frame_square p b hb i
  have hanti (i j : Fin 4) (hij : i ≠ j) : c i * c j = -(c j * c i) :=
    frame_swap p b hb j i (Ne.symm hij)
  have hsq' (i : Fin 4) (x : M) : c i * (c i * x) = -x := by
    rw [← mul_assoc, hsq i]; simp
  have hswap (i j : Fin 4) (hij : i ≠ j) (x : M) :
      c i * (c j * x) = -(c j * (c i * x)) := by
    rw [← mul_assoc, hanti i j hij, neg_mul, mul_assoc]
  have hG : S4AmbientClifford.G (p : E5) * P = P := by
    have hg := (S4AmbientClifford.ambient_clifford.2.2 p).1
    dsimp [P, S4AmbientClifford.Pplus]
    simp only [mul_smul_comm, mul_add, mul_one, hg, smul_add]
    first | module
  have hv : c 0 * (c 1 * (c 2 * (c 3 * P))) = -P := by
    have h := S4NativeClifford.OutwardVolume.native_outward_volume p b ho hb
    have hm := congrArg (fun x : M => x * P) h
    change -(c 0 * c 1 * c 2 * c 3) * P = _ at hm
    rw [neg_mul, hG] at hm
    simpa only [mul_assoc] using (neg_eq_iff_eq_neg.mp hm)
  have h01 := congrArg (fun x : M => c 1 * (c 0 * x)) hv
  have h02 := congrArg (fun x : M => c 2 * (c 0 * x)) hv
  have h03 := congrArg (fun x : M => c 3 * (c 0 * x)) hv
  simp only [hsq', hswap 1 0 (by decide), mul_neg, neg_neg] at h01
  simp only [hsq', hswap 2 1 (by decide), hswap 2 0 (by decide),
    mul_neg, neg_neg] at h02
  simp only [hsq', hswap 3 1 (by decide), hswap 3 2 (by decide),
    hswap 3 0 (by decide), mul_neg, neg_neg] at h03
  constructor
  · simpa only [mul_assoc] using h01.symm
  constructor
  · simpa only [mul_assoc] using h02.symm
  · simpa only [mul_assoc] using h03.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B113:SELECTORS:NOT_PASS"; err.flush

/- Unelaborated author draft; requires Mathlib.LinearAlgebra.Matrix.Kronecker.
   Pair signs are explicit hypotheses and must be matched to the actual B113 convention.
   This proves only the algebraic selector, not the pair identities or curvature bridge. -/
open scoped BigOperators Kronecker

abbrev SpinIndex := Fin 2 ⊕ Fin 2
abbrev SpinMat := Matrix SpinIndex SpinIndex ℂ
abbrev GaugeMat := Matrix (Fin 2) (Fin 2) ℂ

private theorem tensor_neg_left (A : SpinMat) (B : GaugeMat) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext x y
  simp [Matrix.kroneckerMap_apply]

private theorem tensor_neg_right (A : SpinMat) (B : GaugeMat) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext x y
  simp [Matrix.kroneckerMap_apply]

/-- Finite scalar selector, conditional on the chirality and ASD equations. -/
private theorem scalar_ASD_selector (P : SpinMat) (c : Fin 4 → SpinMat)
    (F : Fin 4 → Fin 4 → ℂ)
    (hp01 : (c 0 * c 1) * P = (c 2 * c 3) * P)
    (hp02 : (c 0 * c 2) * P = -((c 1 * c 3) * P))
    (hp03 : (c 0 * c 3) * P = (c 1 * c 2) * P)
    (hf01 : F 0 1 = -(F 2 3))
    (hf02 : F 0 2 = F 1 3)
    (hf03 : F 0 3 = -(F 1 2)) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then F i j • (c i * c j) else 0) * P = 0 := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul, smul_mul_assoc]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.isValue, Nat.reduceAdd,
    Nat.reduceLT, ↓reduceIte, zero_add, add_zero]
  have fi1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  have fi2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := by decide
  have fi3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := by decide
  simp only [fi1, fi2, fi3]
  rw [hp01, hp02, hp03, hf01, hf02, hf03]
  simp only [neg_smul, smul_neg]
  abel

/-- Rank-eight selector using the actual Kronecker matrix product. -/
private theorem matrix_ASD_selector (P : SpinMat) (c : Fin 4 → SpinMat)
    (F : Fin 4 → Fin 4 → GaugeMat)
    (hp01 : (c 0 * c 1) * P = (c 2 * c 3) * P)
    (hp02 : (c 0 * c 2) * P = -((c 1 * c 3) * P))
    (hp03 : (c 0 * c 3) * P = (c 1 * c 2) * P)
    (hf01 : F 0 1 = -(F 2 3))
    (hf02 : F 0 2 = F 1 3)
    (hf03 : F 0 3 = -(F 1 2)) :
    (∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then (c i * c j) ⊗ₖ F i j else 0) *
      (P ⊗ₖ (1 : GaugeMat)) = 0 := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.isValue, Nat.reduceAdd,
    Nat.reduceLT, ↓reduceIte, zero_add, add_zero]
  have fi1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  have fi2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := by decide
  have fi3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := by decide
  simp only [fi1, fi2, fi3]
  simp only [← Matrix.mul_kronecker_mul, mul_one]
  rw [hp01, hp02, hp03, hf01, hf02, hf03]
  simp only [tensor_neg_left, tensor_neg_right]
  abel



/-- The three ASD coefficient equations act on the actual positive projector. -/
theorem scalar_ASD_native (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (F : Fin 4 → Fin 4 → ℂ)
    (h01 : F 0 1 + F 2 3 = 0) (h02 : F 0 2 - F 1 3 = 0)
    (h03 : F 0 3 + F 1 2 = 0) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then
      (F i j) • (nativeClifford p (b i) * nativeClifford p (b j)) else 0) *
      S4AmbientClifford.Pplus p = 0 := by
  have hp := positive_chirality_selectors p b ho hb
  exact scalar_ASD_selector (S4AmbientClifford.Pplus p)
    (fun i => nativeClifford p (b i)) F hp.1 hp.2.1 hp.2.2
    (add_eq_zero_iff_eq_neg.mp h01) (sub_eq_zero.mp h02) (add_eq_zero_iff_eq_neg.mp h03)

/-- The same selector with the explicit complex 4-by-2 tensor action. -/
theorem matrix_ASD_native (p : S4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (h01 : F 0 1 + F 2 3 = 0) (h02 : F 0 2 - F 1 3 = 0)
    (h03 : F 0 3 + F 1 2 = 0) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then
      (nativeClifford p (b i) * nativeClifford p (b j)) ⊗ₖ F i j else 0) *
      (S4AmbientClifford.Pplus p ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  have hp := positive_chirality_selectors p b ho hb
  exact matrix_ASD_selector (S4AmbientClifford.Pplus p)
    (fun i => nativeClifford p (b i)) F hp.1 hp.2.1 hp.2.2
    (add_eq_zero_iff_eq_neg.mp h01) (sub_eq_zero.mp h02) (add_eq_zero_iff_eq_neg.mp h03)

run_cmd do let err ← IO.getStderr; err.putStrLn "B113:TENSOR:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B113:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector










