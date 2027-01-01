import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound

/-!
The metric of the ORIGINAL adjoint model is forced by its actual bracket.
Every derivation of that bracket is skew for the normalized Frobenius
pairing. The finite coordinate calculation uses the already verified exact
matrix dictionary; no new Lie algebra, norm or geometric connection is
substituted for the original objects.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeAdjointDerivationMetric
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeAdjointModelIdentification NativeSharpCommutatorBound
open NativeWeakCurvatureConstruction

/-- Three real coordinates of the same retained real-plus-complex model. -/
def nativeHilbertRealCoordinates : SU2HilbertTrace.HilbertSU2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.fst, p.snd.re, p.snd.im]
  invFun a := WithLp.toLp 2 (a 0, (⟨a 1, a 2⟩ : ℂ))
  left_inv p := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> rfl
  right_inv a := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl
  map_smul' r p := by
    funext i
    fin_cases i <;> simp [smul_eq_mul]

def nativeAdjointRealCoordinates : AdjointModel ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  nativeHilbertEquiv.trans nativeHilbertRealCoordinates

/-- Literal coordinates of twice the oriented three-dimensional cross product. -/
def nativeCrossBracket (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * (a 1 * b 2 - a 2 * b 1),
    2 * (a 2 * b 0 - a 0 * b 2),
    2 * (a 0 * b 1 - a 1 * b 0)]

theorem nativeAdjointRealCoordinates_inner (a b : AdjointModel) :
    ⟪a,b⟫_ℝ = ∑ i : Fin 3,
      nativeAdjointRealCoordinates a i * nativeAdjointRealCoordinates b i := by
  rw [← nativeHilbertEquiv_inner]
  simp [nativeAdjointRealCoordinates, nativeHilbertRealCoordinates,
    WithLp.prod_inner_apply, Fin.sum_univ_three, Complex.inner,
    Complex.mul_re, Complex.mul_im]
  ring

theorem nativeAdjointRealCoordinates_commutator (a b : AdjointModel) :
    nativeAdjointRealCoordinates (actualCommutator SU2Model a b) =
      nativeCrossBracket (nativeAdjointRealCoordinates a) (nativeAdjointRealCoordinates b) := by
  change nativeHilbertRealCoordinates (nativeHilbertEquiv (actualCommutator SU2Model a b)) = _
  rw [nativeHilbert_commutator, SU2HilbertTrace.adjoint_eq_bracketCoordinates]
  funext i
  fin_cases i <;>
    simp [nativeHilbertRealCoordinates, nativeAdjointRealCoordinates,
      nativeCrossBracket, SU2HilbertTrace.bracketCoordinates,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The derivation equations on the three genuine coordinate generators
force the full connection matrix to be skew, including its diagonal. -/
theorem nativeCrossBracket_derivation_matrix_skew
    (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hD : ∀ a b, D (nativeCrossBracket a b) =
      nativeCrossBracket (D a) b + nativeCrossBracket a (D b)) :
    ∀ i j : Fin 3, D (Pi.single j 1) i + D (Pi.single i 1) j = 0 := by
  let e : Fin 3 → Fin 3 → ℝ := fun j => Pi.single j 1
  have h01 : nativeCrossBracket (e 0) (e 1) = (2 : ℝ) • e 2 := by
    funext i
    fin_cases i <;> norm_num [nativeCrossBracket,e,Pi.single_apply]
  have h12 : nativeCrossBracket (e 1) (e 2) = (2 : ℝ) • e 0 := by
    funext i
    fin_cases i <;> norm_num [nativeCrossBracket,e,Pi.single_apply]
  have h20 : nativeCrossBracket (e 2) (e 0) = (2 : ℝ) • e 1 := by
    funext i
    fin_cases i <;> norm_num [nativeCrossBracket,e,Pi.single_apply]
  have hA := hD (e 0) (e 1)
  have hB := hD (e 1) (e 2)
  have hC := hD (e 2) (e 0)
  rw [h01, map_smul] at hA
  rw [h12, map_smul] at hB
  rw [h20, map_smul] at hC
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  have hA2 := congrFun hA 2
  have hB0 := congrFun hB 0
  have hB1 := congrFun hB 1
  have hB2 := congrFun hB 2
  have hC0 := congrFun hC 0
  have hC1 := congrFun hC 1
  have hC2 := congrFun hC 2
  simp only [nativeCrossBracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2
  norm_num [e, Pi.single_apply] at hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [e] at * <;> linarith

/-- Any derivation of the literal bracket preserves its Euclidean pairing. -/
theorem nativeCrossBracket_derivation_skew
    (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hD : ∀ a b, D (nativeCrossBracket a b) =
      nativeCrossBracket (D a) b + nativeCrossBracket a (D b))
    (a b : Fin 3 → ℝ) :
    (∑ i : Fin 3, D a i * b i) + (∑ i : Fin 3, a i * D b i) = 0 := by
  have hskew := nativeCrossBracket_derivation_matrix_skew D hD
  have hexp (x : Fin 3 → ℝ) (i : Fin 3) :
      D x i = ∑ j : Fin 3, x j * D (Pi.single j 1) i := by
    have hx : x = ∑ j : Fin 3, x j • Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hexp a, hexp b, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        a i * (D (Pi.single i 1) j + D (Pi.single j 1) i) * b j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp only [hskew, mul_zero, zero_mul, Finset.sum_const_zero]

/-- The original adjoint Frobenius metric is preserved by every derivation
of its original endomorphism commutator. This is the algebraic metric
compatibility needed for the SAME native induced connection. -/
theorem nativeAdjoint_derivation_skew
    (D : AdjointModel →ₗ[ℝ] AdjointModel)
    (hD : ∀ a b, D (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (D a) b + actualCommutator SU2Model a (D b))
    (a b : AdjointModel) :
    ⟪D a,b⟫_ℝ + ⟪a,D b⟫_ℝ = 0 := by
  let e := nativeAdjointRealCoordinates
  let L := e.toLinearMap.comp (D.comp e.symm.toLinearMap)
  have hL (x y : Fin 3 → ℝ) : L (nativeCrossBracket x y) =
      nativeCrossBracket (L x) y + nativeCrossBracket x (L y) := by
    have hc : nativeCrossBracket x y = e (actualCommutator SU2Model (e.symm x) (e.symm y)) := by
      rw [nativeAdjointRealCoordinates_commutator]
      simp only [e, LinearEquiv.apply_symm_apply]
    change e (D (e.symm (nativeCrossBracket x y))) = _
    rw [hc, e.symm_apply_apply, hD, map_add,
      nativeAdjointRealCoordinates_commutator, nativeAdjointRealCoordinates_commutator]
    simp only [e, L, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
    rfl
  have h := nativeCrossBracket_derivation_skew L hL (e a) (e b)
  have hLapply (R : AdjointModel) : L (e R) = e (D R) := by
    change e (D (e.symm (e R))) = e (D R)
    rw [e.symm_apply_apply]
  rw [hLapply a,hLapply b] at h
  rw [nativeAdjointRealCoordinates_inner, nativeAdjointRealCoordinates_inner]
  exact h

end KnotHolonomy.ContractRevision20261020.NativeAdjointDerivationMetric
