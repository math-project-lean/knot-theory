import KnotHolonomy.ProofExecution20261113.OriginalSmallPerturbationsOfTheFlatCoulombSymbolHaveOneSixthPowerWeakGradientEstimate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
open OriginalSmallPerturbationsOfTheFlatCoulombSymbolHaveOneSixthPowerWeakGradientEstimate
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoordinateReflectionsPreserveTheWeakCoulombEstimateForEverySignOfTheFlatPrincipalPart

set_option backward.isDefEq.respectTransparency false

private theorem diagonal_reflection
    (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4,
      (∀ x, R (R x) = x) ∧
      (∀ j, R (S4StereographicMetric.basis j) = σ j • S4StereographicMetric.basis j) := by
  let T : E4 → E4 := fun x => WithLp.toLp 2 fun j => σ j * x.ofLp j
  have hsq (j : Fin 4) : σ j * σ j = 1 := by
    rw [← pow_two, ← sq_abs, hσ, one_pow]
  have hinv (x : E4) : T (T x) = x := by
    ext j
    change σ j * (σ j * x.ofLp j) = x.ofLp j
    rw [← mul_assoc, hsq, one_mul]
  have hadd (x y : E4) : T (x + y) = T x + T y := by
    ext j
    change σ j * (x.ofLp j + y.ofLp j) = σ j * x.ofLp j + σ j * y.ofLp j
    exact mul_add _ _ _
  have hsmul (c : ℝ) (x : E4) : T (c • x) = c • T x := by
    ext j
    change σ j * (c * x.ofLp j) = c * (σ j * x.ofLp j)
    exact mul_left_comm _ _ _
  have hnorm (x : E4) : ‖T x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro j _
    change ‖σ j * x.ofLp j‖ ^ 2 = ‖x.ofLp j‖ ^ 2
    rw [norm_mul, Real.norm_eq_abs, hσ, one_mul]
  let R : E4 ≃ₗᵢ[ℝ] E4 :=
    { toFun := T
      invFun := T
      left_inv := hinv
      right_inv := hinv
      map_add' := hadd
      map_smul' := hsmul
      norm_map' := hnorm }
  refine ⟨R, hinv, ?_⟩
  intro j
  ext i
  change σ i * (EuclideanSpace.single j (1 : ℝ)) i =
    σ j * (EuclideanSpace.single j (1 : ℝ)) i
  by_cases h : i = j
  · rw [h]
  · simp [h]

-- Only the test function is differentiated. The same coordinate reflection
-- acts on the argument and on the vector supplied to the derivative.
private theorem test_after_reflection
    (R : E4 ≃ₗᵢ[ℝ] E4)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (j : Fin 4) (s : ℝ)
    (hb : R (S4StereographicMetric.basis j) = s • S4StereographicMetric.basis j) :
    ContDiff ℝ ∞ (φ ∘ R) ∧ HasCompactSupport (φ ∘ R) ∧
      ∀ x, derivativeRead (φ ∘ R) j x = s * derivativeRead φ j (R x) := by
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hSmooth : ContDiff ℝ ∞ (φ ∘ R) := hφ.comp L.contDiff
  have hCompact : HasCompactSupport (φ ∘ R) :=
    hc.comp_homeomorph R.toHomeomorph
  refine ⟨hSmooth, hCompact, ?_⟩
  intro x
  have hOuter : HasFDerivAt φ (fderiv ℝ φ (R x)) (R x) :=
    (hφ.differentiable (by simp) (R x)).hasFDerivAt
  have hInner : HasFDerivAt (fun y => R y) L x := L.hasFDerivAt
  have hChain : HasFDerivAt (φ ∘ R) ((fderiv ℝ φ (R x)).comp L) x :=
    hOuter.comp x hInner
  unfold derivativeRead
  rw [hChain.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (R x) (R (S4StereographicMetric.basis j)) = _
  rw [hb, map_smul, smul_eq_mul]

-- A common multiplier on both integrands preserves the minus sign.
private theorem change_pairing
    (R : E4 ≃ₗᵢ[ℝ] E4) (c : ℝ)
    (f g : E4 → ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (heq : (∫ x, f x) = -(∫ x, g x)) :
    Integrable (fun x => c * f (R x)) volume ∧
    Integrable (fun x => c * g (R x)) volume ∧
    (∫ x, c * f (R x)) = -(∫ x, c * g (R x)) := by
  have hp : MeasurePreserving R volume volume := R.measurePreserving
  have he : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hf' : Integrable (f ∘ R) volume :=
    (hp.integrable_comp_emb he).mpr hf
  have hg' : Integrable (g ∘ R) volume :=
    (hp.integrable_comp_emb he).mpr hg
  refine ⟨hf'.const_mul c, hg'.const_mul c, ?_⟩
  calc
    (∫ x, c * f (R x))
        = c * (∫ x, f (R x)) := integral_const_mul _ _
    _ = c * (∫ x, f x) := by rw [hp.integral_comp he f]
    _ = c * (-(∫ x, g x)) := by rw [heq]
    _ = -(c * (∫ x, g x)) := mul_neg _ _
    _ = -(c * (∫ x, g (R x))) := by rw [hp.integral_comp he g]
    _ = -(∫ x, c * g (R x)) := by rw [integral_const_mul]

private theorem weak_equation_after_reflection
    (u d : E4 → ℝ)
    (j : Fin 4)
    (hw : ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => d x * φ x) volume ∧
      Integrable (fun x => u x * derivativeRead φ j x) volume ∧
      (∫ x, d x * φ x) = -(∫ x, u x * derivativeRead φ j x))
    (R : E4 ≃ₗᵢ[ℝ] E4) (hinv : ∀ x, R (R x) = x)
    (s t : ℝ) (hs : |s| = 1)
    (hb : R (S4StereographicMetric.basis j) = s • S4StereographicMetric.basis j)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => s * t * d (R x) * φ x) volume ∧
    Integrable (fun x => t * u (R x) * derivativeRead φ j x) volume ∧
    (∫ x, s * t * d (R x) * φ x) =
      -(∫ x, t * u (R x) * derivativeRead φ j x) := by
  obtain ⟨hSmooth, hCompact, hRead⟩ := test_after_reflection R φ hφ hc j s hb
  let ψ : E4 → ℝ := φ ∘ R
  let f (x : E4) := d x * ψ x
  let g (x : E4) := u x * derivativeRead ψ j x
  obtain ⟨hf, hg, heq⟩ := hw ψ hSmooth hCompact
  have hPair := change_pairing R (s * t) f g hf hg heq
  have hLeft :
      (fun x => s * t * f (R x)) = (fun x => s * t * d (R x) * φ x) := by
    funext x
    change s * t * (d (R x) * φ (R (R x))) = _
    rw [hinv, ← mul_assoc (s * t)]
  have hRight :
      (fun x => s * t * g (R x)) =
        (fun x => t * u (R x) * derivativeRead φ j x) := by
    funext x
    have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    change s * t * (u (R x) * derivativeRead (φ ∘ R) j (R x)) = _
    rw [hRead, hinv]
    calc
      _ = s ^ 2 * (t * u (R x) * derivativeRead φ j x) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [hLeft, hRight] at hPair
  exact hPair

private theorem signed_pullback_memLp
    {p : ℝ≥0∞} {v : E4 → ℝ}
    (hv : MemLp v p volume) (R : E4 ≃ₗᵢ[ℝ] E4)
    (s : ℝ) (hs : |s| = 1) :
    MemLp (fun x => s * v (R x)) p volume ∧
    eLpNorm (fun x => s * v (R x)) p volume = eLpNorm v p volume := by
  have hComp : MemLp (v ∘ R) p volume :=
    hv.comp_measurePreserving R.measurePreserving
  have hMul : MemLp (fun x => s * v (R x)) p volume :=
    hComp.const_mul s
  refine ⟨hMul, ?_⟩
  calc
    _ = eLpNorm (v ∘ R) p volume := by
      apply eLpNorm_congr_norm_ae hMul.aestronglyMeasurable hComp.aestronglyMeasurable
      filter_upwards with x
      change ‖s * v (R x)‖ = ‖v (R x)‖
      rw [norm_mul, Real.norm_eq_abs, hs, one_mul]
    _ = _ := eLpNorm_comp_measurePreserving hv.aestronglyMeasurable R.measurePreserving

theorem the_same_two_constants_apply_to_all_coordinate_signs_in_the_real_weak_coulomb_equations :
  let μ : Measure E4 := volume
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
      (∀ i, MemLp (u i) 4 μ) →
      (∀ j i, MemLp (J j i) 2 μ ∧ MemLp (J j i) 6 μ) →
      (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => J j i x * φ x) μ ∧
        Integrable (fun x => u i x * derivativeRead φ j x) μ ∧
        (∫ x, J j i x * φ x ∂μ) = -(∫ x, u i x * derivativeRead φ j x ∂μ)) →
      ∀ σ : Fin 4 → ℝ, (∀ i, |σ i| = 1) →
      let row := fun (k : Fin 4) (x : E4) =>
        ∑ j : Fin 4, ∑ i : Fin 4, σ j * σ i *
          coulombSymbol (Pi.single j (1 : ℝ)) k i * J j i x
      let N := fun v : E4 → ℝ => (eLpNorm v 6 μ).toReal
      ∀ (B : ℝ), 0 ≤ B →
        (∀ k, N (row k) ≤ B + δ * (∑ j, ∑ i, N (J j i))) →
        ∑ j, ∑ i, N (J j i) ≤ C * B := by
  obtain ⟨δ, C, hδ, hC, hEstimate⟩ :=
    the_exact_weak_coulomb_rows_have_a_uniform_sixth_norm_bound_after_absorbing_the_same_small_gradient
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro u J hu hJ hw σ hσ row N B hB hRow
  obtain ⟨R, hinv, hb⟩ := diagonal_reflection σ hσ
  let U (i : Fin 4) (x : E4) := σ i * u i (R x)
  let D (j i : Fin 4) (x : E4) := σ j * σ i * J j i (R x)
  have hSign (j i : Fin 4) : |σ j * σ i| = 1 := by
    rw [abs_mul, hσ, hσ, one_mul]
  have hU (i : Fin 4) : MemLp (U i) 4 volume :=
    (signed_pullback_memLp (hu i) R (σ i) (hσ i)).1
  have hSquare (j i : Fin 4) : MemLp (D j i) 2 volume :=
    (signed_pullback_memLp (hJ j i).1 R (σ j * σ i) (hSign j i)).1
  have hSix (j i : Fin 4) :
      MemLp (D j i) 6 volume ∧
      eLpNorm (D j i) 6 volume = eLpNorm (J j i) 6 volume :=
    signed_pullback_memLp (hJ j i).2 R (σ j * σ i) (hSign j i)
  have hD (j i : Fin 4) :
      MemLp (D j i) 2 volume ∧ MemLp (D j i) 6 volume :=
    ⟨hSquare j i, (hSix j i).1⟩
  have hWeak (i j : Fin 4) (φ : E4 → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      Integrable (fun x => D j i x * φ x) volume ∧
      Integrable (fun x => U i x * derivativeRead φ j x) volume ∧
      (∫ x, D j i x * φ x) =
        -(∫ x, U i x * derivativeRead φ j x) :=
    weak_equation_after_reflection (u i) (J j i) j (hw i j)
      R hinv (σ j) (σ i) (hσ j) (hb j) φ hφ hc

  -- The total used to absorb the perturbation is unchanged entry by entry.
  have hEntry (j i : Fin 4) : N (D j i) = N (J j i) :=
    congrArg ENNReal.toReal (hSix j i).2
  have hTotal : (∑ j, ∑ i, N (D j i)) = ∑ j, ∑ i, N (J j i) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact hEntry j i

  -- The signed rows are the finite sums supplied by the question, with
  -- no choice of representatives or almost-everywhere derivative involved.
  have hRowLp (k : Fin 4) : MemLp (row k) 6 volume := by
    let component (j i : Fin 4) (x : E4) :=
      σ j * σ i * coulombSymbol (Pi.single j (1 : ℝ)) k i * J j i x
    have hComponent (j i : Fin 4) : MemLp (component j i) 6 volume :=
      (hJ j i).2.const_mul (σ j * σ i * coulombSymbol (Pi.single j 1) k i)
    have hInner (j : Fin 4) :
        MemLp (fun x => ∑ i, component j i x) 6 volume :=
      memLp_finsetSum Finset.univ (f := component j) fun i _ => hComponent j i
    exact memLp_finsetSum Finset.univ
      (f := fun j x => ∑ i, component j i x) fun j _ => hInner j
  have hRowEq (k : Fin 4) : gradientRow D k = row k ∘ R := by
    funext x
    unfold gradientRow
    dsimp only [Function.comp_apply, row]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    change coulombSymbol (Pi.single j 1) k i * (σ j * σ i * J j i (R x)) =
      σ j * σ i * coulombSymbol (Pi.single j 1) k i * J j i (R x)
    ring
  have hRowNorm (k : Fin 4) : N (gradientRow D k) = N (row k) := by
    rw [hRowEq]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (p := 6)
        (hRowLp k).aestronglyMeasurable R.measurePreserving)
  have hBudget (k : Fin 4) :
      N (gradientRow D k) ≤ B + δ * (∑ j, ∑ i, N (D j i)) := by
    calc
      N (gradientRow D k)
          = N (row k) := hRowNorm k
      _ ≤ B + δ * (∑ j, ∑ i, N (J j i)) := hRow k
      _ = B + δ * (∑ j, ∑ i, N (D j i)) := by rw [hTotal]
  calc
    (∑ j, ∑ i, N (J j i)) = ∑ j, ∑ i, N (D j i) := hTotal.symm
    _ ≤ C * B := hEstimate U D hU hD hWeak B hB hBudget

end KnotHolonomy.ProofExecution20261113.OriginalCoordinateReflectionsPreserveTheWeakCoulombEstimateForEverySignOfTheFlatPrincipalPart
