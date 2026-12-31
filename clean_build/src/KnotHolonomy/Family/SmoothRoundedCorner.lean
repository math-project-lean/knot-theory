import KnotHolonomy.Family.SmoothTwistBox
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Explicit smooth rounding of an actual affine corner

The scalar B and the curve q below are the formulas from the closed-family
geometry plan. The two affine collars are exact on whole half-lines. A
proved continuous-linear retraction of two independent directions supplies
an actual source clock, so injectivity and nonzero velocity require no
estimate for the derivative of the smooth transition function.

The construction is generic over finite-dimensional real normed spaces.
Actual signed coordinate axes supply canonical perpendicular examples in
both the plane and three-space. The rounded core stays in its reserved
corner parallelogram, and in an explicit coordinate box for unit axes.
No closed curve or closed Conway-family identification is claimed here.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators

namespace KnotHolonomy.Family.SmoothRoundedCorner

/-- The explicit smooth replacement of |t|, with exact linear collars. -/
def roundingScalar (ρ t : ℝ) : ℝ :=
  t * (2 * Real.smoothTransition ((t + ρ) / (2 * ρ)) - 1)

theorem roundingScalar_smooth (ρ : ℝ) : ContDiff ℝ ∞ (roundingScalar ρ) := by
  unfold roundingScalar
  fun_prop

@[simp] theorem roundingScalar_zero (ρ : ℝ) : roundingScalar ρ 0 = 0 := by
  simp [roundingScalar]

theorem roundingScalar_left {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : t ≤ -ρ) :
    roundingScalar ρ t = -t := by
  have harg : (t + ρ) / (2 * ρ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [roundingScalar, Real.smoothTransition.zero_of_nonpos harg]
  ring

theorem roundingScalar_right {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : ρ ≤ t) :
    roundingScalar ρ t = t := by
  have harg : 1 ≤ (t + ρ) / (2 * ρ) :=
    (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mpr (by linarith)
  rw [roundingScalar, Real.smoothTransition.one_of_one_le harg]
  ring

/-- The bound follows only from 0 <= smoothTransition <= 1. -/
theorem roundingScalar_abs_le (ρ t : ℝ) : |roundingScalar ρ t| ≤ |t| := by
  have h₀ := Real.smoothTransition.nonneg ((t + ρ) / (2 * ρ))
  have h₁ := Real.smoothTransition.le_one ((t + ρ) / (2 * ρ))
  have hfactor : |2 * Real.smoothTransition ((t + ρ) / (2 * ρ)) - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [roundingScalar, abs_mul]
  simpa using mul_le_mul_of_nonneg_left hfactor (abs_nonneg t)

/-- Coefficient of the incoming actual affine direction. -/
def incomingWeight (ρ t : ℝ) : ℝ := (t - roundingScalar ρ t) / 2

/-- Coefficient of the outgoing actual affine direction. -/
def outgoingWeight (ρ t : ℝ) : ℝ := (t + roundingScalar ρ t) / 2

theorem incomingWeight_smooth (ρ : ℝ) : ContDiff ℝ ∞ (incomingWeight ρ) :=
  (contDiff_id.sub (roundingScalar_smooth ρ)).div_const 2

theorem outgoingWeight_smooth (ρ : ℝ) : ContDiff ℝ ∞ (outgoingWeight ρ) :=
  (contDiff_id.add (roundingScalar_smooth ρ)).div_const 2

theorem incomingWeight_left {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : t ≤ -ρ) :
    incomingWeight ρ t = t := by
  rw [incomingWeight, roundingScalar_left hρ ht]
  ring

theorem incomingWeight_right {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : ρ ≤ t) :
    incomingWeight ρ t = 0 := by
  rw [incomingWeight, roundingScalar_right hρ ht]
  ring

/-- The hinge Hρ=(t+Bρ)/2 is exactly zero on the incoming affine collar. -/
theorem outgoingWeight_left {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : t ≤ -ρ) :
    outgoingWeight ρ t = 0 := by
  rw [outgoingWeight, roundingScalar_left hρ ht]
  ring

/-- The hinge Hρ is exactly t on the outgoing affine collar. -/
theorem outgoingWeight_right {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : ρ ≤ t) :
    outgoingWeight ρ t = t := by
  rw [outgoingWeight, roundingScalar_right hρ ht]
  ring
theorem weights_sum (ρ t : ℝ) : incomingWeight ρ t + outgoingWeight ρ t = t := by
  unfold incomingWeight outgoingWeight
  ring

theorem incomingWeight_abs_le (ρ t : ℝ) : |incomingWeight ρ t| ≤ |t| := by
  have hB := roundingScalar_abs_le ρ t
  have hsub : |t - roundingScalar ρ t| ≤ |t| + |roundingScalar ρ t| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le t (-roundingScalar ρ t)
  rw [incomingWeight, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith

theorem outgoingWeight_abs_le (ρ t : ℝ) : |outgoingWeight ρ t| ≤ |t| := by
  have hB := roundingScalar_abs_le ρ t
  have hadd := abs_add_le t (roundingScalar ρ t)
  rw [outgoingWeight, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith

section Corner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual rounding formula at vertex v with incoming direction u and
outgoing direction w. No geometric property is assumed in this definition. -/
def corner (ρ : ℝ) (v u w : E) (t : ℝ) : E :=
  v + (t / 2) • (u + w) + (roundingScalar ρ t / 2) • (w - u)

/-- Rewriting the formula in its actual incoming and outgoing coefficients. -/
theorem corner_eq_weights (ρ : ℝ) (v u w : E) (t : ℝ) :
    corner ρ v u w t = v + incomingWeight ρ t • u + outgoingWeight ρ t • w := by
  unfold corner incomingWeight outgoingWeight
  module

/-- The same actual formula in a form suitable for summing translated polygon hinges. -/
theorem corner_eq_hinge (ρ : ℝ) (v u w : E) (t : ℝ) :
    corner ρ v u w t = v + t • u + outgoingWeight ρ t • (w - u) := by
  unfold corner outgoingWeight
  module
theorem corner_smooth (ρ : ℝ) (v u w : E) : ContDiff ℝ ∞ (corner ρ v u w) := by
  exact (contDiff_const.add ((contDiff_id.div_const 2).smul contDiff_const)).add
    (((roundingScalar_smooth ρ).div_const 2).smul contDiff_const)

@[simp] theorem corner_zero (ρ : ℝ) (v u w : E) : corner ρ v u w 0 = v := by
  simp [corner]

/-- Exact agreement with the whole incoming affine half-line collar. -/
theorem corner_left_collar {ρ : ℝ} (hρ : 0 < ρ) (v u w : E)
    {t : ℝ} (ht : t ≤ -ρ) : corner ρ v u w t = v + t • u := by
  rw [corner_eq_weights]
  simp only [incomingWeight, outgoingWeight, roundingScalar_left hρ ht]
  have hi : (t - -t) / 2 = t := by ring
  have ho : (t + -t) / 2 = 0 := by ring
  rw [hi, ho, zero_smul, add_zero]

/-- Exact agreement with the whole outgoing affine half-line collar. -/
theorem corner_right_collar {ρ : ℝ} (hρ : 0 < ρ) (v u w : E)
    {t : ℝ} (ht : ρ ≤ t) : corner ρ v u w t = v + t • w := by
  rw [corner_eq_weights]
  simp only [incomingWeight, outgoingWeight, roundingScalar_right hρ ht]
  have hi : (t - t) / 2 = 0 := by ring
  have ho : (t + t) / 2 = t := by ring
  rw [hi, ho, zero_smul, add_zero]

/-- The explicit reserved parallelogram centered at the actual vertex. -/
def reservedCornerBox (ρ : ℝ) (v u w : E) : Set E :=
  {p | ∃ a b : ℝ, |a| ≤ ρ ∧ |b| ≤ ρ ∧ p = v + a • u + b • w}

/-- The entire rounded source interval is contained in its reserved box. -/
theorem corner_mem_reservedCornerBox (ρ : ℝ) (v u w : E) {t : ℝ} (ht : |t| ≤ ρ) :
    corner ρ v u w t ∈ reservedCornerBox ρ v u w :=
  ⟨incomingWeight ρ t, outgoingWeight ρ t,
    (incomingWeight_abs_le ρ t).trans ht, (outgoingWeight_abs_le ρ t).trans ht,
    corner_eq_weights ρ v u w t⟩

/-- The actual continuous-linear map of the two direction coefficients. -/
def directionMap (u w : E) : (Fin 2 → ℝ) →L[ℝ] E :=
  (Fintype.linearCombination ℝ ![u, w]).toContinuousLinearMap

@[simp] theorem directionMap_apply (u w : E) (a : Fin 2 → ℝ) :
    directionMap u w a = a 0 • u + a 1 • w := by
  simp [directionMap, Fintype.linearCombination_apply, Fin.sum_univ_two]

theorem directionMap_injective {u w : E} (huw : LinearIndependent ℝ ![u, w]) :
    Injective (directionMap u w) :=
  huw.fintypeLinearCombination_injective

variable [FiniteDimensional ℝ E]

/-- A real continuous-linear retraction is constructed from the proved
injectivity of the two-direction map. -/
def directionRetraction {u w : E} (huw : LinearIndependent ℝ ![u, w]) :
    E →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (directionMap_injective huw)).leftInverse

@[simp] theorem directionRetraction_directionMap {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (a : Fin 2 → ℝ) :
    directionRetraction huw (directionMap u w a) = a :=
  (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (directionMap_injective huw)).leftInverse_leftInverse a

/-- The actual linear source clock; it adds the recovered coefficients. -/
def cornerClock {u w : E} (huw : LinearIndependent ℝ ![u, w]) : E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
    ContinuousLinearMap.proj 1).comp (directionRetraction huw)

@[simp] theorem cornerClock_directionMap {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (a : Fin 2 → ℝ) :
    cornerClock huw (directionMap u w a) = a 0 + a 1 := by
  change directionRetraction huw (directionMap u w a) 0 +
    directionRetraction huw (directionMap u w a) 1 = a 0 + a 1
  rw [directionRetraction_directionMap]

/-- The clock recovers the actual source parameter everywhere on the curve. -/
theorem cornerClock_corner (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (t : ℝ) :
    cornerClock huw (corner ρ v u w t - v) = t := by
  have he : corner ρ v u w t - v =
      directionMap u w ![incomingWeight ρ t, outgoingWeight ρ t] := by
    rw [corner_eq_weights, directionMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  rw [he, cornerClock_directionMap]
  exact weights_sum ρ t

/-- Actual continuous affine left inverse, proving global topological embedding. -/
theorem corner_leftInverse (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) :
    LeftInverse (fun p : E => cornerClock huw (p - v)) (corner ρ v u w) :=
  cornerClock_corner ρ v huw

theorem corner_injective (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) : Injective (corner ρ v u w) :=
  (corner_leftInverse ρ v huw).injective

theorem corner_isEmbedding (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) : IsEmbedding (corner ρ v u w) :=
  (corner_leftInverse ρ v huw).isEmbedding
    ((cornerClock huw).continuous.comp (continuous_id.sub continuous_const))
    (corner_smooth ρ v u w).continuous

/-- The ordinary derivative has clock component exactly one. -/
theorem cornerClock_deriv (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (t : ℝ) :
    cornerClock huw (deriv (corner ρ v u w) t) = 1 := by
  have hd := ((corner_smooth ρ v u w).differentiable (by simp) t).hasDerivAt
  have hc := (cornerClock huw).hasFDerivAt.comp_hasDerivAt t (hd.sub_const v)
  have hi : HasDerivAt (fun s => cornerClock huw (corner ρ v u w s - v)) 1 t := by
    convert hasDerivAt_id t using 1
    funext s
    exact cornerClock_corner ρ v huw s
  exact hc.unique hi

theorem corner_deriv_ne_zero (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (t : ℝ) : deriv (corner ρ v u w) t ≠ 0 := by
  intro hz
  have hc := cornerClock_deriv ρ v huw t
  rw [hz, map_zero] at hc
  exact zero_ne_one hc

/-- The actual Frechet derivative is injective at every source parameter. -/
theorem corner_fderiv_injective (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (t : ℝ) :
    Injective (fderiv ℝ (corner ρ v u w) t) := by
  intro a b hab
  have hd := ((corner_smooth ρ v u w).differentiable (by simp) t).hasDerivAt
  rw [hd.hasFDerivAt.fderiv] at hab
  have hc := congrArg (cornerClock huw) hab
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, map_smul,
    cornerClock_deriv ρ v huw t, smul_eq_mul, mul_one] using hc

/-- Genuine immersion normal forms follow from the proved Frechet differential. -/
theorem corner_isImmersion (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (corner ρ v u w) := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro t
  exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
    (corner_smooth ρ v u w) t (corner_fderiv_injective ρ v huw t)

/-- The explicit corner bundled as an actual smooth embedding of the real line. -/
def cornerEmbedding (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ℝ E :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (corner ρ v u w)
    ⟨corner_isImmersion ρ v huw, corner_isEmbedding ρ v huw⟩

@[simp] theorem cornerEmbedding_apply (ρ : ℝ) (v : E) {u w : E}
    (huw : LinearIndependent ℝ ![u, w]) (t : ℝ) :
    cornerEmbedding ρ v huw t = corner ρ v u w t := rfl

end Corner

/-- Actual canonical coordinate unit vectors, in the plane or three-space. -/
def axis {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- Distinct actual coordinate axes are perpendicular for the Euclidean dot product. -/
theorem axis_perpendicular {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (∑ k : Fin n, axis i k * axis j k) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · subst k
    simp [axis, hij]
  · simp [axis, Pi.single_apply, hk]

/-- Signed coordinate axes remain perpendicular for the actual Euclidean dot product. -/
theorem signedAxes_perpendicular {n : ℕ} (i j : Fin n) (hij : i ≠ j) (σ τ : ℝ) :
    (∑ k : Fin n, (σ • axis i) k * (τ • axis j) k) = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    _ = (σ * τ) * ∑ k : Fin n, axis i k * axis j k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by rw [axis_perpendicular i j hij, mul_zero]
/-- Any signed pair of distinct actual coordinate axes is linearly independent. -/
theorem signedAxes_linearIndependent {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (σ τ : ℝ) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    LinearIndependent ℝ ![σ • axis i, τ • axis j] := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  intro a b hab
  have h₀ : a 0 * σ = b 0 * σ := by
    have hc := congrFun hab i
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_two, axis,
      Pi.single_apply, hij, Ne.symm hij] using hc
  have h₁ : a 1 * τ = b 1 * τ := by
    have hc := congrFun hab j
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_two, axis,
      Pi.single_apply, hij, Ne.symm hij] using hc
  ext k
  fin_cases k
  · exact mul_right_cancel₀ hσ h₀
  · exact mul_right_cancel₀ hτ h₁

theorem planarAxes_linearIndependent :
    LinearIndependent ℝ ![(axis (0 : Fin 2)), axis (1 : Fin 2)] := by
  simpa using signedAxes_linearIndependent (0 : Fin 2) 1 (by decide)
    1 1 (by norm_num) (by norm_num)

theorem spatialAxes_linearIndependent :
    LinearIndependent ℝ ![(axis (0 : Fin 3)), axis (1 : Fin 3)] := by
  simpa using signedAxes_linearIndependent (0 : Fin 3) 1 (by decide)
    1 1 (by norm_num) (by norm_num)

/-- Actual signed perpendicular coordinate corner. -/
def canonicalCorner {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ)
    (i j : Fin n) (σ τ : ℝ) : ℝ → (Fin n → ℝ) :=
  corner ρ v (σ • axis i) (τ • axis j)

/-- The explicit canonical corner is a proved actual smooth embedding. -/
def canonicalCornerEmbedding {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (σ τ : ℝ) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ℝ (Fin n → ℝ) :=
  cornerEmbedding ρ v (signedAxes_linearIndependent i j hij σ τ hσ hτ)

/-- All coordinates outside the two corner axes are exactly unchanged. -/
theorem canonicalCorner_coordinate_eq {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ)
    (i j k : Fin n) (σ τ t : ℝ) (hki : k ≠ i) (hkj : k ≠ j) :
    canonicalCorner ρ v i j σ τ t k = v k := by
  rw [canonicalCorner, corner_eq_weights]
  simp [axis, hki, hkj]

/-- A unit coordinate corner's rounded core stays in the actual reserved
closed coordinate box, centered at its vertex with half-width ρ. -/
theorem canonicalCorner_mem_Icc {n : ℕ} (ρ : ℝ) (v : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (σ τ : ℝ) (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1)
    {t : ℝ} (ht : |t| ≤ ρ) :
    canonicalCorner ρ v i j σ τ t ∈ Icc (fun k => v k - ρ) (fun k => v k + ρ) := by
  have hρ : 0 ≤ ρ := (abs_nonneg t).trans ht
  have ha : |incomingWeight ρ t * σ| ≤ ρ := by
    rw [abs_mul]
    calc
      _ ≤ ρ * 1 := mul_le_mul ((incomingWeight_abs_le ρ t).trans ht) hσ
        (abs_nonneg σ) hρ
      _ = ρ := mul_one _
  have hb : |outgoingWeight ρ t * τ| ≤ ρ := by
    rw [abs_mul]
    calc
      _ ≤ ρ * 1 := mul_le_mul ((outgoingWeight_abs_le ρ t).trans ht) hτ
        (abs_nonneg τ) hρ
      _ = ρ := mul_one _
  have hcoords : ∀ k, |canonicalCorner ρ v i j σ τ t k - v k| ≤ ρ := by
    intro k
    by_cases hki : k = i
    · subst k
      simpa [canonicalCorner, corner_eq_weights, axis, Pi.single_apply,
        hij, Ne.symm hij] using ha
    · by_cases hkj : k = j
      · subst k
        simpa [canonicalCorner, corner_eq_weights, axis, Pi.single_apply,
          hij, Ne.symm hij] using hb
      · rw [canonicalCorner_coordinate_eq ρ v i j k σ τ t hki hkj]
        simpa using hρ
  constructor
  · intro k
    have hk := (abs_le.mp (hcoords k)).1
    change v k - ρ ≤ canonicalCorner ρ v i j σ τ t k
    linarith
  · intro k
    have hk := (abs_le.mp (hcoords k)).2
    change canonicalCorner ρ v i j σ τ t k ≤ v k + ρ
    linarith

end KnotHolonomy.Family.SmoothRoundedCorner


