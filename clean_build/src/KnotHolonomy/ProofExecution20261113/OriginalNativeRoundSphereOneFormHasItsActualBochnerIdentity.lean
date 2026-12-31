import KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure

noncomputable section
open Set MeasureTheory Matrix Filter Metric
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame3 frame4)
open scoped BigOperators InnerProductSpace ContDiff ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity

open private leftConjugate from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
open private sphere_lie_integral_zero from
  KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
open private tangent_frame from
  KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature

def quaternionGenerator : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0,-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0],
    !![0,0,-1,0;0,0,0,-1;1,0,0,0;0,1,0,0],
    !![0,0,0,-1;0,0,1,0;0,-1,0,0;1,0,0,0]]

/-- The actual positive left-translated tangent fields, before restricting to the unit sphere. -/
def X (i : Fin 3) : E4 →L[ℝ] E4 :=
  (Matrix.toEuclideanLin (quaternionGenerator i)).toContinuousLinearMap

def epsAct {Y : Type*} [Zero Y] [Neg Y] (v : Fin 3 → Y) : Fin 3 → Fin 3 → Y :=
  ![![0,v 2,-v 1],![-v 2,0,v 0],![v 1,-v 0,0]]

private theorem X_coord (i : Fin 3) (x : E4) (j : Fin 4) :
    (X i x) j = ∑ k : Fin 4, quaternionGenerator i j k * x k := by
  change (Matrix.toEuclideanLin (quaternionGenerator i) x) j = _
  rfl

private theorem X_ofLp_coord (i : Fin 3) (x : E4) (j : Fin 4) :
    (X i x).ofLp j = ∑ k : Fin 4, quaternionGenerator i j k * x k :=
  X_coord i x j

theorem the_same_native_X_is_its_actual_positive_frame (p : S3) (i : Fin 3) :
    X i p = frame3 p i := by
  apply WithLp.ofLp_injective 2
  funext j
  change (X i (p : E4)) j = (frame3 p i) j
  rw [X_coord]
  fin_cases i <;> fin_cases j <;>
    norm_num [quaternionGenerator, frame3, frame4, leftConjugate, Fin.sum_univ_four]

private theorem X_product (i j : Fin 3) (x : E4) :
    X j (X i x) =
      (-(if i = j then 1 else 0) : ℝ) • x + epsAct (fun k => X k x) i j := by
  apply WithLp.ofLp_injective 2
  funext a
  change (X j (X i x)) a =
    (((-(if i = j then 1 else 0) : ℝ) • x + epsAct (fun k => X k x) i j) : E4) a
  rw [X_coord]
  simp_rw [X_coord]
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [quaternionGenerator, epsAct, X_ofLp_coord, Fin.sum_univ_four, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]

private theorem eps_skew {Y : Type*} [AddGroup Y] (v : Fin 3 → Y) (i j : Fin 3) :
    epsAct v j i = -epsAct v i j := by
  fin_cases i <;> fin_cases j <;> simp [epsAct]

private theorem map_eps {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (L : Y →ₗ[ℝ] Z)
    (v : Fin 3 → Y) (i j : Fin 3) :
    L (epsAct v i j) = epsAct (fun k => L (v k)) i j := by
  fin_cases i <;> fin_cases j <;> simp [epsAct]

theorem the_same_native_frame_has_its_actual_lie_bracket (i j : Fin 3) (x : E4) :
    X j (X i x) - X i (X j x) = (2 : ℝ) • epsAct (fun k => X k x) i j := by
  rw [X_product i j, X_product j i, eps_skew (fun k => X k x) i j]
  have h : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [hij, Ne.symm hij, ite_false]
  rw [h, two_smul]
  abel

/-- The projected ambient derivative is the round Levi-Civita derivative on the sphere. -/
def roundProjection (p : S3) (w : E4) : E4 := w - ⟪w, (p : E4)⟫_ℝ • (p : E4)

theorem the_same_native_frame_has_its_actual_round_connection (p : S3) (i j : Fin 3) :
    roundProjection p (X j (X i p)) = epsAct (fun k => X k p) i j := by
  have hUnit : ‖(p : E4)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hTan (k : Fin 3) : ⟪X k p, (p : E4)⟫_ℝ = 0 := by
    rw [the_same_native_X_is_its_actual_positive_frame p k]
    exact tangent_frame p k
  have hTangential : ⟪epsAct (fun k => X k p) i j, (p : E4)⟫_ℝ = 0 := by
    fin_cases i <;> fin_cases j <;> simp [epsAct, hTan]
  unfold roundProjection
  rw [X_product i j, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hUnit]
  simp only [one_pow, mul_one, hTangential, add_zero]
  abel

def Xd {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 3) (f : E4 → Y) (x : E4) : Y :=
  fderiv ℝ f x (X i x)

private theorem Xd_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 3) {f : E4 → Y} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Xd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (X i).contDiff

private theorem Xd_twice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i j : Fin 3) {f : E4 → Y} (hf : ContDiff ℝ ∞ f) (x : E4) :
    Xd i (Xd j f) x = fderiv ℝ (fderiv ℝ f) x (X i x) (X j x) +
      fderiv ℝ f x (X j (X i x)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ f y (X j y)) x (X i x) = _
  rw [fderiv_clm_apply hdf (X j).differentiableAt]
  simp [add_comm]

theorem the_same_native_directional_reads_have_their_actual_commutator
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i j : Fin 3) {f : E4 → Y} (hf : ContDiff ℝ ∞ f) (x : E4) :
    Xd i (Xd j f) x - Xd j (Xd i f) x = (2 : ℝ) • epsAct (fun k => Xd k f x) i j := by
  rw [Xd_twice i j hf x, Xd_twice j i hf x,
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (X i x) (X j x)]
  calc
    _ = fderiv ℝ f x (X j (X i x) - X i (X j x)) := by rw [map_sub]; abel
    _ = _ := by
      rw [the_same_native_frame_has_its_actual_lie_bracket, map_smul]
      congr 1
      exact map_eps (fderiv ℝ f x).toLinearMap (fun k => X k x) i j

private abbrev e := S4StereographicMetric.basis

private def plane (i j : Fin 4) (x : E4) : E4 := x i • e j - x j • e i

private theorem plane0 (x : E4) : X 0 x = plane 0 1 x - plane 2 3 x := by
  apply WithLp.ofLp_injective 2
  funext a
  change (X 0 x) a = _
  rw [X_coord]
  fin_cases a <;> norm_num [quaternionGenerator, plane, e, S4StereographicMetric.basis,
    Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private theorem plane1 (x : E4) : X 1 x = plane 0 2 x + plane 1 3 x := by
  apply WithLp.ofLp_injective 2
  funext a
  change (X 1 x) a = _
  rw [X_coord]
  fin_cases a <;> norm_num [quaternionGenerator, plane, e, S4StereographicMetric.basis,
    Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

private theorem plane2 (x : E4) : X 2 x = plane 0 3 x - plane 1 2 x := by
  apply WithLp.ofLp_injective 2
  funext a
  change (X 2 x) a = _
  rw [X_coord]
  fin_cases a <;> norm_num [quaternionGenerator, plane, e, S4StereographicMetric.basis,
    Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

local instance : CompactSpace S3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)

private theorem native_integrable {f : S3 → ℝ} (hc : Continuous f) :
    Integrable f sphereSurfaceMeasure :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem Xd_integral_zero (i : Fin 3) {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ p : S3, Xd i f p ∂sphereSurfaceMeasure) = 0 := by
  let L (i j : Fin 4) (p : S3) := fderiv ℝ f (p : E4) (plane i j p)
  have hL (i j : Fin 4) : Continuous (L i j) := by
    have hd : Continuous (fun p : S3 => fderiv ℝ f (p : E4)) :=
      (hf.fderiv_right (m := ∞) (by simp)).continuous.comp continuous_subtype_val
    have hCoord (k : Fin 4) : Continuous (fun p : S3 => (p : E4) k) :=
      (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
    exact hd.clm_apply (((hCoord i).smul continuous_const).sub ((hCoord j).smul continuous_const))
  have hZ (i j : Fin 4) (hij : i ≠ j) : (∫ p : S3, L i j p ∂sphereSurfaceMeasure) = 0 := by
    have h := sphere_lie_integral_zero hij (0 : E4) 1 (by norm_num) f hf
    simpa [L, plane, map_sub, map_smul, smul_eq_mul, e, S4StereographicMetric.basis] using h
  have hi (i j : Fin 4) := native_integrable (hL i j)
  fin_cases i
  · change (∫ p : S3, Xd 0 f p ∂sphereSurfaceMeasure) = 0
    have h : (fun p : S3 => Xd 0 f p) = fun p => L 0 1 p - L 2 3 p := by
      funext p
      simp [Xd, plane0, L, map_sub]
    rw [h, integral_sub (hi 0 1) (hi 2 3), hZ 0 1 (by decide), hZ 2 3 (by decide), sub_zero]
  · change (∫ p : S3, Xd 1 f p ∂sphereSurfaceMeasure) = 0
    have h : (fun p : S3 => Xd 1 f p) = fun p => L 0 2 p + L 1 3 p := by
      funext p
      simp [Xd, plane1, L, map_add]
    rw [h, integral_add (hi 0 2) (hi 1 3), hZ 0 2 (by decide), hZ 1 3 (by decide), zero_add]
  · change (∫ p : S3, Xd 2 f p ∂sphereSurfaceMeasure) = 0
    have h : (fun p : S3 => Xd 2 f p) = fun p => L 0 3 p - L 1 2 p := by
      funext p
      simp [Xd, plane2, L, map_sub]
    rw [h, integral_sub (hi 0 3) (hi 1 2), hZ 0 3 (by decide), hZ 1 2 (by decide), sub_zero]

theorem the_same_native_Xi_has_actual_integration_by_parts
    (i : Fin 3) {f g : E4 → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ p : S3, ⟪Xd i f p, g p⟫_ℝ ∂sphereSurfaceMeasure) =
      -(∫ p : S3, ⟪f p, Xd i g p⟫_ℝ ∂sphereSurfaceMeasure) := by
  have hzero := Xd_integral_zero i (hf.inner ℝ hg)
  have hP (x : E4) :
      Xd i (fun y => ⟪f y, g y⟫_ℝ) x = ⟪f x, Xd i g x⟫_ℝ + ⟪Xd i f x, g x⟫_ℝ :=
    fderiv_inner_apply ℝ (hf.differentiable (by simp) x) (hg.differentiable (by simp) x) (X i x)
  have h₁ : Integrable (fun p : S3 => ⟪f p, Xd i g p⟫_ℝ) sphereSurfaceMeasure :=
    native_integrable (((hf.inner ℝ (Xd_smooth i hg)).continuous).comp continuous_subtype_val)
  have h₂ : Integrable (fun p : S3 => ⟪Xd i f p, g p⟫_ℝ) sphereSurfaceMeasure :=
    native_integrable ((((Xd_smooth i hf).inner ℝ hg).continuous).comp continuous_subtype_val)
  simp_rw [hP] at hzero
  rw [integral_add h₁ h₂] at hzero
  linarith
private def I (f g : E4 → V) : ℝ :=
  ∫ p : S3, ⟪f p, g p⟫_ℝ ∂sphereSurfaceMeasure

private theorem I_integrable {f g : E4 → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Integrable (fun p : S3 => ⟪f p, g p⟫_ℝ) sphereSurfaceMeasure :=
  native_integrable ((hf.inner ℝ hg).continuous.comp continuous_subtype_val)

private theorem I_comm (f g : E4 → V) : I f g = I g f := by
  unfold I
  congr 1
  funext p
  exact real_inner_comm (g p) (f p)

private theorem I_sub {f g h : E4 → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : I f (g - h) = I f g - I f h := by
  unfold I
  simp only [Pi.sub_apply, inner_sub_right]
  exact integral_sub (I_integrable hf hg) (I_integrable hf hh)

private theorem I_two (f g : E4 → V) : I f ((2 : ℝ) • g) = 2 * I f g := by
  unfold I
  calc
    _ = ∫ p : S3, 2 * ⟪f p, g p⟫_ℝ ∂sphereSurfaceMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => real_inner_smul_right (f p) (g p) (2 : ℝ))
    _ = _ := integral_const_mul 2 _

private theorem I_parts (i : Fin 3) {f g : E4 → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    I (Xd i f) g = -I f (Xd i g) :=
  the_same_native_Xi_has_actual_integration_by_parts i hf hg

private theorem cyclic_cross (i j k : Fin 3) {f g : E4 → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hOrient : ∀ x, epsAct (fun l => Xd l g x) i j = Xd k g x) :
    I (Xd i f) (Xd j g) - I (Xd i g) (Xd j f) =
      I (Xd k f) g - I (Xd k g) f := by
  have hc : Xd i (Xd j g) - Xd j (Xd i g) = (2 : ℝ) • Xd k g := by
    funext x
    simpa only [Pi.sub_apply, Pi.smul_apply, hOrient] using
      the_same_native_directional_reads_have_their_actual_commutator i j hg x
  rw [I_parts i hf (Xd_smooth j hg), I_comm (Xd i g) (Xd j f),
    I_parts j hf (Xd_smooth i hg), I_parts k hf hg, I_comm (Xd k g) f]
  have h := I_sub hf (Xd_smooth i (Xd_smooth j hg)) (Xd_smooth j (Xd_smooth i hg))
  rw [hc, I_two] at h
  linarith

/-- A smooth representative of a one-form on the given unit sphere, in its actual
left-translated positive quaternion coframe, with values in the original real inner-product space. -/
abbrev OneFormCoefficients := Fin 3 → E4 → V

/-- Covariant derivative coefficients in the actual round frame. -/
def nabla (b : OneFormCoefficients) (x : E4) (i j : Fin 3) : V :=
  Xd i (b j) x - epsAct (fun k => b k x) i j

/-- Exterior derivative coefficients in the oriented pairs (01),(12),(20). -/
def exterior (b : OneFormCoefficients) (x : E4) : Fin 3 → V :=
  ![Xd 0 (b 1) x - Xd 1 (b 0) x - (2 : ℝ) • b 2 x,
    Xd 1 (b 2) x - Xd 2 (b 1) x - (2 : ℝ) • b 0 x,
    Xd 2 (b 0) x - Xd 0 (b 2) x - (2 : ℝ) • b 1 x]

/-- Negative round trace of the covariant derivative. -/
def codifferential (b : OneFormCoefficients) (x : E4) : V :=
  -(Xd 0 (b 0) x + Xd 1 (b 1) x + Xd 2 (b 2) x)

theorem the_same_native_exterior_is_the_alternation
    (b : OneFormCoefficients) (x : E4) :
    exterior b x = ![nabla b x 0 1 - nabla b x 1 0,
      nabla b x 1 2 - nabla b x 2 1, nabla b x 2 0 - nabla b x 0 2] := by
  funext p
  fin_cases p <;> simp [exterior, nabla, epsAct, two_smul] <;> abel

theorem the_same_native_codifferential_is_the_negative_round_trace
    (b : OneFormCoefficients) (x : E4) :
    codifferential b x = -(∑ i : Fin 3, nabla b x i i) := by
  simp [codifferential, nabla, epsAct, Fin.sum_univ_three]

private def q {Y : Type*} [Norm Y] (v : Y) : ℝ := ‖v‖ ^ 2

private def q3 (f : Fin 3 → V) : ℝ := q (f 0) + q (f 1) + q (f 2)

private def cyclicDensity (b : OneFormCoefficients) (i j k : Fin 3) (x : E4) : ℝ :=
  ⟪Xd i (b i) x, Xd j (b j) x⟫_ℝ - ⟪Xd i (b j) x, Xd j (b i) x⟫_ℝ
    - ⟪Xd i (b j) x, b k x⟫_ℝ + ⟪Xd j (b i) x, b k x⟫_ℝ

private theorem cyclicDensity_integral_zero (b : OneFormCoefficients)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (i j k : Fin 3)
    (h : ∀ x, epsAct (fun l => Xd l (b j) x) i j = Xd k (b j) x) :
    (∫ p : S3, cyclicDensity b i j k p ∂sphereSurfaceMeasure) =
      I (Xd k (b i)) (b j) - I (Xd k (b j)) (b i) -
        I (Xd i (b j)) (b k) + I (Xd j (b i)) (b k) := by
  have h₁ := I_integrable (Xd_smooth i (hb i)) (Xd_smooth j (hb j))
  have h₂ := I_integrable (Xd_smooth i (hb j)) (Xd_smooth j (hb i))
  have h₃ := I_integrable (Xd_smooth i (hb j)) (hb k)
  have h₄ := I_integrable (Xd_smooth j (hb i)) (hb k)
  change (∫ p : S3, ((_ - _) - _) + _ ∂sphereSurfaceMeasure) = _
  have ha := integral_add ((h₁.sub h₂).sub h₃) h₄
  have hs := integral_sub (h₁.sub h₂) h₃
  simp only [Pi.sub_apply] at ha hs
  rw [ha, hs, integral_sub h₁ h₂]
  change I (Xd i (b i)) (Xd j (b j)) - I (Xd i (b j)) (Xd j (b i)) -
    I (Xd i (b j)) (b k) + I (Xd j (b i)) (b k) = _
  rw [cyclic_cross i j k (hb i) (hb j) h]

private theorem cyclicDensity_integrable (b : OneFormCoefficients)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (i j k : Fin 3) :
    Integrable (fun p : S3 => cyclicDensity b i j k p) sphereSurfaceMeasure :=
  (((I_integrable (Xd_smooth i (hb i)) (Xd_smooth j (hb j))).sub
    (I_integrable (Xd_smooth i (hb j)) (Xd_smooth j (hb i)))).sub
    (I_integrable (Xd_smooth i (hb j)) (hb k))).add
    (I_integrable (Xd_smooth j (hb i)) (hb k))

private theorem pair_square {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (u v w : Y) :
    q (u - v - (2 : ℝ) • w) =
      q (u - w) + q (v + w) + 2 * q w -
        2 * ⟪u, v⟫_ℝ - 2 * ⟪u, w⟫_ℝ + 2 * ⟪v, w⟫_ℝ := by
  simp only [q, norm_sub_sq_real, norm_add_sq_real, inner_sub_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem diagonal_square {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (u v w : Y) :
    q (-(u + v + w)) = q u + q v + q w +
      2 * (⟪u, v⟫_ℝ + ⟪v, w⟫_ℝ + ⟪w, u⟫_ℝ) := by
  rw [real_inner_comm u w]
  simp only [q, norm_neg, norm_add_sq_real, inner_add_left]
  ring

/-- The actual squared exterior-derivative density, in the unit oriented 2-form coframe. -/
def exteriorNormSq (b : OneFormCoefficients) (x : E4) : ℝ := q3 (exterior b x)

/-- The squared norm of the actual round codifferential. -/
def codifferentialNormSq (b : OneFormCoefficients) (x : E4) : ℝ := q (codifferential b x)

/-- The Hilbert-Schmidt squared norm of the actual round covariant derivative. -/
def nablaNormSq (b : OneFormCoefficients) (x : E4) : ℝ :=
  q3 (nabla b x 0) + q3 (nabla b x 1) + q3 (nabla b x 2)

/-- The squared norm in the actual positive orthonormal quaternion coframe. -/
def oneFormNormSq (b : OneFormCoefficients) (x : E4) : ℝ := q3 (fun i => b i x)

private theorem pointwise_bochner (b : OneFormCoefficients) (x : E4) :
    exteriorNormSq b x + codifferentialNormSq b x =
      nablaNormSq b x + 2 * oneFormNormSq b x +
        2 * (cyclicDensity b 0 1 2 x + cyclicDensity b 1 2 0 x + cyclicDensity b 2 0 1 x) := by
  simp only [exteriorNormSq, codifferentialNormSq, nablaNormSq, oneFormNormSq,
    q3, exterior, codifferential, nabla, epsAct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero, sub_neg_eq_add, cyclicDensity]
  rw [pair_square, pair_square, pair_square, diagonal_square]
  ring

private theorem q_continuous : Continuous (q : V → ℝ) :=
  continuous_norm.pow 2

private theorem q3_continuous {Z : Type*} [TopologicalSpace Z] {f : Fin 3 → Z → V}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => q3 (fun i => f i x)) :=
  ((q_continuous.comp (hf 0)).add (q_continuous.comp (hf 1))).add (q_continuous.comp (hf 2))

private theorem nabla_continuous (b : OneFormCoefficients) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (i j : Fin 3) : Continuous (fun x => nabla b x i j) := by
  apply (Xd_smooth i (hb j)).continuous.sub
  fin_cases i <;> fin_cases j <;> first
    | exact continuous_const
    | exact (hb _).continuous
    | exact (hb _).continuous.neg

private theorem exterior_continuous (b : OneFormCoefficients) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (i : Fin 3) : Continuous (fun x => exterior b x i) := by
  have hc (j : Fin 3) : Continuous (fun x : E4 => (2 : ℝ) • b j x) :=
    (continuous_const (y := (2 : ℝ))).smul (hb j).continuous
  fin_cases i
  · exact ((Xd_smooth 0 (hb 1)).continuous.sub (Xd_smooth 1 (hb 0)).continuous).sub (hc 2)
  · exact ((Xd_smooth 1 (hb 2)).continuous.sub (Xd_smooth 2 (hb 1)).continuous).sub (hc 0)
  · exact ((Xd_smooth 2 (hb 0)).continuous.sub (Xd_smooth 0 (hb 2)).continuous).sub (hc 1)

private theorem codifferential_continuous (b : OneFormCoefficients)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) : Continuous (codifferential b) :=
  (((Xd_smooth 0 (hb 0)).continuous.add (Xd_smooth 1 (hb 1)).continuous).add
    (Xd_smooth 2 (hb 2)).continuous).neg

/-- Bochner identity on the original unit S³ and its original NativeMeasure, using the
actual positively oriented quaternion coframe, its round connection, and its exact native integration by parts. -/
private theorem ambient_native_smooth_one_form_bochner
    (b : OneFormCoefficients) (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    (∫ p : S3, exteriorNormSq b p ∂sphereSurfaceMeasure) +
      (∫ p : S3, codifferentialNormSq b p ∂sphereSurfaceMeasure) =
    (∫ p : S3, nablaNormSq b p ∂sphereSurfaceMeasure) +
      2 * (∫ p : S3, oneFormNormSq b p ∂sphereSurfaceMeasure) := by
  have hd := native_integrable ((q3_continuous (exterior_continuous b hb)).comp continuous_subtype_val)
  have hδ := native_integrable ((q_continuous.comp (codifferential_continuous b hb)).comp continuous_subtype_val)
  have hn0 := q3_continuous (nabla_continuous b hb 0)
  have hn1 := q3_continuous (nabla_continuous b hb 1)
  have hn2 := q3_continuous (nabla_continuous b hb 2)
  have hn : Integrable (fun p : S3 => nablaNormSq b p) sphereSurfaceMeasure :=
    native_integrable (((hn0.add hn1).add hn2).comp continuous_subtype_val)
  have hbI : Integrable (fun p : S3 => oneFormNormSq b p) sphereSurfaceMeasure :=
    native_integrable ((q3_continuous (fun i => (hb i).continuous)).comp continuous_subtype_val)
  have h₀ := cyclicDensity_integrable b hb 0 1 2
  have h₁ := cyclicDensity_integrable b hb 1 2 0
  have h₂ := cyclicDensity_integrable b hb 2 0 1
  have hcyc : (∫ p : S3, cyclicDensity b 0 1 2 p + cyclicDensity b 1 2 0 p +
      cyclicDensity b 2 0 1 p ∂sphereSurfaceMeasure) = 0 := by
    have ha := integral_add (h₀.add h₁) h₂
    simp only [Pi.add_apply] at ha
    rw [ha, integral_add h₀ h₁,
      cyclicDensity_integral_zero b hb 0 1 2 (by intro x; rfl),
      cyclicDensity_integral_zero b hb 1 2 0 (by intro x; rfl),
      cyclicDensity_integral_zero b hb 2 0 1 (by intro x; rfl)]
    ring
  calc
    _ = ∫ p : S3, exteriorNormSq b p + codifferentialNormSq b p ∂sphereSurfaceMeasure :=
      (integral_add hd hδ).symm
    _ = _ := by
      simp_rw [pointwise_bochner]
      have ha := integral_add (hn.add (hbI.const_mul 2)) (((h₀.add h₁).add h₂).const_mul 2)
      simp only [Pi.add_apply] at ha
      rw [ha, integral_add hn (hbI.const_mul 2), integral_const_mul, integral_const_mul,
        hcyc, mul_zero, add_zero]



open scoped Manifold
open KnotHolonomy.Dots.Development.SphereIntegration
  (radialDirection radialDirection_coe_of_ne_zero radialDirection_pos_smul)
open private frame_norm from
  KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
open private existsRadialCutoff from
  KnotHolonomy.ProofExecution20261113.OriginalExactChernSimonsFluxHasItsActualGlobalClosedShell

private theorem native_unit_norm (p : S3) : ‖(p : E4)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.property

private theorem native_X_unit (p : S3) (i : Fin 3) : ‖X i p‖ = 1 := by
  rw [the_same_native_X_is_its_actual_positive_frame p i]
  exact frame_norm p i.succ

private theorem native_X_orthogonal (p : S3) (i : Fin 3) : ⟪(p : E4), X i p⟫_ℝ = 0 := by
  rw [real_inner_comm, the_same_native_X_is_its_actual_positive_frame p i]
  exact tangent_frame p i

private def sphereCurveAmbient (p : S3) (i : Fin 3) (t : ℝ) : E4 :=
  Real.cos t • (p : E4) + Real.sin t • X i p

/-- The exact original frame vector is the velocity of this unit-sphere great circle. -/
def sphereTangentCurve (p : S3) (i : Fin 3) (t : ℝ) : S3 :=
  ⟨sphereCurveAmbient p i t, by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right]
    have h : ‖sphereCurveAmbient p i t‖ ^ 2 = 1 := by
      simp only [sphereCurveAmbient, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        native_X_orthogonal, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        native_unit_norm, native_X_unit, mul_one, sq_abs]
      exact Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg (sphereCurveAmbient p i t)]⟩

private theorem sphereCurveAmbient_zero (p : S3) (i : Fin 3) : sphereCurveAmbient p i 0 = p := by
  simp [sphereCurveAmbient]

private theorem sphereCurveAmbient_deriv (p : S3) (i : Fin 3) :
    HasDerivAt (sphereCurveAmbient p i) (X i p) 0 := by
  have hc : HasDerivAt (fun t : ℝ => Real.cos t • (p : E4)) (0 : E4) 0 := by
    simpa only [Real.sin_zero, neg_zero, zero_smul] using
      (Real.hasDerivAt_cos (0 : ℝ)).smul_const (p : E4)
  have hs : HasDerivAt (fun t : ℝ => Real.sin t • X i p) (X i p) 0 := by
    simpa only [Real.cos_zero, one_smul] using
      (Real.hasDerivAt_sin (0 : ℝ)).smul_const (X i p)
  change HasDerivAt ((fun t : ℝ => Real.cos t • (p : E4)) +
    fun t : ℝ => Real.sin t • X i p) (X i p) 0
  simpa only [zero_add] using hc.add hs

/-- Intrinsic directional derivative in the same physical tangent frame. Its definition
does not choose an ambient extension. -/
def sphereXd (i : Fin 3) (f : S3 → V) (p : S3) : V :=
  deriv (fun t : ℝ => f (sphereTangentCurve p i t)) 0

theorem the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet
    (i : Fin 3) (p : S3) {f : S3 → V} {F : E4 → V}
    (hF : DifferentiableAt ℝ F (p : E4)) (hEq : ∀ s : S3, F s = f s) :
    Xd i F p = sphereXd i f p := by
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (sphereCurveAmbient_deriv p i) (sphereCurveAmbient_zero p i).symm
  have he : F ∘ sphereCurveAmbient p i = fun t : ℝ => f (sphereTangentCurve p i t) :=
    funext (fun t => hEq (sphereTangentCurve p i t))
  rw [he] at h
  exact h.deriv.symm

private def offOrigin : TopologicalSpace.Opens E4 := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

private theorem offOrigin_ne (x : offOrigin) : (x : E4) ≠ 0 := by
  simpa [offOrigin] using x.property

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

private theorem native_radial_retraction_smooth :
    ContMDiff 𝓘(ℝ, E4) (𝓡 3) ∞ (fun x : offOrigin => radialDirection (x : E4)) := by
  let raw (y : E4) := ‖y‖⁻¹ • y
  have hraw : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (fun x : offOrigin => raw (x : E4)) := by
    intro x
    apply contMDiffAt_subtype_iff.mpr
    apply ContDiffAt.contMDiffAt
    have hnorm : ContDiffAt ℝ ∞ norm (x : E4) := contDiffAt_norm ℝ (offOrigin_ne x)
    exact (hnorm.inv (norm_ne_zero_iff.mpr (offOrigin_ne x))).smul contDiffAt_id
  have hmem (x : offOrigin) : raw (x : E4) ∈ Metric.sphere (0 : E4) 1 := by
    change ‖(x : E4)‖⁻¹ • (x : E4) ∈ Metric.sphere (0 : E4) 1
    rw [← radialDirection_coe_of_ne_zero (offOrigin_ne x)]
    exact (radialDirection (x : E4)).property
  convert hraw.codRestrict_sphere hmem using 1
  funext x
  apply Subtype.ext
  exact radialDirection_coe_of_ne_zero (offOrigin_ne x)

private theorem sphere_value_has_its_actual_smooth_ambient_extension {f : S3 → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    ∃ F : E4 → V, ContDiff ℝ ∞ F ∧ ∀ p : S3, F p = f p := by
  obtain ⟨χ, hχ, _, hs, _, hone⟩ :=
    existsRadialCutoff (0 : E4) (l := 1/2) (a := 3/4) (b := 5/4) (u := 3/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let F (x : E4) := χ x • f (radialDirection x)
  have Hoff : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, V) ∞
      (fun x : offOrigin => f (radialDirection (x : E4))) :=
    hf.comp native_radial_retraction_smooth
  have hsOff : tsupport χ ⊆ (offOrigin : Set E4) := by
    intro x hx
    have hh := (hs hx).1
    change (1 / 2 : ℝ) < ‖x - 0‖ at hh
    change x ∉ ({0} : Set E4)
    intro h
    have hzero : x = 0 := Set.mem_singleton_iff.mp h
    subst x
    norm_num at hh
  refine ⟨F, contDiff_iff_contDiffAt.2 ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ offOrigin
    · let y : offOrigin := ⟨x, hx⟩
      have hh : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, V) ∞ (fun z : E4 => f (radialDirection z)) x :=
        (contMDiffAt_subtype_iff (U := offOrigin) (x := y)).mp (Hoff y)
      exact hχ.contDiffAt.smul hh.contDiffAt
    · have hn : (tsupport χ)ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hx (hsOff h))
      have he : F =ᶠ[𝓝 x] (fun _ : E4 => (0 : V)) := by
        filter_upwards [hn] with y hy
        simp [F, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro p
    have hp : ‖(p : E4) - 0‖ ∈ Ioo (3/4 : ℝ) (5/4) := by
      rw [sub_zero, native_unit_norm]
      constructor <;> norm_num
    have hr : radialDirection (p : E4) = p := by
      simpa only [one_smul] using radialDirection_pos_smul 1 (by norm_num) p
    simp [F, hone (p : E4) hp, hr]

/-- A manifold-smooth one-form specified only by its three coefficient functions on the
same native sphere. -/
abbrev IntrinsicOneFormCoefficients := Fin 3 → S3 → V

/-- The actual round covariant derivative in the same positive quaternion coframe. -/
def sphereNabla (b : IntrinsicOneFormCoefficients) (p : S3) (i j : Fin 3) : V :=
  sphereXd i (b j) p - epsAct (fun k => b k p) i j

/-- The actual exterior derivative in the same oriented 2-form coframe (01), (12), (20). -/
def sphereExterior (b : IntrinsicOneFormCoefficients) (p : S3) : Fin 3 → V :=
  ![sphereXd 0 (b 1) p - sphereXd 1 (b 0) p - (2 : ℝ) • b 2 p,
    sphereXd 1 (b 2) p - sphereXd 2 (b 1) p - (2 : ℝ) • b 0 p,
    sphereXd 2 (b 0) p - sphereXd 0 (b 2) p - (2 : ℝ) • b 1 p]

/-- The negative trace of the actual round covariant derivative. -/
def sphereCodifferential (b : IntrinsicOneFormCoefficients) (p : S3) : V :=
  -(sphereXd 0 (b 0) p + sphereXd 1 (b 1) p + sphereXd 2 (b 2) p)

def sphereExteriorNormSq (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ := q3 (sphereExterior b p)

def sphereCodifferentialNormSq (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ :=
  q (sphereCodifferential b p)

def sphereNablaNormSq (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ :=
  q3 (sphereNabla b p 0) + q3 (sphereNabla b p 1) + q3 (sphereNabla b p 2)

def sphereOneFormNormSq (b : IntrinsicOneFormCoefficients) (p : S3) : ℝ := q3 (fun i => b i p)

def ExpectedWholeB2745 : Prop :=
  ∀ (b : IntrinsicOneFormCoefficients) (_ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (b i)),
    (∫ p : S3, sphereExteriorNormSq b p ∂sphereSurfaceMeasure) +
      (∫ p : S3, sphereCodifferentialNormSq b p ∂sphereSurfaceMeasure) =
    (∫ p : S3, sphereNablaNormSq b p ∂sphereSurfaceMeasure) +
      2 * (∫ p : S3, sphereOneFormNormSq b p ∂sphereSurfaceMeasure)

/-- Intrinsic Bochner identity on the exact native round sphere. A globally smooth
ambient representative is constructed, not assumed. Its tangential jet is checked
against the same intrinsic velocity, so none of the four norms depend on the extension. -/
theorem the_same_native_smooth_one_form_has_its_actual_bochner_identity : ExpectedWholeB2745 := by
  intro b hb
  choose F hF hFb using fun i => sphere_value_has_its_actual_smooth_ambient_extension (hb i)
  have hxd (i j : Fin 3) (p : S3) : Xd i (F j) p = sphereXd i (b j) p :=
    the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet i p
      ((hF j).differentiable (by simp) p) (hFb j)
  have hD (p : S3) : exteriorNormSq F p = sphereExteriorNormSq b p := by
    simp only [exteriorNormSq, sphereExteriorNormSq, exterior, sphereExterior, hxd, hFb]
  have hδ (p : S3) : codifferentialNormSq F p = sphereCodifferentialNormSq b p := by
    simp only [codifferentialNormSq, sphereCodifferentialNormSq, codifferential,
      sphereCodifferential, hxd]
  have hRow (p : S3) (i : Fin 3) : nabla F p i = sphereNabla b p i := by
    funext j
    simp only [nabla, sphereNabla, hxd, hFb]
  have hN (p : S3) : nablaNormSq F p = sphereNablaNormSq b p := by
    simp only [nablaNormSq, sphereNablaNormSq, hRow]
  have hB (p : S3) : oneFormNormSq F p = sphereOneFormNormSq b p := by
    simp only [oneFormNormSq, sphereOneFormNormSq, hFb]
  simpa only [hD, hδ, hN, hB] using ambient_native_smooth_one_form_bochner F hF

/-- The original co-closed condition gives the actual H¹ coercive estimate for an
intrinsically smooth one-form. This is an estimate, not the construction of a gauge. -/
theorem the_same_native_coclosed_smooth_one_form_has_its_actual_coercivity
    (b : IntrinsicOneFormCoefficients) (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (b i))
    (hCoulomb : ∀ p : S3, sphereCodifferential b p = 0) :
    (∫ p : S3, sphereNablaNormSq b p ∂sphereSurfaceMeasure) +
      (∫ p : S3, sphereOneFormNormSq b p ∂sphereSurfaceMeasure) ≤
    (∫ p : S3, sphereExteriorNormSq b p ∂sphereSurfaceMeasure) := by
  have h := the_same_native_smooth_one_form_has_its_actual_bochner_identity b hb
  have hδ : (∫ p : S3, sphereCodifferentialNormSq b p ∂sphereSurfaceMeasure) = 0 := by
    simp [sphereCodifferentialNormSq, q, hCoulomb]
  have hb0 : 0 ≤ ∫ p : S3, sphereOneFormNormSq b p ∂sphereSurfaceMeasure :=
    integral_nonneg (fun p => by unfold sphereOneFormNormSq q3 q; positivity)
  linarith


/-- The derivative in the embedded Euclidean space is projected tangentially,
so the round connection is not treated as the raw derivative of coefficients. -/
theorem the_same_native_frame_has_its_actual_round_covariant_derivative
    (p : S3) (i j : Fin 3) :
    roundProjection p (Xd i (fun x => X j x) p) =
      epsAct (fun k => X k p) i j := by
  change roundProjection p (fderiv ℝ (X j) (p : E4) (X i p)) = _
  rw [(X j).fderiv]
  exact the_same_native_frame_has_its_actual_round_connection p i j

/-- This gives the exact (J_{ij}-J_{ji}) to the original Chern-Simons consumer.
In this noncoordinate coframe a raw (X_i b_j) would omit its Lie bracket term. -/
theorem the_same_native_intrinsic_exterior_is_the_round_alternation
    (b : IntrinsicOneFormCoefficients) (p : S3) :
    sphereExterior b p = ![sphereNabla b p 0 1 - sphereNabla b p 1 0,
      sphereNabla b p 1 2 - sphereNabla b p 2 1, sphereNabla b p 2 0 - sphereNabla b p 0 2] := by
  funext j
  fin_cases j <;> simp [sphereExterior, sphereNabla, epsAct, two_smul] <;> abel

theorem the_same_native_intrinsic_codifferential_is_the_negative_round_trace
    (b : IntrinsicOneFormCoefficients) (p : S3) :
    sphereCodifferential b p = -(∑ i : Fin 3, sphereNabla b p i i) := by
  simp [sphereCodifferential, sphereNabla, epsAct, Fin.sum_univ_three]


/-- The three oriented exterior components use the same convention as the
actual B2740 curvature trace, one half of the full ordered skew array. -/
theorem the_same_native_exterior_norm_is_half_its_actual_ordered_curvature_sum
    (b : IntrinsicOneFormCoefficients) (p : S3) :
    sphereExteriorNormSq b p =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖sphereNabla b p i j - sphereNabla b p j i‖ ^ 2 := by
  change q3 (sphereExterior b p) = _
  rw [the_same_native_intrinsic_exterior_is_the_round_alternation b p]
  simp only [q3, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, zero_add]
  rw [norm_sub_rev (sphereNabla b p 0 2) (sphereNabla b p 2 0),
    norm_sub_rev (sphereNabla b p 1 0) (sphereNabla b p 0 1),
    norm_sub_rev (sphereNabla b p 2 1) (sphereNabla b p 1 2)]
  ring

theorem the_same_native_round_gradient_norm_is_its_actual_ordered_sum
    (b : IntrinsicOneFormCoefficients) (p : S3) :
    sphereNablaNormSq b p = ∑ i : Fin 3, ∑ j : Fin 3, ‖sphereNabla b p i j‖ ^ 2 := by
  simp only [sphereNablaNormSq, q3, q, Fin.sum_univ_three]


open private left_conjugate_det from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

/-- The actual same normal-first quaternion coframe has positive determinant. -/
theorem the_same_native_frame_has_its_actual_positive_orientation (p : S3) :
    (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
  change (leftConjugate (p : E4)).transpose.det = 1
  rw [Matrix.det_transpose, left_conjugate_det, native_unit_norm p]
  norm_num

end KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
