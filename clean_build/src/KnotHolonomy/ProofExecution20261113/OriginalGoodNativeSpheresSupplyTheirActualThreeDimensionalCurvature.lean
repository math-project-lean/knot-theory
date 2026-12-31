import KnotHolonomy.ProofExecution20261113.OriginalSameNativeCurvatureSuppliesItsActualGoodSpheres
import KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure

noncomputable section
open Set MeasureTheory Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open scoped ENNReal NNReal BigOperators InnerProductSpace ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature

open private leftConjugate left_conjugate_det vector_norm_sq from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
open private sphereProjection evaluateCurvature sphere_point_norm evaluateCurvature_scale evaluateCurvature_norm_sq_le from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace

local instance : MeasurableSpace V := borel V
local instance : BorelSpace V := ⟨rfl⟩

/-- Unit-quaternion left transport of the positive ordered four-frame. The first column is p. -/
def frame4 (p : S3) (a : Fin 4) : E4 :=
  WithLp.toLp 2 (fun i => leftConjugate (p : E4) a i)

def frame3 (p : S3) (a : Fin 3) : E4 := frame4 p a.succ

private theorem frame_first (p : S3) : frame4 p 0 = (p : E4) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem frame_inner (p : S3) (a b : Fin 4) :
    ⟪frame4 p a, frame4 p b⟫_ℝ = if a = b then 1 else 0 := by
  have hp := vector_norm_sq (p : E4)
  rw [sphere_point_norm p] at hp
  norm_num at hp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial]
  fin_cases a <;> fin_cases b <;>
    norm_num [frame4, leftConjugate, Fin.sum_univ_four]
  all_goals ring_nf
  all_goals linear_combination -hp

private theorem frame_norm (p : S3) (a : Fin 4) : ‖frame4 p a‖ = 1 := by
  have h : ⟪frame4 p a, frame4 p a⟫_ℝ = 1 := by simpa using frame_inner p a a
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (frame4 p a)]

private theorem tangent_frame (p : S3) (a : Fin 3) :
    ⟪frame3 p a, (p : E4)⟫_ℝ = 0 := by
  rw [← frame_first p]
  simpa [frame3, Fin.succ_ne_zero] using frame_inner p a.succ 0

private theorem frame_orientation (p : S3) :
    (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
  change (leftConjugate (p : E4)).transpose.det = 1
  rw [Matrix.det_transpose, left_conjugate_det, sphere_point_norm p]
  norm_num

private theorem coords_frame_continuous (a : Fin 3) (i : Fin 4) :
    Continuous (fun p : S3 => frame3 p a i) := by
  have hp (j : Fin 4) : Continuous (fun p : S3 => (p : E4) j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  fin_cases a <;> fin_cases i <;> first
    | exact hp _
    | exact (hp _).neg

private theorem tangent_expansion (p : S3) (u : E4) (hu : ⟪u, (p : E4)⟫_ℝ = 0) :
    (∑ i : Fin 4, u i • sphereProjection p i) = u := by
  let b := S4StereographicMetric.basis
  have hb : (∑ i : Fin 4, u i • b i) = u := by
    simpa only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr u
  have hinner : ∑ i : Fin 4, u i * ⟪b i, (p : E4)⟫_ℝ = 0 := by
    rw [← hu]
    have he (i : Fin 4) : ⟪b i, (p : E4)⟫_ℝ = (p : E4) i := by
      simp [b, S4StereographicMetric.basis, EuclideanSpace.inner_single_left]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, star_trivial, he, mul_comm]
  unfold sphereProjection
  change (∑ i : Fin 4, u i • (b i - ⟪b i, (p : E4)⟫_ℝ • (p : E4))) = u
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, hb, hinner, zero_smul, sub_zero]

private def curvBilin (F : Fin 4 → Fin 4 → V) : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (evaluateCurvature F)
    (by
      intro u v w
      simp only [evaluateCurvature, PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
    (by
      intro c u w
      simp only [evaluateCurvature, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_assoc])
    (by
      intro w u v
      simp only [evaluateCurvature, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
    (by
      intro c u w
      simp only [evaluateCurvature, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
        mul_left_comm])

private theorem curvature_from_projected_rows
    (F : Fin 4 → Fin 4 → V) (p : S3) (r : ℝ) (u v : E4)
    (hu : ⟪u, (p : E4)⟫_ℝ = 0) (hv : ⟪v, (p : E4)⟫_ℝ = 0) :
    evaluateCurvature F (r • u) (r • v) =
      evaluateCurvature (fun i j => evaluateCurvature F (r • sphereProjection p i)
        (r • sphereProjection p j)) u v := by
  let vProj (i : Fin 4) := r • sphereProjection p i
  have hExpand (z : E4) (hz : ⟪z, (p : E4)⟫_ℝ = 0) :
      r • z = ∑ i : Fin 4, z i • vProj i := by
    calc
      _ = r • (∑ i : Fin 4, z i • sphereProjection p i) :=
        congrArg (fun w : E4 => r • w) (tangent_expansion p z hz).symm
      _ = _ := by simp only [Finset.smul_sum, vProj, smul_smul, mul_comm]
  let L := curvBilin F
  change L (r • u) (r • v) =
    ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • L (vProj i) (vProj j)
  rw [hExpand u hu, hExpand v hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

def originalF (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (x : E4) :
    Fin 4 → Fin 4 → V :=
  curvatureRow (fun k => A k x) (fun k l => J k l x)

def row3 (center : E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (r : ℝ) (p : S3) (i j : Fin 3) : V :=
  evaluateCurvature (originalF A J (center + r • (p : E4))) (r • frame3 p i) (r • frame3 p j)

def trace3 (center : E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (r : ℝ) (p : S3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖row3 center A J r p i j‖ ^ 2

def projected4 (center : E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (r : ℝ) (p : S3) : ℝ :=
  coordinateTwoSquare (fun i j => evaluateCurvature (originalF A J (center + r • (p : E4)))
    (r • sphereProjection p i) (r • sphereProjection p j))

private theorem frame_bound (F : Fin 4 → Fin 4 → V) (p : S3) (r : ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3,
      ‖evaluateCurvature F (r • frame3 p i) (r • frame3 p j)‖ ^ 2) ≤
    9 * coordinateTwoSquare (fun i j =>
      evaluateCurvature F (r • sphereProjection p i) (r • sphereProjection p j)) := by
  let T : Fin 4 → Fin 4 → V := fun i j =>
    evaluateCurvature F (r • sphereProjection p i) (r • sphereProjection p j)
  have h (i j : Fin 3) :
      ‖evaluateCurvature F (r • frame3 p i) (r • frame3 p j)‖ ^ 2 ≤
        ∑ a : Fin 4, ∑ b : Fin 4, ‖T a b‖ ^ 2 := by
    rw [curvature_from_projected_rows F p r _ _ (tangent_frame p i) (tangent_frame p j)]
    apply evaluateCurvature_norm_sq_le
    · rw [frame3, frame_norm]
    · rw [frame3, frame_norm]
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin 3))) =>
      Finset.sum_le_sum (fun j (_hj : j ∈ (Finset.univ : Finset (Fin 3))) => h i j)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ a : Fin 4, ∑ b : Fin 4, ‖T a b‖ ^ 2 := hsum
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coordinateTwoSquare, T]
      ring

private theorem measurable_row3
    (center : E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hF : ∀ i j, Measurable (fun x => originalF A J x i j)) (i j : Fin 3) :
    Measurable (fun z : ℝ × S3 => row3 center A J z.1 z.2 i j) := by
  have hp : Continuous (fun p : S3 => (p : E4)) := continuous_subtype_val
  have hx : Measurable (fun z : ℝ × S3 => center + z.1 • (z.2 : E4)) :=
    (continuous_const.add (continuous_fst.smul (hp.comp continuous_snd))).measurable
  have hFrame (q : Fin 3) (k : Fin 4) :
      Measurable (fun z : ℝ × S3 => (z.1 • frame3 z.2 q : E4) k) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact measurable_fst.mul ((coords_frame_continuous q k).measurable.comp measurable_snd)
  unfold row3 evaluateCurvature
  exact Finset.measurable_sum _ (fun k _ =>
    Finset.measurable_sum _ (fun l _ =>
      ((hFrame i k).mul (hFrame j l)).smul ((hF k l).comp hx)))

def ExpectedWholeB2740 : Prop :=
  ∀ (center : E4) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ Metric.closedBall center 1, (g x).PosDef) → g center = 1 →
    (∀ i j, Measurable (fun x => originalF A J x i j)) →
    let density := fun x => ENNReal.ofReal (nativeObservedEnergyDensity g A J x)
    let annulus := fun a b : ℝ => {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp a) (Real.exp b)}
    let slice4 := fun s : ℝ => ∫⁻ p : S3, ENNReal.ofReal (projected4 center A J (Real.exp s) p) ∂sphereSurfaceMeasure
    let slice3 := fun s : ℝ => ∫⁻ p : S3, ENNReal.ofReal (trace3 center A J (Real.exp s) p) ∂sphereSurfaceMeasure
    Measurable density →
    (∀ p : S3, frame4 p 0 = (p : E4) ∧
      (∀ a b : Fin 4, ⟪frame4 p a, frame4 p b⟫_ℝ = if a = b then 1 else 0) ∧
      (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1) ∧
    (∀ i j, Measurable (fun z : ℝ × S3 => row3 center A J z.1 z.2 i j)) ∧
    (∀ r p, trace3 center A J r p =
      r ^ 4 * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖evaluateCurvature (originalF A J (center + r • (p : E4))) (frame3 p i) (frame3 p j)‖ ^ 2) ∧
      trace3 center A J r p ≤ 9 * projected4 center A J r p) ∧
    Measurable slice3 ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (a : ℝ) (N : ℕ) (δ : ℝ≥0), Real.exp (a + (N : ℝ)) ≤ r₀ →
        (∀ j : Fin N, (∫⁻ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), density x) ≤ δ) →
        ∃ t : Fin N → ℝ,
          (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) ∧ StrictMono t ∧
          (∀ j, 0 < Real.exp (t j) ∧ Real.exp (t j) ≤ r₀ ∧
            slice4 (t j) ≤ (64 : ℝ≥0∞) * (δ : ℝ≥0∞) ∧
            slice3 (t j) ≤ (576 : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
          (∀ i j, j.val = i.val + 1 →
            1 < Real.exp (t j) / Real.exp (t i) ∧ Real.exp (t j) / Real.exp (t i) < Real.exp 2)

theorem the_same_good_native_spheres_supply_their_actual_three_dimensional_curvature :
    ExpectedWholeB2740 := by
  unfold ExpectedWholeB2740
  intro center g A J hg hpos hg0 hF density annulus slice4 slice3 hDensity
  obtain ⟨_, _, hProjected, r₀, hr₀, hr₀one, _, _, _, hChoose⟩ :=
    OriginalSameNativeCurvatureSuppliesItsActualGoodSpheres.the_same_native_curvature_supplies_its_actual_good_spheres
      center g A J hg hpos hg0 hF hDensity
  have hRows (i j : Fin 3) := measurable_row3 center A J hF i j
  have hTrace : Measurable (fun z : ℝ × S3 => ENNReal.ofReal (trace3 center A J z.1 z.2)) := by
    apply ENNReal.measurable_ofReal.comp
    exact measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
      Finset.measurable_sum _ (fun j _ => (hRows i j).norm.pow_const 2)))
  have hSlice3 : Measurable slice3 := by
    have hArg : Measurable (fun z : ℝ × S3 => (Real.exp z.1, z.2)) :=
      (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
    exact (hTrace.comp hArg).lintegral_prod_right'
  have hCmp (r : ℝ) (p : S3) : trace3 center A J r p ≤ 9 * projected4 center A J r p :=
    frame_bound (originalF A J (center + r • (p : E4))) p r
  have hScale (r : ℝ) (p : S3) : trace3 center A J r p =
      r ^ 4 * ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖evaluateCurvature (originalF A J (center + r • (p : E4))) (frame3 p i) (frame3 p j)‖ ^ 2) := by
    have hRow (i j : Fin 3) :
        ‖row3 center A J r p i j‖ ^ 2 =
          r ^ 4 * ‖evaluateCurvature (originalF A J (center + r • (p : E4)))
            (frame3 p i) (frame3 p j)‖ ^ 2 := by
      rw [row3, evaluateCurvature_scale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    unfold trace3
    simp_rw [hRow, ← Finset.mul_sum]
    ring
  refine ⟨fun p => ⟨frame_first p, frame_inner p, frame_orientation p⟩,
    hRows, (fun r p => ⟨hScale r p, hCmp r p⟩), hSlice3, r₀, hr₀, hr₀one, ?_⟩
  intro a N δ hR hAnn
  obtain ⟨_, t, ht, hMono, hs, hRatio⟩ := hChoose a N δ hR hAnn
  have hSliceCmp (s : ℝ) : slice3 s ≤ (9 : ℝ≥0∞) * slice4 s := by
    have hm : Measurable (fun p : S3 => ENNReal.ofReal (projected4 center A J (Real.exp s) p)) := by
      change Measurable (fun p : S3 => (fun z : ℝ × S3 =>
        ENNReal.ofReal (projected4 center A J z.1 z.2)) (Real.exp s, p))
      exact hProjected.comp (measurable_const.prodMk measurable_id)
    calc
      _ ≤ ∫⁻ p : S3, (9 : ℝ≥0∞) * ENNReal.ofReal (projected4 center A J (Real.exp s) p) ∂sphereSurfaceMeasure := by
        apply lintegral_mono
        intro p
        have h := ENNReal.ofReal_le_ofReal (hCmp (Real.exp s) p)
        simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat] using h
      _ = _ := lintegral_const_mul _ hm
  refine ⟨t, ht, hMono, fun j => ⟨(hs j).1, (hs j).2.1, (hs j).2.2, ?_⟩, hRatio⟩
  calc
    slice3 (t j) ≤ 9 * slice4 (t j) := hSliceCmp _
    _ ≤ 9 * (64 * (δ : ℝ≥0∞)) := by
      gcongr
      exact (hs j).2.2
    _ = _ := by rw [← mul_assoc]; norm_num

end KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature