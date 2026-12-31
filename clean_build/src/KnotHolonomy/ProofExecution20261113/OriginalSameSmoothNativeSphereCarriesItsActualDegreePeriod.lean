import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
import KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
import KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
import KnotHolonomy.ProofExecution20261113.OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereKeepsItsActualSmallCoulombChernSimons
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set Filter Function MeasureTheory Matrix Metric Manifold CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
open KnotHolonomy.ProofExecution20261113.OriginalSameSphereExactGaugeTransgressionVanishes
open KnotHolonomy.ProofExecution20261113.OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree
open KnotHolonomy.ProofExecution20261113.OriginalSameAnnularCurvatureControlsItsActualChernSimonsJumps
open KnotHolonomy.ProofExecution20261113.OriginalNativeSphereKeepsItsActualSmallCoulombChernSimons
open scoped ContDiff ENNReal NNReal BigOperators Matrix.Norms.Elementwise Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod

theorem actual_native_sphere_neighborhood_has_nested_positive_shell
    (center : E4) (r : ℝ) (hr : 0 < r) (O : Set E4) (hO : IsOpen O)
    (hP : ∀ p : S3, center + r • (p : E4) ∈ O) :
    ∃ (l a b u : ℝ), 0 ≤ l ∧ l < a ∧ a < r ∧ r < b ∧ b < u ∧
      {x : E4 | ‖x - center‖ ∈ Ioo l u} ⊆ O := by
  let P := fun p : S3 => center + r • (p : E4)
  have hPc : Continuous P := continuous_const.add (continuous_subtype_val.const_smul r)
  have hK : IsCompact (range P) := isCompact_range hPc
  have hSub : range P ⊆ O := fun _ ⟨p, hp⟩ => hp ▸ hP p
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO hSub
  let ε : ℝ := min δ (r / 2)
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hεr : ε ≤ r / 2 := min_le_right _ _
  have hεδ : ε ≤ δ := min_le_left _ _
  refine ⟨r - ε, r - ε/2, r + ε/2, r + ε, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  intro x hx
  let s : ℝ := ‖x - center‖
  change s ∈ Ioo (r - ε) (r + ε) at hx
  have hs : 0 < s := by linarith only [hx.1, hεr, hr]
  let p₀ : E4 := s⁻¹ • (x - center)
  have hp₀ : ‖p₀‖ = 1 := by
    unfold p₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  let p : S3 := ⟨p₀, mem_sphere_zero_iff_norm.mpr hp₀⟩
  have hxP : x = center + s • (p : E4) := by
    change x = center + s • (s⁻¹ • (x - center))
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hdiff : x - P p = (s - r) • (p : E4) := by
    change x - (center + r • (p : E4)) = _
    rw [hxP, sub_smul]
    abel
  apply hδO
  refine mem_thickening_iff.mpr ⟨P p, ⟨p, rfl⟩, ?_⟩
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
  change |s - r| * ‖p₀‖ < δ
  rw [hp₀, mul_one]
  exact (abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩).trans_le hεδ

theorem native_adjacent_integer_period_has_no_jump
    {a b e f z : ℝ} {m n : ℤ}
    (ha : |a - (m : ℝ)| ≤ e) (hb : |b - (n : ℝ)| ≤ f) (hc : |b - a| ≤ z)
    (hSmall : z + e + f < 1) : n = m := by
  have hBn : |(n : ℝ) - b| ≤ f := by simpa only [abs_sub_comm] using hb
  have hj : |(n : ℝ) - (m : ℝ)| ≤ (f + z) + e := by
    calc
      |(n : ℝ) - (m : ℝ)| = |(((n : ℝ) - b) + (b - a)) + (a - (m : ℝ))| := by
        congr 1
        ring
      _ ≤ |((n : ℝ) - b) + (b - a)| + |a - (m : ℝ)| := abs_add_le _ _
      _ ≤ (f + z) + e := add_le_add ((abs_add_le _ _).trans (add_le_add hBn hc)) ha
  have hLt : |(n : ℝ) - (m : ℝ)| < 1 := hj.trans_lt (by linarith only [hSmall])
  have hL : (-1 : ℤ) < n - m := by exact_mod_cast (abs_lt.mp hLt).1
  have hR : n - m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hLt).2
  omega


abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

def basis4 (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

def gaugeAmbient (A : Fin 4 → E4 → Matrix2) (g h : E4 → Matrix2)
    (i : Fin 4) (x : E4) : Matrix2 :=
  g x * A i x * h x - fderiv ℝ g x (basis4 i) * h x

def ambientConnExterior (A : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  fderiv ℝ (A j) x (basis4 i) - fderiv ℝ (A i) x (basis4 j)

def ambientConnCube (A : Fin 4 → E4 → Matrix2) (i j k : Fin 4) (x : E4) : Matrix2 :=
  A i x * A j x * A k x + A j x * A k x * A i x + A k x * A i x * A j x -
  A i x * A k x * A j x - A k x * A j x * A i x - A j x * A i x * A k x

def ambientConnCS (A : Fin 4 → E4 → Matrix2) (i j k : Fin 4) (x : E4) : ℂ :=
  Matrix.trace (A i x * ambientConnExterior A j k x + A j x * ambientConnExterior A k i x +
    A k x * ambientConnExterior A i j x + (2 / 3 : ℂ) • ambientConnCube A i j k x)

def ambientConnNativeDensity (center : E4) (r : ℝ) (A : Fin 4 → E4 → Matrix2) (p : S3) : ℝ :=
  let x := center + r • (p : E4)
  let flux : Fin 4 → ℂ :=
    ![ambientConnCS A 1 2 3 x, -ambientConnCS A 0 2 3 x,
       ambientConnCS A 0 1 3 x, -ambientConnCS A 0 1 2 x]
  r ^ 3 * (∑ i, (p : E4) i * (flux i).re) / (8 * Real.pi ^ 2)

def ambientConnNativeRead (center : E4) (r : ℝ) (A : Fin 4 → E4 → Matrix2) : ℝ :=
  ∫ p : S3, ambientConnNativeDensity center r A p ∂sphereSurfaceMeasure

def ExpectedSmoothSphereB2741 : Prop :=
  ∀ (center : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Matrix2) (g h : E4 → Matrix2),
    0 < r → IsOpen O → (∀ p : S3, center + r • (p : E4) ∈ O) →
    (∀ i, ContDiffOn ℝ ∞ (A i) O) → ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
    (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
    (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
      (∀ p : S3, gaugeRead center r g p = (f p : E4)) ∧
      let H := integralSingularHomology 3 S3
      let fc : ContinuousMap S3 S3 := ⟨f, hf.continuous⟩
      ∃! k : ℤ,
        integralSingularHomologyMap 3 fc = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
        ambientConnNativeRead center r (gaugeAmbient A g h) - ambientConnNativeRead center r A =
          -(k : ℝ) ∧
        ambientConnNativeRead center r A = (k : ℝ) + ambientConnNativeRead center r (gaugeAmbient A g h)

theorem the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period :
    ExpectedSmoothSphereB2741 := by
  unfold ExpectedSmoothSphereB2741
  intro center r O A g h hr hO hP hA hg hh hInv hSU
  obtain ⟨l, a, b, u, hl, hla, har, hrb, hbu, hShell⟩ :=
    actual_native_sphere_neighborhood_has_nested_positive_shell center r hr O hO hP
  have hMain := the_same_native_sphere_gauge_cs_difference_is_its_actual_cubic_term
    center l a r b u O A g h hl hla har hrb hbu hO hShell hA hg hh hInv
  obtain ⟨f, hf, hGauge, _, _, hDegree⟩ :=
    the_same_native_sphere_cubic_reads_the_negative_degree_of_its_actual_gauge
      center r O g h hO hr hP hg (fun x hx => ⟨hSU x hx, (hInv x hx).1⟩)
  have hShift : ambientConnNativeRead center r (gaugeAmbient A g h) -
      ambientConnNativeRead center r A =
      ∫ p : S3, nativeDensity center r g h p ∂sphereSurfaceMeasure := hMain
  refine ⟨f, hf, hGauge, ?_⟩
  obtain ⟨k, hk, hUnique⟩ := hDegree
  have hkSign : ambientConnNativeRead center r (gaugeAmbient A g h) -
      ambientConnNativeRead center r A = -(k : ℝ) := hShift.trans hk.2
  refine ⟨k, ⟨hk.1, hkSign, by linarith only [hkSign]⟩, ?_⟩
  intro n hn
  exact hUnique n ⟨hn.1, hShift.symm.trans hn.2.1⟩

def ExpectedAdjacentB2741 : Prop :=
  let K := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4)
  let d := fun (i : Fin 4) (f : E4 → K) x => fderiv ℝ f x (b i)
  let dc := fun (i : Fin 4) (f : E4 → ℂ) x => fderiv ℝ f x (b i)
  ∀ (center : E4) (O : Set E4) (A : Fin 4 → E4 → K)
    (raw : E4 → ℝ) (a C δ : ℝ) (N : ℕ),
    let da := fun (i j : Fin 4) x => d i (A j) x - d j (A i) x
    let F := fun (i j : Fin 4) x => da i j x + A i x * A j x - A j x * A i x
    let cube := fun (i j k : Fin 4) x =>
      A i x * A j x * A k x + A j x * A k x * A i x + A k x * A i x * A j x -
      A i x * A k x * A j x - A k x * A j x * A i x - A j x * A i x * A k x
    let CS := fun (i j k : Fin 4) x => Matrix.trace
      (A i x * da j k x + A j x * da k i x + A k x * da i j x + (2 / 3 : ℂ) • cube i j k x)
    let dCS := fun x : E4 =>
      dc 0 (CS 1 2 3) x - dc 1 (CS 0 2 3) x + dc 2 (CS 0 1 3) x - dc 3 (CS 0 1 2) x
    let wedge := fun x : E4 => (2 : ℂ) * Matrix.trace
      (F 0 1 x * F 2 3 x - F 0 2 x * F 1 3 x + F 0 3 x * F 1 2 x)
    let flux := fun (i : Fin 4) (x : E4) =>
      (![CS 1 2 3 x, -CS 0 2 3 x, CS 0 1 3 x, -CS 0 1 2 x] : Fin 4 → ℂ) i
    let periodRead := fun s : ℝ =>
      ∫ p : S3, (Real.exp s) ^ 3 *
        (∑ i : Fin 4, (p : E4) i * (flux i (center + Real.exp s • (p : E4))).re) /
          (8 * Real.pi ^ 2) ∂sphereSurfaceMeasure
    let annulus := fun l u : ℝ => {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp l) (Real.exp u)}
    let q := fun x =>
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 2, ∑ q : Fin 2, ‖F i j x p q‖ ^ 2
    IsOpen O → (∀ i, ContDiffOn ℝ ∞ (A i) O) → annulus a (a + (N : ℝ)) ⊆ O →
    Measurable raw → (∀ x, 0 ≤ raw x) →
    IntegrableOn raw (annulus a (a + (N : ℝ))) → 0 ≤ C → 0 ≤ δ →
    (∀ x ∈ annulus a (a + (N : ℝ)), q x ≤ C * raw x) →
    (∀ j : Fin N, (∫ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), raw x) ≤ δ) →
    (∀ l u, l ∈ Icc a (a + (N : ℝ)) → u ∈ Icc a (a + (N : ℝ)) → l < u →
      IntegrableOn (fun x => (dCS x).re / (8 * Real.pi ^ 2)) (annulus l u) ∧
      periodRead u - periodRead l = ∫ x in annulus l u, (dCS x).re / (8 * Real.pi ^ 2)) →

    ∀ (t : Fin N → ℝ), (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) →
    ∀ (U : Fin N → Set E4) (g h : Fin N → E4 → Matrix2),
      (∀ j, IsOpen (U j)) → (∀ j, U j ⊆ O) →
      (∀ j (p : S3), center + Real.exp (t j) • (p : E4) ∈ U j) →
      (∀ j, ContDiffOn ℝ ∞ (g j) (U j)) → (∀ j, ContDiffOn ℝ ∞ (h j) (U j)) →
      (∀ j x, x ∈ U j → g j x * h j x = 1 ∧ h j x * g j x = 1) →
      (∀ j x, x ∈ U j → g j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      ∃ (f : Fin N → S3 → S3) (hf : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ (f j))
        (k : Fin N → ℤ),
        (∀ j (p : S3), gaugeRead center (Real.exp (t j)) (g j) p = (f j p : E4)) ∧
        (∀ j,
          let H := integralSingularHomology 3 S3
          let fc : ContinuousMap S3 S3 := ⟨f j, (hf j).continuous⟩
          integralSingularHomologyMap 3 fc = k j • (LinearMap.id : H →ₗ[ℤ] H)) ∧
        (∀ j, periodRead (t j) = (k j : ℝ) + ambientConnNativeRead center (Real.exp (t j))
          (gaugeAmbient A (g j) (h j))) ∧
        ∀ i j, j.val = i.val + 1 →
          |((k j : ℝ) + ambientConnNativeRead center (Real.exp (t j)) (gaugeAmbient A (g j) (h j))) -
            ((k i : ℝ) + ambientConnNativeRead center (Real.exp (t i)) (gaugeAmbient A (g i) (h i)))| ≤
            (C / (8 * Real.pi ^ 2)) * (2 * δ)

theorem the_actual_original_annular_cs_reads_compare_adjacent_smooth_degree_periods :
    ExpectedAdjacentB2741 := by
  unfold ExpectedAdjacentB2741
  intro K b d dc center O A raw a C δ N da F cube CS dCS wedge flux periodRead annulus q hO hA
    hAnn hRaw hRawNonnegative hRawInt hC hδ hQ hWin hStokes t ht U g h hU hSub hP hg hh hInv hSU
  have hBound := (the_same_annular_curvature_controls_its_actual_chern_simons_jumps
    center O A raw a C δ N hO hA hAnn hRaw hRawNonnegative hRawInt hC hδ hQ hWin hStokes).2 t ht
  have hEach (j : Fin N) :
      ∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (k : ℤ),
        (∀ p : S3, gaugeRead center (Real.exp (t j)) (g j) p = (f p : E4)) ∧
        integralSingularHomologyMap 3 (⟨f, hf.continuous⟩ : ContinuousMap S3 S3) =
          k • (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
        periodRead (t j) = (k : ℝ) + ambientConnNativeRead center (Real.exp (t j))
          (gaugeAmbient A (g j) (h j)) := by
    let r := Real.exp (t j)
    obtain ⟨f, hf, hgauge, k, hk, _⟩ :=
      the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period
        center r (U j) A (g j) (h j) (Real.exp_pos _) (hU j) (hP j)
        (fun i => (hA i).mono (hSub j)) (hg j) (hh j) (hInv j) (hSU j)
    exact ⟨f, hf, k, hgauge, hk.1, hk.2.2⟩
  choose f hf k hgauge hDegree hPeriod using hEach
  refine ⟨f, hf, k, hgauge, hDegree, hPeriod, ?_⟩
  intro i j hij
  rw [← hPeriod j, ← hPeriod i]
  exact hBound i j hij


open Matrix
open scoped BigOperators
set_option autoImplicit false

private def evalAlt3Coords (W : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (v w z : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, v i * w j * z k * W i j k

private def dualAlt3Coords (W : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![W 1 2 3, -W 0 2 3, W 0 1 3, -W 0 1 2]

private theorem evalAlt3Coords_eq_det (W : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h12 : ∀ i j k, W i j k = -W j i k)
    (h23 : ∀ i j k, W i j k = -W i k j)
    (v w z : Fin 4 → ℝ) :
    evalAlt3Coords W v w z =
      (Matrix.of (fun i j : Fin 4 => (![dualAlt3Coords W i, v i, w i, z i] : Fin 4 → ℝ) j)).det := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i j : Fin 4 => (![dualAlt3Coords W i, v i, w i, z i] : Fin 4 → ℝ) j)
  change evalAlt3Coords W v w z = M.det
  have hSame12 (i j : Fin 4) : W i i j = 0 := by linarith only [h12 i i j]
  have hSame23 (i j : Fin 4) : W i j j = 0 := by linarith only [h23 i j j]
  have hSame13 (i j : Fin 4) : W i j i = 0 := by rw [h12 i j i, hSame23 j i, neg_zero]
  have hP021 : W 0 2 1 = -W 0 1 2 := by
    rw [h23 0 2 1]
  have hP031 : W 0 3 1 = -W 0 1 3 := by
    rw [h23 0 3 1]
  have hP032 : W 0 3 2 = -W 0 2 3 := by
    rw [h23 0 3 2]
  have hP102 : W 1 0 2 = -W 0 1 2 := by
    rw [h12 1 0 2]
  have hP103 : W 1 0 3 = -W 0 1 3 := by
    rw [h12 1 0 3]
  have hP120 : W 1 2 0 = W 0 1 2 := by
    rw [h23 1 2 0, h12 1 0 2, neg_neg]
  have hP130 : W 1 3 0 = W 0 1 3 := by
    rw [h23 1 3 0, h12 1 0 3, neg_neg]
  have hP132 : W 1 3 2 = -W 1 2 3 := by
    rw [h23 1 3 2]
  have hP201 : W 2 0 1 = W 0 1 2 := by
    rw [h12 2 0 1, h23 0 2 1, neg_neg]
  have hP203 : W 2 0 3 = -W 0 2 3 := by
    rw [h12 2 0 3]
  have hP210 : W 2 1 0 = -W 0 1 2 := by
    rw [h12 2 1 0, h23 1 2 0, h12 1 0 2, neg_neg]
  have hP213 : W 2 1 3 = -W 1 2 3 := by
    rw [h12 2 1 3]
  have hP230 : W 2 3 0 = W 0 2 3 := by
    rw [h23 2 3 0, h12 2 0 3, neg_neg]
  have hP231 : W 2 3 1 = W 1 2 3 := by
    rw [h23 2 3 1, h12 2 1 3, neg_neg]
  have hP301 : W 3 0 1 = W 0 1 3 := by
    rw [h12 3 0 1, h23 0 3 1, neg_neg]
  have hP302 : W 3 0 2 = W 0 2 3 := by
    rw [h12 3 0 2, h23 0 3 2, neg_neg]
  have hP310 : W 3 1 0 = -W 0 1 3 := by
    rw [h12 3 1 0, h23 1 3 0, h12 1 0 3, neg_neg]
  have hP312 : W 3 1 2 = W 1 2 3 := by
    rw [h12 3 1 2, h23 1 3 2, neg_neg]
  have hP320 : W 3 2 0 = -W 0 2 3 := by
    rw [h12 3 2 0, h23 2 3 0, h12 2 0 3, neg_neg]
  have hP321 : W 3 2 1 = -W 1 2 3 := by
    rw [h12 3 2 1, h23 2 3 1, h12 2 1 3, neg_neg]
  have hMinor0 :
      M.submatrix (0 : Fin 4).succAbove Fin.succ =
        !![v 1, w 1, z 1;
          v 2, w 2, z 2;
          v 3, w 3, z 3] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hMinor1 :
      M.submatrix (1 : Fin 4).succAbove Fin.succ =
        !![v 0, w 0, z 0;
          v 2, w 2, z 2;
          v 3, w 3, z 3] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hMinor2 :
      M.submatrix (2 : Fin 4).succAbove Fin.succ =
        !![v 0, w 0, z 0;
          v 1, w 1, z 1;
          v 3, w 3, z 3] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hMinor3 :
      M.submatrix (3 : Fin 4).succAbove Fin.succ =
        !![v 0, w 0, z 0;
          v 1, w 1, z 1;
          v 2, w 2, z 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four, hMinor0, hMinor1, hMinor2, hMinor3]
  simp [evalAlt3Coords, Fin.sum_univ_four, M, dualAlt3Coords, Matrix.det_fin_three,
    hSame12, hSame23, hSame13, hP021, hP031, hP032, hP102, hP103, hP120, hP130, hP132, hP201, hP203, hP210, hP213, hP230, hP231, hP301, hP302, hP310, hP312, hP320, hP321]
  ring

private theorem det_updateCol_zero_eq_dot_of_orthogonal_pos
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hOrth : M.transpose * M = 1) (hDet : M.det = 1)
    (q : Fin 4 → ℝ) :
    (M.updateCol 0 q).det = ∑ i : Fin 4, M i 0 * q i := by
  let α := M.transpose *ᵥ q
  have hOrth' : M * M.transpose = 1 := (mul_eq_one_comm).mp hOrth
  have hRecover : M *ᵥ α = q := by
    change M *ᵥ (M.transpose *ᵥ q) = q
    rw [Matrix.mulVec_mulVec, hOrth', Matrix.one_mulVec]
  have hVector : q = fun k => ∑ i : Fin 4, α i • M k i := by
    funext k
    simpa only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm] using (congrFun hRecover k).symm
  rw [show (M.updateCol 0 q).det = (α 0) • M.det by
    conv_lhs => rw [hVector, Matrix.det_updateCol_sum]]
  change ((M.transpose *ᵥ q) 0) • M.det = _
  simp [hDet, Matrix.mulVec, dotProduct]


private def connEval (A : Fin 4 → Matrix2) (u : Fin 4 → ℝ) : Matrix2 :=
  ∑ i : Fin 4, u i • A i

private def derivativeEval (D : Fin 4 → Fin 4 → Matrix2)
    (u v : Fin 4 → ℝ) : Matrix2 :=
  ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • D i j

private def scalarPair (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (i j k : Fin 4) : ℝ := (Matrix.trace (A i * D j k)).re

private def scalarTriple (A : Fin 4 → Matrix2) (i j k : Fin 4) : ℝ :=
  (Matrix.trace (A i * A j * A k)).re

private def pullbackPair (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (u v w : Fin 4 → ℝ) : ℝ :=
  (Matrix.trace (connEval A u * derivativeEval D v w)).re

private def pullbackTriple (A : Fin 4 → Matrix2) (u v w : Fin 4 → ℝ) : ℝ :=
  (Matrix.trace (connEval A u * connEval A v * connEval A w)).re

private def evalAlt3Linear (u v w : Fin 4 → ℝ) : (Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun W := evalAlt3Coords W u v w
  map_add' x y := by simp [evalAlt3Coords, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [evalAlt3Coords, smul_eq_mul, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem eval_swap12 (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (fun i j k => F j i k) u v w = evalAlt3Coords F v u w := by
  unfold evalAlt3Coords
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem eval_swap23 (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (fun i j k => F i k j) u v w = evalAlt3Coords F u w v := by
  unfold evalAlt3Coords
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem eval_cycleLeft (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (fun i j k => F j k i) u v w = evalAlt3Coords F v w u := by
  rw [eval_swap12 (fun i j k => F i k j), eval_swap23]

private theorem eval_cycleRight (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (fun i j k => F k i j) u v w = evalAlt3Coords F w u v := by
  rw [eval_swap23 (fun i j k => F j i k), eval_swap12]

private theorem eval_swap13 (F : Fin 4 → Fin 4 → Fin 4 → ℝ) (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (fun i j k => F k j i) u v w = evalAlt3Coords F w v u := by
  rw [eval_swap12 (fun i j k => F k i j), eval_cycleRight]

private theorem eval_scalarPair (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (scalarPair A D) u v w = pullbackPair A D u v w := by
  change _ = Complex.reCLM (Matrix.trace (connEval A u * derivativeEval D v w))
  simp only [evalAlt3Coords, scalarPair, connEval, derivativeEval, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    map_sum, map_smul, smul_eq_mul, Complex.reCLM_apply, mul_assoc]
  simpa only [evalAlt3Coords, scalarPair, mul_assoc] using
    (eval_cycleRight (scalarPair A D) v w u).symm

private theorem eval_scalarTriple (A : Fin 4 → Matrix2) (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (scalarTriple A) u v w = pullbackTriple A u v w := by
  change _ = Complex.reCLM (Matrix.trace (connEval A u * connEval A v * connEval A w))
  simp only [evalAlt3Coords, scalarTriple, connEval, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    map_sum, map_smul, smul_eq_mul, Complex.reCLM_apply, mul_assoc]
  simpa only [evalAlt3Coords, scalarTriple, mul_assoc] using
    (eval_swap13 (scalarTriple A) w v u).symm

private theorem pair_last_skew (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (hD : ∀ i j, D i j = -D j i) (i j k : Fin 4) :
    scalarPair A D i j k = -scalarPair A D i k j := by
  rw [scalarPair, hD j k, mul_neg, Matrix.trace_neg, Complex.neg_re, scalarPair]

private def alternatingScalarCS (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (i j k : Fin 4) : ℝ :=
  scalarPair A D i j k + scalarPair A D j k i + scalarPair A D k i j +
    (2 / 3 : ℝ) * (scalarTriple A i j k + scalarTriple A j k i + scalarTriple A k i j -
      scalarTriple A i k j - scalarTriple A k j i - scalarTriple A j i k)

private theorem alternatingScalarCS_h12 (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (hD : ∀ i j, D i j = -D j i) (i j k : Fin 4) :
    alternatingScalarCS A D i j k = -alternatingScalarCS A D j i k := by
  unfold alternatingScalarCS
  rw [pair_last_skew A D hD j i k, pair_last_skew A D hD i k j, pair_last_skew A D hD k j i]
  ring

private theorem alternatingScalarCS_h23 (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (hD : ∀ i j, D i j = -D j i) (i j k : Fin 4) :
    alternatingScalarCS A D i j k = -alternatingScalarCS A D i k j := by
  unfold alternatingScalarCS
  rw [pair_last_skew A D hD i k j, pair_last_skew A D hD k j i, pair_last_skew A D hD j i k]
  ring

private theorem eval_alternatingScalarCS (A : Fin 4 → Matrix2) (D : Fin 4 → Fin 4 → Matrix2)
    (u v w : Fin 4 → ℝ) :
    evalAlt3Coords (alternatingScalarCS A D) u v w =
      pullbackPair A D u v w + pullbackPair A D v w u + pullbackPair A D w u v +
        (2 / 3 : ℝ) * (pullbackTriple A u v w + pullbackTriple A v w u + pullbackTriple A w u v -
          pullbackTriple A u w v - pullbackTriple A w v u - pullbackTriple A v u w) := by
  let L := evalAlt3Linear u v w
  let P := scalarPair A D
  let T := scalarTriple A
  change L (alternatingScalarCS A D) = _
  have hf : alternatingScalarCS A D =
      P + (fun i j k => P j k i) + (fun i j k => P k i j) +
        (2 / 3 : ℝ) • (T + (fun i j k => T j k i) + (fun i j k => T k i j) -
          (fun i j k => T i k j) - (fun i j k => T k j i) - (fun i j k => T j i k)) := rfl
  rw [hf]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  change evalAlt3Coords P u v w + evalAlt3Coords (fun i j k => P j k i) u v w +
    evalAlt3Coords (fun i j k => P k i j) u v w + (2 / 3 : ℝ) *
      (evalAlt3Coords T u v w + evalAlt3Coords (fun i j k => T j k i) u v w +
       evalAlt3Coords (fun i j k => T k i j) u v w - evalAlt3Coords (fun i j k => T i k j) u v w -
       evalAlt3Coords (fun i j k => T k j i) u v w - evalAlt3Coords (fun i j k => T j i k) u v w) = _
  rw [eval_cycleLeft P u v w, eval_cycleRight P u v w, eval_cycleLeft T u v w,
    eval_cycleRight T u v w, eval_swap23 T u v w, eval_swap13 T u v w, eval_swap12 T u v w]
  simp only [P, T, eval_scalarPair, eval_scalarTriple]


def SmoothNativePositiveFrame (M : S3 → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ p, (M p).transpose * M p = 1) ∧ (∀ p, (M p).det = 1) ∧
  (∀ p i, M p i 0 = (p : E4) i)

private def scaledFrameVec (M : S3 → Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ)
    (p : S3) (i : Fin 3) : Fin 4 → ℝ := fun k => r * M p k i.succ

private def beforeSkew (B : Fin 4 → E4 → Matrix2) (x : E4) (i j : Fin 4) : Matrix2 :=
  fderiv ℝ (B j) x (basis4 i)

def sameSmoothTangentConnectionRows (M : S3 → Matrix (Fin 4) (Fin 4) ℝ)
    (center : E4) (r : ℝ) (B : Fin 4 → E4 → Matrix2) (i : Fin 3) (p : S3) : Matrix2 :=
  connEval (fun k => B k (center + r • (p : E4))) (scaledFrameVec M r p i)

def sameSmoothTangentDerivativeRows (M : S3 → Matrix (Fin 4) (Fin 4) ℝ)
    (center : E4) (r : ℝ) (B : Fin 4 → E4 → Matrix2) (i j : Fin 3) (p : S3) : Matrix2 :=
  derivativeEval (beforeSkew B (center + r • (p : E4))) (scaledFrameVec M r p i) (scaledFrameVec M r p j)

def sameSmoothThreeRowCSDensity (P : Fin 3 → S3 → Matrix2)
    (J : Fin 3 → Fin 3 → S3 → Matrix2) (p : S3) : ℝ :=
  let dP := fun i j => J i j p - J j i p
  let cube :=
    P 0 p * P 1 p * P 2 p + P 1 p * P 2 p * P 0 p + P 2 p * P 0 p * P 1 p -
    P 0 p * P 2 p * P 1 p - P 2 p * P 1 p * P 0 p - P 1 p * P 0 p * P 2 p
  (Matrix.trace (P 0 p * dP 1 2 + P 1 p * dP 2 0 + P 2 p * dP 0 1 +
    (2 / 3 : ℂ) • cube)).re / (8 * Real.pi ^ 2)

private theorem derivativeEval_swap (D : Fin 4 → Fin 4 → Matrix2) (u v : Fin 4 → ℝ) :
    derivativeEval D v u = derivativeEval (fun i j => D j i) u v := by
  unfold derivativeEval
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

private theorem derivativeEval_sub (D D' : Fin 4 → Fin 4 → Matrix2) (u v : Fin 4 → ℝ) :
    derivativeEval (fun i j => D i j - D' i j) u v =
      derivativeEval D u v - derivativeEval D' u v := by
  simp only [derivativeEval, smul_sub, Finset.sum_sub_distrib]

private theorem scalar_two_thirds (z : ℂ) :
    ((2 / 3 : ℂ) • z).re = (2 / 3 : ℝ) * z.re := by
  change ((2 / 3 : ℂ) * z).re = _
  rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem alternatingScalarCS_eq_coeff (B : Fin 4 → E4 → Matrix2)
    (x : E4) (i j k : Fin 4) :
    alternatingScalarCS (fun m => B m x) (fun a b => ambientConnExterior B a b x) i j k =
      (ambientConnCS B i j k x).re := by
  simp only [ambientConnCS, ambientConnCube, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Complex.add_re, Complex.sub_re, scalar_two_thirds, alternatingScalarCS, scalarTriple, scalarPair]

private theorem evalAlt3Coords_scale (W : Fin 4 → Fin 4 → Fin 4 → ℝ) (r : ℝ)
    (u v w : Fin 4 → ℝ) :
    evalAlt3Coords W (fun i => r * u i) (fun i => r * v i) (fun i => r * w i) =
      r ^ 3 * evalAlt3Coords W u v w := by
  simp only [evalAlt3Coords, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem the_same_smooth_ambient_connection_has_its_actual_positive_tangent_cs_density
    (M : S3 → Matrix (Fin 4) (Fin 4) ℝ) (hM : SmoothNativePositiveFrame M)
    (center : E4) (r : ℝ) (B : Fin 4 → E4 → Matrix2) (p : S3) :
    sameSmoothThreeRowCSDensity (sameSmoothTangentConnectionRows M center r B)
      (sameSmoothTangentDerivativeRows M center r B) p =
      ambientConnNativeDensity center r B p := by
  let x := center + r • (p : E4)
  let X := fun m : Fin 4 => B m x
  let D := fun i j : Fin 4 => ambientConnExterior B i j x
  let W := alternatingScalarCS X D
  let u := fun k : Fin 4 => M p k 1
  let v := fun k : Fin 4 => M p k 2
  let w := fun k : Fin 4 => M p k 3
  let U := scaledFrameVec M r p 0
  let V := scaledFrameVec M r p 1
  let Z := scaledFrameVec M r p 2
  have hD : ∀ i j, D i j = -D j i := by
    intro i j
    exact (neg_sub _ _).symm
  have hSkew (s t : Fin 4 → ℝ) :
      derivativeEval (beforeSkew B x) s t - derivativeEval (beforeSkew B x) t s =
      derivativeEval D s t := by
    rw [derivativeEval_swap (beforeSkew B x) s t, ← derivativeEval_sub]
    rfl
  have hPhysical :
      sameSmoothThreeRowCSDensity (sameSmoothTangentConnectionRows M center r B)
        (sameSmoothTangentDerivativeRows M center r B) p =
      evalAlt3Coords W U V Z / (8 * Real.pi ^ 2) := by
    unfold sameSmoothThreeRowCSDensity sameSmoothTangentConnectionRows sameSmoothTangentDerivativeRows
    dsimp only
    change (Matrix.trace (
      connEval X U * (derivativeEval (beforeSkew B x) V Z - derivativeEval (beforeSkew B x) Z V) +
      connEval X V * (derivativeEval (beforeSkew B x) Z U - derivativeEval (beforeSkew B x) U Z) +
      connEval X Z * (derivativeEval (beforeSkew B x) U V - derivativeEval (beforeSkew B x) V U) +
      (2 / 3 : ℂ) • (connEval X U * connEval X V * connEval X Z +
       connEval X V * connEval X Z * connEval X U + connEval X Z * connEval X U * connEval X V -
       connEval X U * connEval X Z * connEval X V - connEval X Z * connEval X V * connEval X U -
       connEval X V * connEval X U * connEval X Z))).re / (8 * Real.pi ^ 2) = _
    rw [hSkew, hSkew, hSkew, eval_alternatingScalarCS X D]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Complex.add_re,
      Complex.sub_re, scalar_two_thirds, pullbackTriple, pullbackPair]
  have hOrient :
      (Matrix.of (fun i j : Fin 4 => (![dualAlt3Coords W i, u i, v i, w i] : Fin 4 → ℝ) j)) =
        (M p).updateCol 0 (dualAlt3Coords W) := by
    ext i j
    fin_cases j <;> simp [u, v, w]
  have hRows : evalAlt3Coords W u v w = ∑ i : Fin 4, (p : E4) i * dualAlt3Coords W i := by
    rw [evalAlt3Coords_eq_det W (alternatingScalarCS_h12 X D hD) (alternatingScalarCS_h23 X D hD),
      hOrient, det_updateCol_zero_eq_dot_of_orthogonal_pos (M p) (hM.1 p) (hM.2.1 p)]
    simp only [hM.2.2]
  rw [hPhysical]
  change evalAlt3Coords W (fun i => r * u i) (fun i => r * v i) (fun i => r * w i) /
    (8 * Real.pi ^ 2) = _
  rw [evalAlt3Coords_scale, hRows]
  let flux : Fin 4 → ℂ :=
    ![ambientConnCS B 1 2 3 x, -ambientConnCS B 0 2 3 x,
      ambientConnCS B 0 1 3 x, -ambientConnCS B 0 1 2 x]
  have hFlux (i : Fin 4) : dualAlt3Coords W i = (flux i).re := by
    fin_cases i
    · exact alternatingScalarCS_eq_coeff B x 1 2 3
    · change -W 0 2 3 = (-ambientConnCS B 0 2 3 x).re
      simpa only [Complex.neg_re] using congrArg Neg.neg (alternatingScalarCS_eq_coeff B x 0 2 3)
    · exact alternatingScalarCS_eq_coeff B x 0 1 3
    · change -W 0 1 2 = (-ambientConnCS B 0 1 2 x).re
      simpa only [Complex.neg_re] using congrArg Neg.neg (alternatingScalarCS_eq_coeff B x 0 1 2)
  change (r ^ 3 * ∑ i : Fin 4, (p : E4) i * dualAlt3Coords W i) / (8 * Real.pi ^ 2) =
    (r ^ 3 * ∑ i : Fin 4, (p : E4) i * (flux i).re) / (8 * Real.pi ^ 2)
  simp only [hFlux]


def ExpectedSmoothCoulombB2741 : Prop :=
  ∀ (M : S3 → Matrix (Fin 4) (Fin 4) ℝ), SmoothNativePositiveFrame M →
    (∀ i j, Continuous (fun p : S3 => M p i j)) →
    ∀ (center : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → Matrix2) (g h : E4 → Matrix2),
      0 < r → IsOpen O → (∀ p : S3, center + r • (p : E4) ∈ O) →
      (∀ i, ContDiffOn ℝ ∞ (A i) O) → ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
      (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
      (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      ∀ (U V : S3 → ℝ) (C e : ℝ),
        let B := gaugeAmbient A g h
        let P := sameSmoothTangentConnectionRows M center r B
        let J := sameSmoothTangentDerivativeRows M center r B
        let μ := sphereSurfaceMeasure
        (∀ x, 0 ≤ U x ∧ 0 ≤ V x) →
        (∀ x i p q, ‖P i x p q‖ ≤ U x) → (∀ x i j p q, ‖J i j x p q‖ ≤ V x) →
        MemLp U 2 μ → MemLp V 2 μ → Integrable (fun x => U x ^ 3) μ →
        0 ≤ C → 0 ≤ e → e ≤ 1 →
        (∫ x, U x ^ 2 ∂μ) ≤ (C * e) ^ 2 →
        (∫ x, V x ^ 2 ∂μ) ≤ (C * e) ^ 2 →
        (∫ x, U x ^ 3 ∂μ) ≤ (C * e) ^ 3 →
        ∃ (f : S3 → S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (k : ℤ),
          (∀ p : S3, gaugeRead center r g p = (f p : E4)) ∧
          integralSingularHomologyMap 3 (⟨f, hf.continuous⟩ : ContinuousMap S3 S3) =
            k • (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
          ambientConnNativeRead center r B - ambientConnNativeRead center r A = -(k : ℝ) ∧
          |ambientConnNativeRead center r A - (k : ℝ)| ≤
            ((24 * C ^ 2 + 32 * C ^ 3) / (8 * Real.pi ^ 2)) * e ^ 2

set_option maxHeartbeats 900000 in
theorem the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound :
    ExpectedSmoothCoulombB2741 := by
  unfold ExpectedSmoothCoulombB2741
  intro M hM hMcont center r O A g h hr hO hSphere hA hg hh hInv hSU U V C energy
    B P J μ hNonnegative hEntriesA hEntriesJ hLpU hLpV hU3 hC hEnergy hEnergy1 hU2 hV2 hU3Bound
  have hSphereMap : Continuous (fun p : S3 => center + r • (p : E4)) :=
    continuous_const.add (continuous_subtype_val.const_smul r)
  have hB : ∀ i, ContDiffOn ℝ ∞ (B i) O := by
    run_tac do
      let target ← Lean.Elab.Tactic.getMainGoal
      let ctx := (← target.getDecl).lctx
      let get (n : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
        let some d := ctx.findFromUserName? n | throwError "B2741 missing B2731 exact local argument {n}"
        pure d.toExpr
      let a := Lean.mkAppN (Lean.mkConst ``the_same_native_sphere_realizes_its_actual_gauge_cs_boundary_difference)
        (← #[`center, `r, `O, `A, `g, `h, `hO, `hr, `hSphere, `hA, `hg, `hh, `hInv].mapM get)
      target.assign (.proj ``And 0 a)
      Lean.Elab.Tactic.replaceMainGoal []
  have hBcont (i : Fin 4) : Continuous (fun p : S3 => B i (center + r • (p : E4))) :=
    (hB i).continuousOn.comp_continuous hSphereMap hSphere
  have hDerivative (i j : Fin 4) : Continuous (fun p : S3 =>
      beforeSkew B (center + r • (p : E4)) i j) := by
    have hf : ContinuousOn (fun x : E4 => fderiv ℝ (B j) x (basis4 i)) O :=
      ((hB j).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
    exact hf.comp_continuous hSphereMap hSphere
  have hW (i : Fin 3) (m : Fin 4) : Continuous (fun p : S3 => scaledFrameVec M r p i m) :=
    continuous_const.mul (hMcont m i.succ)
  have hP (i : Fin 3) : Continuous (P i) := by
    change Continuous (fun p : S3 => ∑ m : Fin 4,
      scaledFrameVec M r p i m • B m (center + r • (p : E4)))
    apply continuous_finsetSum
    intro m _
    exact continuous_smul.comp ((hW i m).prodMk (hBcont m))
  have hJ (i j : Fin 3) : Continuous (J i j) := by
    change Continuous (fun p : S3 => ∑ m : Fin 4, ∑ n : Fin 4,
      (scaledFrameVec M r p i m * scaledFrameVec M r p j n) • beforeSkew B (center + r • (p : E4)) m n)
    apply continuous_finsetSum
    intro m _
    apply continuous_finsetSum
    intro n _
    have hm : Continuous (fun p : S3 => scaledFrameVec M r p i m * scaledFrameVec M r p j n) :=
      continuous_mul.comp ((hW i m).prodMk (hW j n))
    exact continuous_smul.comp (hm.prodMk (hDerivative m n))
  obtain ⟨f, hf, hGauge, k, hk, _⟩ :=
    the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period
      center r O A g h hr hO hSphere hA hg hh hInv hSU
  let form : S3 → ℝ := fun p =>
    let dP := fun i j : Fin 3 => J i j p - J j i p
    let cube := P 0 p * P 1 p * P 2 p + P 1 p * P 2 p * P 0 p + P 2 p * P 0 p * P 1 p -
      P 0 p * P 2 p * P 1 p - P 1 p * P 0 p * P 2 p - P 2 p * P 1 p * P 0 p
    (Matrix.trace (P 0 p * dP 1 2 + P 1 p * dP 2 0 + P 2 p * dP 0 1 + (2 / 3 : ℂ) • cube)).re /
      (8 * Real.pi ^ 2)
  have hReorder (p : S3) : form p = sameSmoothThreeRowCSDensity P J p := by
    dsimp only [form, sameSmoothThreeRowCSDensity]
    have hSwap (x y z : Matrix2) : x - y - z = x - z - y := by abel
    rw [hSwap (P 0 p * P 1 p * P 2 p + P 1 p * P 2 p * P 0 p + P 2 p * P 0 p * P 1 p -
        P 0 p * P 2 p * P 1 p) (P 1 p * P 0 p * P 2 p) (P 2 p * P 1 p * P 0 p)]
  have hActualRead : ambientConnNativeRead center r B = ∫ p : S3, form p ∂μ := by
    unfold ambientConnNativeRead
    exact integral_congr_ae (Filter.Eventually.of_forall (fun p =>
      (the_same_smooth_ambient_connection_has_its_actual_positive_tangent_cs_density M hM center r B p).symm.trans
        (hReorder p).symm))
  have hAssign : ambientConnNativeRead center r A = (k : ℝ) + ∫ p : S3, form p ∂μ :=
    hk.2.2.trans (congrArg (fun s : ℝ => (k : ℝ) + s) hActualRead)
  let c₀ : ℝ := ambientConnNativeRead center r A
  have hBound : |c₀ - (k : ℝ)| ≤ ((24 * C ^ 2 + 32 * C ^ 3) / (8 * Real.pi ^ 2)) * energy ^ 2 := by
    run_tac do
      let target ← Lean.Elab.Tactic.getMainGoal
      let ctx := (← target.getDecl).lctx
      let get (n : Lean.Name) : Lean.Elab.Tactic.TacticM Lean.Expr := do
        let some d := ctx.findFromUserName? n | throwError "B2741 missing local exact argument {n}"
        pure d.toExpr
      let a := Lean.mkAppN (Lean.mkConst ``the_same_native_sphere_keeps_its_actual_small_coulomb_chern_simons)
        (← #[`P, `J, `U, `V, `hP, `hJ, `hNonnegative, `hEntriesA, `hEntriesJ, `hLpU, `hLpV, `hU3].mapM get)
      let a := Lean.mkAppN (.proj ``And 1 (.proj ``And 1 (.proj ``And 1 a)))
        (← #[`C, `energy, `hC, `hEnergy, `hEnergy1, `hU2, `hV2, `hU3Bound].mapM get)
      let a := Lean.mkAppN (.proj ``And 1 a) (← #[`c₀, `k, `hAssign].mapM get)
      (← Lean.Elab.Tactic.getMainGoal).assign a
      Lean.Elab.Tactic.replaceMainGoal []
  exact ⟨f, hf, k, hGauge, hk.1, hk.2.1, hBound⟩

def ExpectedWholeB2741 : Prop :=
  ExpectedSmoothSphereB2741 ∧ ExpectedAdjacentB2741 ∧ ExpectedSmoothCoulombB2741

theorem the_same_smooth_native_gauge_degree_periods_feed_original_differential_and_coulomb_reads :
    ExpectedWholeB2741 :=
  ⟨the_same_smooth_native_sphere_has_its_actual_signed_integer_cs_period,
   the_actual_original_annular_cs_reads_compare_adjacent_smooth_degree_periods,
   the_same_smooth_gauge_degree_feeds_its_actual_intrinsic_coulomb_read_bound⟩

end KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod
