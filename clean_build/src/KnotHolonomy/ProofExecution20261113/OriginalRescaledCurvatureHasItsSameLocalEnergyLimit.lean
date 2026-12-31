import KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitClassicalFlatASD

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013 MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRescaledCurvatureHasItsSameLocalEnergyLimit

private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

private def minorRead (D : Gram) (j k : Fin 6) : ℝ :=
  D (ASDGeometry.pairFirst j) (ASDGeometry.pairFirst k) *
      D (ASDGeometry.pairSecond j) (ASDGeometry.pairSecond k) -
    D (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond k) *
      D (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst k)

private def fixedWeight (G : Gram) (j k : Fin 6) : ℝ :=
  Real.sqrt G.det * minorRead G⁻¹ j k

private theorem minor_identity (j k : Fin 6) :
    minorRead 1 j k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    norm_num [minorRead, ASDGeometry.pairFirst, ASDGeometry.pairSecond, Matrix.one_apply]

private theorem uniform_weight {X : Type} (P : Set X) (g : ℕ → X → Gram)
    (hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P, ‖g n x - 1‖ ≤ ε)
    (hInv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P, ∀ i j : Fin 4,
      ‖(g n x)⁻¹ i j - (1 : Gram) i j‖ ≤ ε)
    (j k : Fin 6) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P,
      ‖fixedWeight (g n x) j k - (if j = k then 1 else 0)‖ ≤ ε := by
  let inP : Filter (ℕ × X) := atTop ×ˢ 𝓟 P
  have toTendsto {Y : Type} [NormedAddCommGroup Y] (f : ℕ → X → Y) (y : Y)
      (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P, ‖f n x - y‖ ≤ ε) :
      Tendsto (fun p : ℕ × X => f p.1 p.2) inP (𝓝 y) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    apply Filter.eventually_prod_iff.2
    refine ⟨_, hf (ε / 2) (half_pos hε), (· ∈ P), by simp, ?_⟩
    intro n hn x hx
    rw [dist_eq_norm]
    exact (hn x hx).trans_lt (half_lt_self hε)
  have hg := toTendsto g 1 hG
  have hi (a b : Fin 4) :
      Tendsto (fun p : ℕ × X => (g p.1 p.2)⁻¹ a b) inP (𝓝 ((1 : Gram) a b)) :=
    toTendsto (fun n x => (g n x)⁻¹ a b) _ (fun ε hε =>
      (hInv ε hε).mono fun n hn x hx => hn x hx a b)
  have hsqrt : Continuous (fun A : Gram => Real.sqrt A.det) :=
    Real.continuous_sqrt.comp continuous_id.matrix_det
  have hd :
      Tendsto (fun p : ℕ × X => Real.sqrt (g p.1 p.2).det) inP (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, Matrix.det_one, Real.sqrt_one] using
      (hsqrt.continuousAt (x := (1 : Gram))).tendsto.comp hg
  let a := ASDGeometry.pairFirst j
  let b := ASDGeometry.pairSecond j
  let c := ASDGeometry.pairFirst k
  let d := ASDGeometry.pairSecond k
  have hw := hd.mul (((hi a c).mul (hi b d)).sub ((hi a d).mul (hi b c)))
  change Tendsto (fun p : ℕ × X => fixedWeight (g p.1 p.2) j k) inP
    (𝓝 (1 * minorRead 1 j k)) at hw
  rw [one_mul, minor_identity] at hw
  intro ε hε
  obtain ⟨pa, ha, pb, hb, hp⟩ := Filter.eventually_prod_iff.mp (Metric.tendsto_nhds.1 hw ε hε)
  exact ha.mono fun n hn x hx =>
    (by
      have hh := hp hn (Filter.eventually_principal.mp hb x hx)
      simpa only [dist_eq_norm] using hh.le)

private def massFactor {X : Type} [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)

private theorem two_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 6 μ) :
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm f 6 μ).toReal * (massFactor μ).toReal := by
  rw [← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
  · exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf.aestronglyMeasurable

private theorem two_convergence {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {v : X → ℝ} (hf : ∀ n, MemLp (f n) 6 μ) (hv : MemLp v 6 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - v x) 6 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (fun x => f n x - v x) 2 μ).toReal) atTop (𝓝 0) := by
  have hReal : Tendsto (fun n => (eLpNorm (fun x => f n x - v x) 6 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have hUpper := hReal.mul_const (massFactor μ).toReal
  rw [zero_mul] at hUpper
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => two_bound μ ((hf n).sub hv)) hUpper

private theorem product_integral_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, ‖f x * g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  let _ : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simp⟩
  have hInt : Integrable (fun x => f x * g x) μ :=
    memLp_one_iff_integrable.mp (hf.fun_mul hg)
  refine ⟨hInt, ?_⟩
  have hmeas := hInt.aestronglyMeasurable
  rw [integral_norm_eq_lintegral_enorm hmeas, ← eLpNorm_one_eq_lintegral_enorm hmeas, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hf.aestronglyMeasurable
    hg.aestronglyMeasurable

private theorem product_l1_convergence {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : ℕ → X → ℝ} {a b : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : ∀ n, MemLp (g n) 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hs : Tendsto (fun n => (eLpNorm (fun x => f n x - a x) 2 μ).toReal) atTop (𝓝 0))
    (ht : Tendsto (fun n => (eLpNorm (fun x => g n x - b x) 2 μ).toReal) atTop (𝓝 0))
    (B : ℝ) (hB : ∀ n, (eLpNorm (g n) 2 μ).toReal ≤ B) :
    Tendsto (fun n => ∫ x, ‖f n x * g n x - a x * b x‖ ∂μ) atTop (𝓝 0) := by
  have hBound (n : ℕ) :
      (∫ x, ‖f n x * g n x - a x * b x‖ ∂μ) ≤
        (eLpNorm (fun x => f n x - a x) 2 μ).toReal * B +
          (eLpNorm a 2 μ).toReal * (eLpNorm (fun x => g n x - b x) 2 μ).toReal := by
    obtain ⟨hp, bp⟩ := product_integral_bound ((hf n).sub ha) (hg n)
    obtain ⟨hq, bq⟩ := product_integral_bound ha ((hg n).sub hb)
    have hi := (product_integral_bound (hf n) (hg n)).1.sub (product_integral_bound ha hb).1
    calc
      _ ≤ ∫ x, (‖(f n x - a x) * g n x‖ + ‖a x * (g n x - b x)‖) ∂μ := by
        apply integral_mono_ae hi.norm (hp.norm.add hq.norm)
        refine Eventually.of_forall fun x => ?_
        have hv : f n x * g n x - a x * b x =
            (f n x - a x) * g n x + a x * (g n x - b x) := by ring
        change ‖f n x * g n x - a x * b x‖ ≤
          ‖(f n x - a x) * g n x‖ + ‖a x * (g n x - b x)‖
        rw [hv]
        exact norm_add_le _ _
      _ ≤ _ := by
        have hsum := integral_add hp.norm hq.norm
        simp only [Pi.sub_apply] at hsum
        rw [hsum]
        exact add_le_add (bp.trans (mul_le_mul_of_nonneg_left (hB n) ENNReal.toReal_nonneg)) bq
  have hu := (hs.mul_const B).add (ht.const_mul (eLpNorm a 2 μ).toReal)
  simp only [zero_mul, mul_zero, add_zero] at hu
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hBound hu

private theorem weighted_l1 {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f w : ℕ → X → ℝ} {a : X → ℝ} (r : ℝ)
    (hf : ∀ n, Integrable (f n) μ) (ha : Integrable a μ)
    (hconv : Tendsto (fun n => ∫ x, ‖f n x - a x‖ ∂μ) atTop (𝓝 0))
    (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖w n x - r‖ ≤ ε) :
    (∀ᶠ n in atTop, Integrable (fun x => w n x * f n x) μ) ∧
    Tendsto (fun n => ∫ x, ‖w n x * f n x - r * a x‖ ∂μ) atTop (𝓝 0) := by
  let B := ‖r‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖w n x‖ ≤ B := by
    filter_upwards [hclose 1 zero_lt_one] with n hn
    filter_upwards [hn] with x hx
    calc
      ‖w n x‖ = ‖w n x - r + r‖ := by rw [sub_add_cancel]
      _ ≤ ‖w n x - r‖ + ‖r‖ := norm_add_le _ _
      _ ≤ B := by dsimp only [B]; linarith
  have hInt : ∀ᶠ n in atTop, Integrable (fun x => w n x * f n x) μ := by
    filter_upwards [hb] with n hn
    apply ((hf n).norm.const_mul B).mono' ((hw n).mul (hf n).aestronglyMeasurable)
    filter_upwards [hn] with x hx
    change ‖w n x * f n x‖ ≤ B * ‖f n x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hInt, Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  let I := ∫ x, ‖a x‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (2 * (I + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδI : δ * I ≤ ε / 2 := by
    have hstep := mul_le_mul_of_nonneg_left (show I ≤ I + 1 by linarith) hδ.le
    refine hstep.trans_eq ?_
    dsimp only [δ]
    field_simp [show I + 1 ≠ 0 by positivity]
  have hprod := hconv.const_mul B
  rw [mul_zero] at hprod
  have hsmall := Metric.tendsto_nhds.1 hprod (ε / 2) (half_pos hε)
  filter_upwards [hb, hInt, hclose δ hδ, hsmall] with n hn hi hd hsmalln
  have hEst :
      (∫ x, ‖w n x * f n x - r * a x‖ ∂μ) ≤
        B * (∫ x, ‖f n x - a x‖ ∂μ) + δ * I := by
    have h1 : Integrable (fun x => B * ‖f n x - a x‖) μ :=
      ((hf n).sub ha).norm.const_mul B
    have h2 := ha.norm.const_mul δ
    calc
      _ ≤ ∫ x, (B * ‖f n x - a x‖ + δ * ‖a x‖) ∂μ := by
        apply integral_mono_ae (hi.sub (ha.const_mul r)).norm (h1.add h2)
        filter_upwards [hn, hd] with x hnx hdx
        have hsplit : w n x * f n x - r * a x =
            w n x * (f n x - a x) + (w n x - r) * a x := by ring
        change ‖w n x * f n x - r * a x‖ ≤ B * ‖f n x - a x‖ + δ * ‖a x‖
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hnx (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hdx (norm_nonneg _))
      _ = _ := by rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hnsmall : B * (∫ x, ‖f n x - a x‖ ∂μ) < ε / 2 := by
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hsmalln)
  linarith

private theorem finite_integrable_l1 {X ι : Type} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    {f : ℕ → ι → X → ℝ} {a : ι → X → ℝ}
    (hf : ∀ i, ∀ᶠ n in atTop, Integrable (f n i) μ) (ha : ∀ i, Integrable (a i) μ)
    (hc : ∀ i, Tendsto (fun n => ∫ x, ‖f n i x - a i x‖ ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => ∑ i, a i x) μ ∧
    (∀ᶠ n in atTop, Integrable (fun x => ∑ i, f n i x) μ) ∧
    Tendsto (fun n => ∫ x, ‖(∑ i, f n i x) - ∑ i, a i x‖ ∂μ) atTop (𝓝 0) := by
  classical
  have hAll := Filter.eventually_all.mpr hf
  have haS : Integrable (fun x => ∑ i, a i x) μ := integrable_finsetSum _ fun i _ => ha i
  have hfS : ∀ᶠ n in atTop, Integrable (fun x => ∑ i, f n i x) μ :=
    hAll.mono fun n hn => integrable_finsetSum _ fun i _ => hn i
  have hBound :
      ∀ᶠ n in atTop, (∫ x, ‖(∑ i, f n i x) - ∑ i, a i x‖ ∂μ) ≤
        ∑ i, ∫ x, ‖f n i x - a i x‖ ∂μ := by
    filter_upwards [hAll, hfS] with n hn hsum
    have hterm (i : ι) : Integrable (fun x => ‖f n i x - a i x‖) μ :=
      ((hn i).sub (ha i)).norm
    rw [← integral_finsetSum _ (fun i _ => hterm i)]
    apply integral_mono_ae (hsum.sub haS).norm (integrable_finsetSum _ fun i _ => hterm i)
    refine Eventually.of_forall fun x => ?_
    change ‖(∑ i, f n i x) - ∑ i, a i x‖ ≤ ∑ i, ‖f n i x - a i x‖
    rw [← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  have hUpper : Tendsto (fun n => ∑ i, ∫ x, ‖f n i x - a i x‖ ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hc i)
  exact ⟨haS, hfS, squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    hBound hUpper⟩

private theorem exact_local_mass {X : Type} [MeasurableSpace X] {μ ν : Measure X} (hle : ν ≤ μ)
    {f : ℕ → X → ℝ} {a : X → ℝ} (hf : ∀ᶠ n in atTop, Integrable (f n) μ)
    (ha : Integrable a μ)
    (hconv : Tendsto (fun n => ∫ x, ‖f n x - a x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 (∫ x, a x ∂ν)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hf, Metric.tendsto_nhds.1 hconv ε hε] with n hn hsmall
  rw [dist_eq_norm, ← integral_sub (hn.mono_measure hle) (ha.mono_measure hle)]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hInt := (hn.sub ha).norm
  have hc := integral_mono_measure hle (Eventually.of_forall fun _ => norm_nonneg _) hInt
  exact hc.trans_lt (lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hsmall))


private def recordBoundary (label : String) : IO Unit :=
  IO.eprintln ("B931:" ++ label ++ ":NOT_PASS")

#eval recordBoundary "EXACT_SAME_B503_SUBSEQUENCE_BEGIN"

theorem the_same_actual_rescaled_curvature_has_its_local_physical_energy_limit :
let μ : Measure E4 := volume;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let b := fun a : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) a : Fin 6);
  let h := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : G4);
  let A := fun j : Fin 4 => S (Pi.single j (1 : ℝ));
  let dφ := fun (φ : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ φ x (basis i);
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  let WD := fun (j : Fin 4) (a aD : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => aD x * φ x) μK ∧
      Integrable (fun x : E4 => a x * dφ φ j x) μK ∧
      (∫ x : E4, aD x * φ x ∂μK) = -(∫ x : E4, a x * dφ φ j x ∂μK);
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ) (M_u M_J M_ζ : ℝ),
    0 ≤ M_u → 0 ≤ M_J → 0 ≤ M_ζ →
  let qFlat := fun (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) =>
    Fin.cases (0 : ℝ) (fun r : Fin 3 =>
      ∑ k : Fin 6, ((if k = b r then 1 else 0) + h (1 : G4) (b r) k) *
        (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a;
  let F := fun (a : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
        (c : Fin m) (k : Fin 6) (x : E4) =>
    J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
    J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
    ∑ d : Fin m, ∑ e : Fin m,
      κ c d e * a d (ASDGeometry.pairFirst k) x * a e (ASDGeometry.pairSecond k) x;
  ∀ (u : ℕ → Fin m → Fin 4 → E4 → ℝ) (J : ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ))
    (g : ℕ → E4 → G4) (ρ : ℕ → ℝ) (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ)
    (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = u n c i x) →
    (∀ n c i (x : K), ‖v n c i x‖ ≤ M_u) →
    (∀ c i (x : K), ‖l c i x‖ ≤ M_u) →
    (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (l c i))) →
    (∀ n c j i, MemLp (J n c j i) 6 μK ∧ (eLpNorm (J n c j i) 6 μK).toReal ≤ M_J) →
    (∀ n c j i, WD j (u n c i) (J n c j i)) →
    (∀ n, Measurable (g n)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x - 1‖ ≤ ε) →
    Tendsto ρ atTop (𝓝 0) →
    (∀ n c k, MemLp (ζ n c k) ⊤ μK) →
    (∀ n c k, ∀ᵐ x ∂μK, ‖ζ n c k x‖ ≤ ρ n ^ 2 * M_ζ) →
    (∀ n, ∀ᵐ x ∂μK, ∀ (c : Fin m) (a : Fin 3),
      (1 / 2 : ℝ) * (F (u n) (J n) c (b a) x +
        ∑ k : Fin 6, h (g n x) (b a) k * F (u n) (J n) c k x) = ζ n c (b a) x) →
    (∀ n j i, AEStronglyMeasurable (fun x : E4 => (g n x)⁻¹ j i) μK) →
    (∀ n j i k, AEStronglyMeasurable (fun x : E4 => Γ n x j i k) μK) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4,
      ‖(g n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k : Fin 4,
      ‖Γ n x j i k‖ ≤ ε) →
    (∀ n, ∀ᵐ x ∂μK, ∀ c : Fin m,
      -(∑ j : Fin 4, ∑ i : Fin 4, (g n x)⁻¹ j i *
        (J n c j i x - ∑ k : Fin 4, Γ n x j i k * u n c k x)) = 0) →
    ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ∀ (P : Set E4), IsCompact P → P ⊆ O →
    (∀ x ∈ P, χ x = 1 ∧ ∀ j, dφ χ j x = 0) →
    ∀ (U : Set E4) (θ : E4 → ℝ), IsOpen U → P ⊆ U → U ⊆ O →
    (∀ x ∈ U, χ x = 1 ∧ ∀ j, dφ χ j x = 0) →
    ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
    (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, dφ θ j x = 0) →
    let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
      @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => l c i ⟨x, hx⟩) (fun _ => 0);
    ∃ (s : ℕ → ℕ) (JLim : Fin m → Fin 4 → Fin 4 → L) (M_F : ℝ),
      StrictMono s ∧ 0 ≤ M_F ∧
      (∀ c i, Tendsto (fun n => v (s n) c i) atTop (𝓝 (l c i))) ∧
      (∀ c j i, MemLp (fun x : E4 => JLim c j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => JLim c j i x) 6 μK).toReal ≤ M_J ∧
        WD j (uLim c i) (fun x : E4 => JLim c j i x)) ∧
      let FLim := F uLim (fun c j i x => JLim c j i x);
      (∀ n c k, MemLp (F (u (s n)) (J (s n)) c k) 6 μK ∧
        (eLpNorm (F (u (s n)) (J (s n)) c k) 6 μK).toReal ≤ M_F) ∧
      (∀ c k, MemLp (FLim c k) 6 μK ∧ (eLpNorm (FLim c k) 6 μK).toReal ≤ M_F) ∧
      (∀ (c : Fin m) (k : Fin 6) (ψ : E4 → ℝ), MemLp ψ ((6 : ℝ≥0∞) / 5) μK →
        Tendsto (fun n => ∫ x : E4, F (u (s n)) (J (s n)) c k x * ψ x ∂μK) atTop
          (𝓝 (∫ x : E4, FLim c k x * ψ x ∂μK))) ∧
      (∀ᵐ x ∂μK, ∀ (c : Fin m) (k : Fin 6), FLim c k x + FLim c (ASDGeometry.complementaryPair k) x = 0) ∧
      (∀ c : Fin m, ∀ᵐ x ∂(μ.restrict O), (∑ i : Fin 4, JLim c i i x) = 0) ∧
      (∀ᵐ x ∂(μ.restrict O), ∀ (c : Fin m) (a : Fin 4),
        (∑ j : Fin 4, ∑ i : Fin 4, A j a i * JLim c j i x) =
          -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
            qFlat c a d j e i * uLim d j x * uLim e i x)) ∧
      (∀ c i, Tendsto (fun n : ℕ => eLpNorm
        (fun x : E4 => χ x * (u (s n) c i x - uLim c i x)) 6 μ) atTop (𝓝 0)) ∧
      (∀ c j i, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        (χ x * J (s n) c j i x + dφ χ j x * u (s n) c i x) -
          (χ x * JLim c j i x + dφ χ j x * uLim c i x)) 6 μ) atTop (𝓝 0)) ∧
      (∀ n c k, MemLp (F (u (s n)) (J (s n)) c k) 6 (μ.restrict P)) ∧
      (∀ c k, MemLp (FLim c k) 6 (μ.restrict P)) ∧
      (∀ c k, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        F (u (s n)) (J (s n)) c k x - FLim c k x) 6 (μ.restrict P)) atTop (𝓝 0)) ∧
      ∃ W : Fin m → Fin 4 → E4 → ℝ,
        (∀ c i, ContDiff ℝ 1 (W c i)) ∧
        (∀ c i, W c i =ᵐ[μ.restrict U] uLim c i) ∧
        (∀ c j i, dφ (W c i) j =ᵐ[μ.restrict U] (fun x : E4 => JLim c j i x)) ∧
        let Jclass := fun c j i => dφ (W c i) j;
        let Fclass := F W Jclass;
        (∀ (x : E4), x ∈ U → ∀ (c : Fin m) (a : Fin 4),
          (∑ j : Fin 4, ∑ i : Fin 4, A j a i * Jclass c j i x) =
            -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
              qFlat c a d j e i * W d j x * W e i x)) ∧
        (∀ (x : E4), x ∈ U → ∀ (c : Fin m), (∑ i : Fin 4, Jclass c i i x) = 0) ∧
        (∀ (x : E4), x ∈ U → ∀ (c : Fin m) (k : Fin 6),
          Fclass c k x + Fclass c (ASDGeometry.complementaryPair k) x = 0) ∧
        (∀ c k, Fclass c k =ᵐ[μ.restrict U] FLim c k) ∧
        (∀ c k, MemLp (Fclass c k) 6 (μ.restrict P)) ∧
        (∀ c k, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
          F (u (s n)) (J (s n)) c k x - Fclass c k x) 6 (μ.restrict P)) atTop (𝓝 0)) ∧
        let μP := μ.restrict P;
        let pairInv := fun (G : G4) (j k : Fin 6) =>
          (G⁻¹) (ASDGeometry.pairFirst j) (ASDGeometry.pairFirst k) *
            (G⁻¹) (ASDGeometry.pairSecond j) (ASDGeometry.pairSecond k) -
          (G⁻¹) (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond k) *
            (G⁻¹) (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst k);
        let metricWeight := fun (G : G4) (j k : Fin 6) => Real.sqrt G.det * pairInv G j k;
        ∀ H : Matrix (Fin m) (Fin m) ℝ,
          let finiteCurv := fun (n : ℕ) => F (u (s n)) (J (s n));
          let density := fun (n : ℕ) (x : E4) =>
            ∑ c : Fin m, ∑ d : Fin m, ∑ j : Fin 6, ∑ k : Fin 6,
              H c d * metricWeight (g (s n) x) j k * finiteCurv n c j x * finiteCurv n d k x;
          let limitDensity := fun x : E4 =>
            ∑ c : Fin m, ∑ d : Fin m, ∑ j : Fin 6,
              H c d * Fclass c j x * Fclass d j x;
          Integrable limitDensity μP ∧
          (∀ᶠ n in atTop, Integrable (density n) μP) ∧
          Tendsto (fun n : ℕ => ∫ x, ‖density n x - limitDensity x‖ ∂μP) atTop (𝓝 0) ∧
          ∀ Q : Set E4, MeasurableSet Q → Q ⊆ P →
            Tendsto (fun n : ℕ => ∫ x in Q, density n x ∂μ) atTop
              (𝓝 (∫ x in Q, limitDensity x ∂μ)) ∧
            ∀ mass : ℝ, (∀ᶠ n : ℕ in atTop, (∫ x in Q, density n x ∂μ) = mass) →
              (∫ x in Q, limitDensity x ∂μ) = mass
:= by
  intro μ G4 b h S A dφ K O hK hO hOK μK L WD m κ M_u M_J M_ζ hMu hMJ hMζ qFlat F
    u J v l g ρ ζ Γ hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
    hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO P hP hPO hPlateau
    U θ hU hPU hUO hPlateauU hθ hθC hθO hθPlateau uLim
  have hg503 (n : ℕ) :
      @Measurable E4 G4 _ FourCoordinateSamePhysicalLimitClassicalFlatASD.b503GramMeasurableSpace (g n) := by
    change @Measurable E4 G4 _ (borel G4) (g n)
    have hSpace : (inferInstance : MeasurableSpace G4) = borel G4 :=
      BorelSpace.measurable_eq
    rw [← hSpace]
    exact hg n
  obtain ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat, hStrongU, hStrongJ, hCurvatureP, hCurvatureLimitP,
    hStrongP, hClassical⟩ :=
    FourCoordinateSamePhysicalLimitClassicalFlatASD.original_same_rescaled_physical_limit_has_classical_flat_asd_curvature
      K O hK hO hOK m κ M_u M_J M_ζ hMu hMJ hMζ u J v l g ρ ζ Γ
      hRep hvBound hlBound hvLim hJ hWD hg503 hGram hρ hζ hζBound hRows
      hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO P hP hPO hPlateau
      U θ hU hPU hUO hPlateauU hθ hθC hθO hθPlateau
  refine ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat, hStrongU, hStrongJ, hCurvatureP, hCurvatureLimitP, hStrongP, ?_⟩
  obtain ⟨W, hSmooth, hW, hJclass, hFlatClassical, hDivClassical, hASDClassical, hFLimAE,
    hFLimitP, hCurvatureStrong⟩ := hClassical
  refine ⟨W, hSmooth, hW, hJclass, hFlatClassical, hDivClassical, hASDClassical, hFLimAE, hFLimitP,
    hCurvatureStrong, ?_⟩
  intro μP pairInv metricWeight H finiteCurv density limitDensity
  let _ : IsFiniteMeasure μP := isFiniteMeasure_restrict.2 hP.measure_lt_top.ne
  have hPK : P ⊆ K := hPO.trans hOK
  have hRestrict : μP ≤ μK := Measure.restrict_mono hPK le_rfl
  let Jclass := fun c j i => dφ (W c i) j
  let Fclass := F W Jclass
  have hFn2 (n : ℕ) (c : Fin m) (j : Fin 6) : MemLp (finiteCurv n c j) 2 μP :=
    (hCurvatureP n c j).mono_exponent (by norm_num)
  have hF2 (c : Fin m) (j : Fin 6) : MemLp (Fclass c j) 2 μP :=
    (hFLimitP c j).mono_exponent (by norm_num)
  have hStrong2 (c : Fin m) (j : Fin 6) :
      Tendsto (fun n => (eLpNorm (fun x => finiteCurv n c j x - Fclass c j x) 2 μP).toReal)
        atTop (𝓝 0) :=
    two_convergence μP (fun n => hCurvatureP n c j) (hFLimitP c j) (hCurvatureStrong c j)
  have hNormBound (n : ℕ) (c : Fin m) (j : Fin 6) :
      (eLpNorm (finiteCurv n c j) 2 μP).toReal ≤ M_F * (massFactor μP).toReal := by
    refine (two_bound μP (hCurvatureP n c j)).trans ?_
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    refine (ENNReal.toReal_mono (hCurvatureBound n c j).1.eLpNorm_ne_top
      (eLpNorm_mono_measure (finiteCurv n c j) hRestrict)).trans (hCurvatureBound n c j).2
  have hsTop := hs.tendsto_atTop
  have hGramP (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ P, ‖g (s n) x - 1‖ ≤ ε :=
    (hsTop.eventually (hGram ε hε)).mono fun _ hn x hx => hn x (hPK hx)
  have hInvP (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ P, ∀ a b : Fin 4, ‖(g (s n) x)⁻¹ a b - (1 : G4) a b‖ ≤ ε :=
    (hsTop.eventually (hInv ε hε)).mono fun _ hn x hx => hn x (hPK hx)
  let δ : Fin 6 → Fin 6 → ℝ := fun j k => if j = k then 1 else 0
  have hWeightClose (j k : Fin 6) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ᵐ x ∂μP, ‖metricWeight (g (s n) x) j k - δ j k‖ ≤ ε := by
    filter_upwards [uniform_weight P (fun n => g (s n)) hGramP hInvP j k ε hε] with n hn
    filter_upwards [ae_restrict_mem hP.measurableSet] with x hx
    exact hn x hx
  have hWeightMeas (n : ℕ) (j k : Fin 6) :
      AEStronglyMeasurable (fun x => metricWeight (g (s n) x) j k) μP := by
    have hSqrt : Continuous (fun A : Gram => Real.sqrt A.det) :=
      Real.continuous_sqrt.comp continuous_id.matrix_det
    have hDet := (hSqrt.measurable.comp (hg (s n))).aestronglyMeasurable (μ := μP)
    have hi (a b : Fin 4) :=
      (hInvMeas (s n) a b).mono_measure hRestrict
    let a := ASDGeometry.pairFirst j
    let b := ASDGeometry.pairSecond j
    let c := ASDGeometry.pairFirst k
    let d := ASDGeometry.pairSecond k
    exact hDet.mul (((hi a c).mul (hi b d)).sub ((hi a d).mul (hi b c)))
  let term := fun n c d j k x =>
    H c d * (metricWeight (g (s n) x) j k * (finiteCurv n c j x * finiteCurv n d k x))
  let limTerm := fun c d j k x =>
    H c d * (δ j k * (Fclass c j x * Fclass d k x))
  have hTerms (c d : Fin m) (j k : Fin 6) :
      Integrable (limTerm c d j k) μP ∧
      (∀ᶠ n in atTop, Integrable (term n c d j k) μP) ∧
      Tendsto (fun n => ∫ x, ‖term n c d j k x - limTerm c d j k x‖ ∂μP) atTop (𝓝 0) := by
    have hPC := product_l1_convergence (fun n => hFn2 n c j) (fun n => hFn2 n d k)
      (hF2 c j) (hF2 d k) (hStrong2 c j) (hStrong2 d k)
      (M_F * (massFactor μP).toReal) (fun n => hNormBound n d k)
    have hLimitPair := (product_integral_bound (hF2 c j) (hF2 d k)).1
    obtain ⟨hEI, hEC⟩ := weighted_l1 (δ j k)
      (fun n => (product_integral_bound (hFn2 n c j) (hFn2 n d k)).1) hLimitPair hPC
      (fun n => hWeightMeas n j k) (hWeightClose j k)
    refine ⟨(hLimitPair.const_mul (δ j k)).const_mul (H c d),
      hEI.mono (fun _ hn => hn.const_mul (H c d)), ?_⟩
    simpa only [term, limTerm, ← mul_sub, norm_mul, integral_const_mul, mul_zero] using
      hEC.const_mul ‖H c d‖
  have sumk (c d : Fin m) (j : Fin 6) :=
    finite_integrable_l1 (fun k => (hTerms c d j k).2.1) (fun k => (hTerms c d j k).1)
      (fun k => (hTerms c d j k).2.2)
  have sumj (c d : Fin m) :=
    finite_integrable_l1 (fun j => (sumk c d j).2.1) (fun j => (sumk c d j).1)
      (fun j => (sumk c d j).2.2)
  have sumd (c : Fin m) :=
    finite_integrable_l1 (fun d => (sumj c d).2.1) (fun d => (sumj c d).1)
      (fun d => (sumj c d).2.2)
  have summed := finite_integrable_l1 (fun c => (sumd c).2.1) (fun c => (sumd c).1)
    (fun c => (sumd c).2.2)
  have ht (n : ℕ) (x : E4) :
      (∑ c, ∑ d, ∑ j, ∑ k, term n c d j k x) = density n x := by
    simp only [term, density, mul_assoc]
  have hl (x : E4) :
      (∑ c, ∑ d, ∑ j, ∑ k, limTerm c d j k x) = limitDensity x := by
    simp [limTerm, limitDensity, Fclass, Jclass, δ, ite_mul, mul_ite, mul_assoc]
  obtain ⟨hlInt, htInt, hconv⟩ :
      Integrable limitDensity μP ∧ (∀ᶠ n in atTop, Integrable (density n) μP) ∧
        Tendsto (fun n => ∫ x, ‖density n x - limitDensity x‖ ∂μP) atTop (𝓝 0) := by
    simpa only [ht, hl] using summed
  refine ⟨hlInt, htInt, hconv, ?_⟩
  intro Q _hQ hQP
  have hμ : μ.restrict Q ≤ μP := Measure.restrict_mono hQP le_rfl
  have hLimit := exact_local_mass hμ htInt hlInt hconv
  refine ⟨hLimit, ?_⟩
  intro mass hmass
  have hConst : Tendsto (fun n => ∫ x in Q, density n x ∂μ) atTop (𝓝 mass) :=
    (tendsto_congr' hmass).2 tendsto_const_nhds
  exact tendsto_nhds_unique hLimit hConst

#eval recordBoundary "SAME_WEIGHTED_CURVATURE_AND_MASS_END"

end KnotHolonomy.ProofExecution20261113.OriginalRescaledCurvatureHasItsSameLocalEnergyLimit

#eval IO.eprintln "B931:SOURCE_EOF:NOT_PASS"

