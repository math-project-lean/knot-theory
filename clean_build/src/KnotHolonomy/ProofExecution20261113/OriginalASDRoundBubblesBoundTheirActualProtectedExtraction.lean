import KnotHolonomy.ProofExecution20261113.OriginalNativeChernNumberIsItsActualIntegralClutchDegree

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open CategoryTheory DifferentialGeometry.Topology
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix
open scoped Matrix.Norms.Elementwise Interval ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction

private def skewTraceHalf (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  -(Matrix.trace (M * M)).re / 2

private theorem skewTraceHalf_eq_sum_sq (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.conjTranspose = -M) :
    skewTraceHalf M =
      (∑ i : Fin 2, ∑ j : Fin 2, ((M i j).re ^ 2 + (M i j).im ^ 2)) / 2 := by
  have hterm (i j : Fin 2) :
      (M i j * M j i).re = -((M i j).re ^ 2 + (M i j).im ^ 2) := by
    have hji : M j i = -star (M i j) := by
      have h := congr_fun (congr_fun hM j) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [hji]
    simp only [mul_neg, Complex.neg_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  change -(∑ i : Fin 2, (M * M) i i).re / 2 = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, hterm]
  ring

private theorem skewTraceHalf_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.conjTranspose = -M) :
    0 ≤ skewTraceHalf M := by
  rw [skewTraceHalf_eq_sum_sq M hM]
  simp only [Fin.sum_univ_two]
  positivity

private theorem skewTraceHalf_pos_of_ne_zero (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.conjTranspose = -M) (hne : M ≠ 0) :
    0 < skewTraceHalf M := by
  have hex : ∃ i j : Fin 2, M i j ≠ 0 := by
    by_contra hall
    apply hne
    ext i j
    by_contra hij
    exact hall ⟨i, j, hij⟩
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hpos_ij : 0 < (M i₀ j₀).re ^ 2 + (M i₀ j₀).im ^ 2 := by
    by_cases hre : (M i₀ j₀).re = 0
    · have him : (M i₀ j₀).im ≠ 0 := fun him => hij₀ (Complex.ext hre him)
      have him_sq : 0 < (M i₀ j₀).im ^ 2 := sq_pos_of_ne_zero him
      nlinarith [sq_nonneg (M i₀ j₀).re]
    · have hre_sq : 0 < (M i₀ j₀).re ^ 2 := sq_pos_of_ne_zero hre
      nlinarith [sq_nonneg (M i₀ j₀).im]
  have hinner :
      (M i₀ j₀).re ^ 2 + (M i₀ j₀).im ^ 2 ≤
        ∑ j : Fin 2, ((M i₀ j).re ^ 2 + (M i₀ j).im ^ 2) :=
    Finset.single_le_sum (f := fun j => (M i₀ j).re ^ 2 + (M i₀ j).im ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ j₀)
  have houter :
      (∑ j : Fin 2, ((M i₀ j).re ^ 2 + (M i₀ j).im ^ 2)) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ((M i j).re ^ 2 + (M i j).im ^ 2) :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin 2, ((M i j).re ^ 2 + (M i j).im ^ 2))
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i₀)
  rw [skewTraceHalf_eq_sum_sq M hM]
  linarith

private theorem asd_energy_eq_wedge_re_half
    (A01 A02 A03 A12 A13 A23 : Matrix (Fin 2) (Fin 2) ℂ)
    (h23 : A23 = -A01) (h13 : A13 = A02) (h12 : A12 = -A03) :
    skewTraceHalf A01 + skewTraceHalf A02 + skewTraceHalf A03 +
      skewTraceHalf A12 + skewTraceHalf A13 + skewTraceHalf A23 =
      ((2 : ℂ) * Matrix.trace (A01 * A23 - A02 * A13 + A03 * A12)).re / 2 := by
  rw [h23, h13, h12]
  simp only [skewTraceHalf, mul_neg, neg_mul, neg_neg, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.add_re, Complex.sub_re, Complex.neg_re]
  ring

private theorem integral_pos_of_continuous_nonneg_pos
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {f : X → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ) {x₀ : X} (hx₀ : 0 < f x₀) :
    0 < ∫ x, f x ∂μ := by
  let c : ℝ := f x₀ / 2
  have hc : 0 < c := half_pos hx₀
  let W : Set X := f ⁻¹' Set.Ioi c
  have hW_open : IsOpen W := isOpen_Ioi.preimage hf_cont
  have hW_meas : MeasurableSet W := hW_open.measurableSet
  have hW_ne : W.Nonempty := ⟨x₀, show c < f x₀ by dsimp only [c]; linarith⟩
  have hμW_ne : μ W ≠ 0 := hW_open.measure_ne_zero μ hW_ne
  have hμW_top : μ W ≠ (⊤ : ℝ≥0∞) := measure_ne_top μ W
  have hμW_pos : 0 < (μ W).toReal := ENNReal.toReal_pos hμW_ne hμW_top
  have hconst_le : ∫ _ in W, c ∂μ ≤ ∫ x in W, f x ∂μ := by
    refine setIntegral_mono_on (integrable_const c (μ := μ)).integrableOn
      hf_int.integrableOn hW_meas ?_
    intro x hx
    exact le_of_lt hx
  have hconst_val : ∫ _ in W, c ∂μ = (μ W).toReal * c := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hset_le : ∫ x in W, f x ∂μ ≤ ∫ x, f x ∂μ :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
  have hprod_pos : 0 < (μ W).toReal * c := mul_pos hμW_pos hc
  linarith

private theorem stabilizer_physical_energy_floor
    {energyInt : ℝ} {k : ℤ} (hk : 1 ≤ k)
    (hEnergyInt : energyInt = 4 * Real.pi ^ 2 * (k : ℝ))
    (ν : ℕ) (hν : 0 < ν) (axis : Bool) :
    let orbitSize : ℕ := if axis then 1 else ν
    let physical := ((orbitSize : ℝ) / (ν : ℝ)) * energyInt
    physical = (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) * (k : ℝ) ∧
    (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ physical := by
  dsimp only
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  cases axis
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : ((ν : ℝ) / (ν : ℝ)) = 1 := div_self hν_pos.ne'
    have hphys : ((ν : ℝ) / (ν : ℝ)) * energyInt = 4 * Real.pi ^ 2 * (k : ℝ) := by
      rw [hdiv, one_mul, hEnergyInt]
    refine ⟨hphys, ?_⟩
    rw [hphys]
    have hbase : 0 ≤ 4 * Real.pi ^ 2 := by positivity
    nlinarith
  · simp only [↓reduceIte, Nat.cast_one]
    have hphys : (1 / (ν : ℝ)) * energyInt = 4 * Real.pi ^ 2 / (ν : ℝ) * (k : ℝ) := by
      rw [hEnergyInt]
      ring
    refine ⟨hphys, ?_⟩
    rw [hphys]
    have hbase : 0 ≤ 4 * Real.pi ^ 2 / (ν : ℝ) := by positivity
    nlinarith

theorem the_same_round_asd_sphere_has_its_actual_weak_energy_gap.{u} :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
let E4 := S4StereographicMetric.E4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let S := ↥(Metric.sphere (0 : E4) 1);
let _σ := (volume : Measure E4).toSphere;
let _O := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2};
let U := Metric.ball (0 : E4) 2;
let qIn := S4StereographicMetric.sphereMap true;
let qOut := S4StereographicMetric.sphereMap false;
let _b := S4StereographicMetric.basis;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let Good := fun (W : Set S4) (s : Frame) =>
  IsOpen W ∧
    (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) W) ∧
    ∀ p ∈ W, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
      E.determinant p (fun j : Fin 2 => s j p) = 1 ∧
      ∀ v : E.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v;
  ∀ (chart : S4 → S4)
    (ok : ∀ p : S4, p ∈ (S4LocalTwistedCharts.fundamentalChart E (chart p)).baseSet)
    (e : (p : S4) → Fin 4 → V p),
    (∀ p, S4OutwardRoundVolume.outwardRoundVolume p (e p) = 1) →
    let F := fun (p : S4) (i j : Fin 4) => K (chart p) p (ok p) (e p i) (e p j)
    let sq := fun (M : Matrix (Fin 2) (Fin 2) ℂ) => -(Matrix.trace (M * M)).re / 2
    let energy := fun p : S4 =>
      sq (F p 0 1) + sq (F p 0 2) + sq (F p 0 3) +
      sq (F p 1 2) + sq (F p 1 3) + sq (F p 2 3)
    (∀ p i j, (F p i j).conjTranspose = -F p i j) →
    (∀ p, F p 2 3 = -F p 0 1 ∧ F p 1 3 = F p 0 2 ∧ F p 1 2 = -F p 0 3) →
    (∃ p, F p 0 1 ≠ 0 ∨ F p 0 2 ≠ 0 ∨ F p 0 3 ≠ 0) →
    Continuous density → Integrable density μ →
    (∀ p, energy p = (density p).re / 2 ∧ 0 ≤ energy p) ∧ Integrable energy μ ∧
    ∃ (sIn sOut : Frame), Good (qIn '' U) sIn ∧ Good (qOut '' U) sOut ∧
    ∃ (f : S → S) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f),
      let g := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
        inner ℂ (sOut i (qIn x)) (sIn j (qIn x)))
      let clutch := fun x : E4 => (!₂[(g x 0 0).re, (g x 0 0).im, (g x 0 1).re, (g x 0 1).im] : E4)
      (∀ η : S, clutch η = (f η : E4)) ∧
      let H := integralSingularHomology 3 S
      let fCont : ContinuousMap S S := ⟨f, hf.continuous⟩
      ∃ k : ℤ, 1 ≤ k ∧ integralSingularHomologyMap 3 fCont = k • (LinearMap.id : H →ₗ[ℤ] H) ∧
        (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) = (k : ℂ) ∧
        (∫ p, energy p ∂μ) = 4 * Real.pi ^ 2 * (k : ℝ) ∧
        ∀ (ν : ℕ), 0 < ν → ∀ axis : Bool,
          let orbitSize : ℕ := if axis then 1 else ν
          let physical := ((orbitSize : ℝ) / (ν : ℝ)) * (∫ p, energy p ∂μ)
          physical = (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) * (k : ℝ) ∧
          (if axis then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ physical := by
  intro E A hA hC S4 V K wedge wedgeForm density hWedge hOut E4
  let : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ S _σ _O U qIn qOut _b Frame Good chart ok e heVol F sq energy
    hSkew hASD hNonflat hCont hInt
  have hDensityEq (p : S4) :
      density p =
        (2 : ℂ) * Matrix.trace
          (F p 0 1 * F p 2 3 - F p 0 2 * F p 1 3 + F p 0 3 * F p 1 2) := by
    have h1 := hWedge (chart p) p (ok p) (e p)
    have h2 := hOut p (e p)
    rw [heVol p, Complex.ofReal_one, one_mul] at h2
    exact h2.symm.trans h1
  have hPointwise (p : S4) : energy p = (density p).re / 2 ∧ 0 ≤ energy p := by
    have hEq : energy p = (density p).re / 2 := by
      rw [hDensityEq p]
      exact asd_energy_eq_wedge_re_half
        (F p 0 1) (F p 0 2) (F p 0 3) (F p 1 2) (F p 1 3) (F p 2 3)
        (hASD p).1 (hASD p).2.1 (hASD p).2.2
    have hNonneg : 0 ≤ energy p := by
      change 0 ≤ skewTraceHalf (F p 0 1) + skewTraceHalf (F p 0 2) + skewTraceHalf (F p 0 3) +
        skewTraceHalf (F p 1 2) + skewTraceHalf (F p 1 3) + skewTraceHalf (F p 2 3)
      have h01 := skewTraceHalf_nonneg (F p 0 1) (hSkew p 0 1)
      have h02 := skewTraceHalf_nonneg (F p 0 2) (hSkew p 0 2)
      have h03 := skewTraceHalf_nonneg (F p 0 3) (hSkew p 0 3)
      have h12 := skewTraceHalf_nonneg (F p 1 2) (hSkew p 1 2)
      have h13 := skewTraceHalf_nonneg (F p 1 3) (hSkew p 1 3)
      have h23 := skewTraceHalf_nonneg (F p 2 3) (hSkew p 2 3)
      linarith
    exact ⟨hEq, hNonneg⟩
  have hEnergyEqFun : energy = fun p => (density p).re / 2 :=
    funext fun p => (hPointwise p).1
  have hEnergyInt : Integrable energy μ := by
    rw [hEnergyEqFun]
    exact (Complex.reCLM.integrable_comp hInt).div_const 2
  have hEnergyCont : Continuous energy := by
    rw [hEnergyEqFun]
    exact (Complex.continuous_re.comp hCont).div_const 2
  have hEnergyPosAt : ∃ p₀ : S4, 0 < energy p₀ := by
    obtain ⟨p₀, hp₀⟩ := hNonflat
    refine ⟨p₀, ?_⟩
    change 0 < skewTraceHalf (F p₀ 0 1) + skewTraceHalf (F p₀ 0 2) + skewTraceHalf (F p₀ 0 3) +
      skewTraceHalf (F p₀ 1 2) + skewTraceHalf (F p₀ 1 3) + skewTraceHalf (F p₀ 2 3)
    have h01 := skewTraceHalf_nonneg (F p₀ 0 1) (hSkew p₀ 0 1)
    have h02 := skewTraceHalf_nonneg (F p₀ 0 2) (hSkew p₀ 0 2)
    have h03 := skewTraceHalf_nonneg (F p₀ 0 3) (hSkew p₀ 0 3)
    have h12 := skewTraceHalf_nonneg (F p₀ 1 2) (hSkew p₀ 1 2)
    have h13 := skewTraceHalf_nonneg (F p₀ 1 3) (hSkew p₀ 1 3)
    have h23 := skewTraceHalf_nonneg (F p₀ 2 3) (hSkew p₀ 2 3)
    rcases hp₀ with hne01 | hne02 | hne03
    · have hpos := skewTraceHalf_pos_of_ne_zero (F p₀ 0 1) (hSkew p₀ 0 1) hne01
      linarith
    · have hpos := skewTraceHalf_pos_of_ne_zero (F p₀ 0 2) (hSkew p₀ 0 2) hne02
      linarith
    · have hpos := skewTraceHalf_pos_of_ne_zero (F p₀ 0 3) (hSkew p₀ 0 3) hne03
      linarith
  have hEnergyIntPos : 0 < ∫ p, energy p ∂μ := by
    obtain ⟨p₀, hp₀⟩ := hEnergyPosAt
    have : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
    have : Measure.IsOpenPosMeasure μ :=
      S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.2
    exact integral_pos_of_continuous_nonneg_pos hEnergyCont
      (fun p => (hPointwise p).2) hEnergyInt hp₀
  have hB834 :=
    OriginalNativeChernNumberIsItsActualIntegralClutchDegree.the_original_native_chern_number_is_its_actual_integral_clutch_degree
      E A hA hC wedgeForm density hWedge hOut hInt
  obtain ⟨sIn, sOut, hIn, hOutGood, hRest⟩ := hB834
  obtain ⟨f, hf, hRead, hRest2⟩ := hRest.2.2.2.2.2.2.2.2.2
  obtain ⟨k, ⟨hDeg, hChern⟩, _⟩ := hRest2.2.2.2.2
  have h8pi_ne : (8 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hDensityIntegral : (∫ p : S4, density p ∂μ) = (8 * (Real.pi : ℂ) ^ 2) * (k : ℂ) := by
    calc
      (∫ p : S4, density p ∂μ)
          = (8 * (Real.pi : ℂ) ^ 2) *
              ((1 / (8 * (Real.pi : ℂ) ^ 2)) * (∫ p : S4, density p ∂μ)) := by
            rw [one_div, ← mul_assoc, mul_inv_cancel₀ h8pi_ne, one_mul]
      _ = (8 * (Real.pi : ℂ) ^ 2) * (k : ℂ) := by rw [hChern]
  have hReIntegral : (∫ p : S4, (density p).re ∂μ) = 8 * Real.pi ^ 2 * (k : ℝ) := by
    have hcomm : (∫ p : S4, (density p).re ∂μ) = (∫ p : S4, density p ∂μ).re :=
      Complex.reCLM.integral_comp_comm hInt
    rw [hcomm, hDensityIntegral]
    have hcast :
        (8 * (Real.pi : ℂ) ^ 2) * (k : ℂ) = ((8 * Real.pi ^ 2 * (k : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  have hEnergyIntegral : (∫ p, energy p ∂μ) = 4 * Real.pi ^ 2 * (k : ℝ) := by
    calc
      (∫ p, energy p ∂μ) = ∫ p, (density p).re / 2 ∂μ := by rw [hEnergyEqFun]
      _ = (∫ p, (density p).re ∂μ) / 2 := integral_div 2 _
      _ = (8 * Real.pi ^ 2 * (k : ℝ)) / 2 := by rw [hReIntegral]
      _ = 4 * Real.pi ^ 2 * (k : ℝ) := by ring
  have hk_one : (1 : ℤ) ≤ k := by
    have h4pi_pos : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by nlinarith [hEnergyIntPos, hEnergyIntegral]
    have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos_real
    omega
  refine ⟨hPointwise, hEnergyInt, sIn, sOut, hIn, hOutGood, f, hf, hRead, k,
    hk_one, hDeg, hChern, hEnergyIntegral, ?_⟩
  intro ν hν axis
  exact stabilizer_physical_energy_floor hk_one hEnergyIntegral ν hν axis

theorem the_same_protected_bubble_regions_bound_actual_extraction.{u, v} :
∀ (ι : Type u) (Ω : Type v) [DecidableEq ι] [MeasurableSpace Ω],
    ∀ (μ : ℕ → Measure Ω) (ν : ℕ) (E : ℝ), 0 < ν → 0 ≤ E →
    (∀ j, μ j Set.univ ≤ ENNReal.ofReal E) →
    ∀ (e : ι → ℝ) (axis : ι → Bool),
      (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ e i) →
      (∀ I : Finset ι, ∃ (j : ℕ) (K : ι → Set Ω),
        (∀ i ∈ I, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ j (K i)) ∧
        (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (K i) (K i'))) →
      Finite ι ∧
        (Nat.card ι : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
        ∀ I : Finset ι, ∃ (j : ℕ) (K : ι → Set Ω),
          (∀ i ∈ I, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ j (K i)) ∧
          (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (K i) (K i')) ∧
          (∑ i ∈ I, e i / 2) ≤ E := by
  intro ι Ω _ _ μ ν E hν hE hMass e axis hFloor hProt
  let δ : ℝ := 4 * Real.pi ^ 2 / (ν : ℝ)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hν_ge_one : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_le_full : δ ≤ 4 * Real.pi ^ 2 :=
    div_le_self (by positivity) hν_ge_one
  have he_ge (i : ι) : δ ≤ e i := by
    have hi := hFloor i
    cases hax : axis i <;> simp only [hax, Bool.false_eq_true, ↓reduceIte] at hi
    · exact hδ_le_full.trans hi
    · exact hi
  have he_half_nonneg (i : ι) : 0 ≤ e i / 2 := by
    linarith [he_ge i, hδ_pos]
  have hBudget :
      ∀ I : Finset ι, ∃ (j : ℕ) (K : ι → Set Ω),
        (∀ i ∈ I, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ j (K i)) ∧
        (∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (K i) (K i')) ∧
        (∑ i ∈ I, e i / 2) ≤ E := by
    intro I
    obtain ⟨j, K, hMeasMass, hDisj⟩ := hProt I
    have hPairwise : (↑I : Set ι).PairwiseDisjoint K := by
      intro i hi i' hi' hne
      exact hDisj i (Finset.mem_coe.mp hi) i' (Finset.mem_coe.mp hi') hne
    have hOfReal_le : ENNReal.ofReal (∑ i ∈ I, e i / 2) ≤ ENNReal.ofReal E := by
      calc
        ENNReal.ofReal (∑ i ∈ I, e i / 2)
            = ∑ i ∈ I, ENNReal.ofReal (e i / 2) :=
              ENNReal.ofReal_sum_of_nonneg (fun i _ => he_half_nonneg i)
        _ ≤ ∑ i ∈ I, μ j (K i) :=
              Finset.sum_le_sum (fun i hi => (hMeasMass i hi).2)
        _ = μ j (⋃ i ∈ I, K i) :=
              (measure_biUnion_finset hPairwise (fun i hi => (hMeasMass i hi).1)).symm
        _ ≤ μ j Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ ENNReal.ofReal E := hMass j
    have hSum : (∑ i ∈ I, e i / 2) ≤ E :=
      (ENNReal.ofReal_le_ofReal_iff hE).mp hOfReal_le
    exact ⟨j, K, hMeasMass, hDisj, hSum⟩
  have hCard (I : Finset ι) : (I.card : ℝ) ≤ 2 * E / δ := by
    obtain ⟨_, _, _, _, hSum⟩ := hBudget I
    have hLower : (I.card : ℝ) * (δ / 2) ≤ ∑ i ∈ I, e i / 2 := by
      calc
        (I.card : ℝ) * (δ / 2) = ∑ _i ∈ I, (δ / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ I, e i / 2 :=
          Finset.sum_le_sum (fun i _ => by linarith [he_ge i])
    have hMul : (I.card : ℝ) * δ ≤ 2 * E := by linarith
    exact (le_div_iff₀ hδ_pos).mpr hMul
  have hFin : Finite ι := by
    by_contra hInf
    have : Infinite ι := not_finite_iff_infinite.mp hInf
    let N : ℕ := Nat.floor (2 * E / δ)
    let I : Finset ι := (Finset.range (N + 1)).map (Infinite.natEmbedding ι)
    have hIcard : I.card = N + 1 := by
      rw [Finset.card_map, Finset.card_range]
    have hBound : ((N + 1 : ℕ) : ℝ) ≤ 2 * E / δ := by
      rw [← hIcard]
      exact hCard I
    have hLt : 2 * E / δ < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * E / δ)
    push_cast at hBound
    linarith
  have hNatCard : (Nat.card ι : ℝ) ≤ 2 * E / δ := by
    let : Fintype ι := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card]
    simpa only [Finset.card_univ] using hCard Finset.univ
  exact ⟨hFin, hNatCard, hBudget⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction
