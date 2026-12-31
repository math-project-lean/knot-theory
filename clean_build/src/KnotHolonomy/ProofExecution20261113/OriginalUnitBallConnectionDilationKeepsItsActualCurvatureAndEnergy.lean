import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram metricTwoSquare)

abbrev OriginalPairing := OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear

def dilatedConnection (t : ℝ) (A : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : V :=
  t • A i (t • x)

def originalCurvature (A : Fin 4 → E4 → V) (i j : Fin 4) (x : E4) : V :=
  fderiv ℝ (A j) x (S4StereographicMetric.basis i) -
    fderiv ℝ (A i) x (S4StereographicMetric.basis j) +
    OriginalPairing (A i x) (A j x)

def curvatureSize (g : E4 → Gram) (A : Fin 4 → E4 → V) (x : E4) : ℝ :=
  Real.sqrt (metricTwoSquare (g x)⁻¹ (fun i j => originalCurvature A i j x))

def weightedBallVolume (ρ : E4 → ℝ) (r : ℝ) : Measure E4 :=
  ((volume : Measure E4).restrict (Metric.ball (0 : E4) r)).withDensity
    (fun x => ENNReal.ofReal (ρ x))

def originalBallCurvatureEnergy (g : E4 → Gram) (ρ : E4 → ℝ)
    (A : Fin 4 → E4 → V) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((curvatureSize g A x) ^ 2) ∂(weightedBallVolume ρ r)

def ExpectedActualOriginalCurvatureDilation : Prop :=
  ∀ (U : Set E4) (A : Fin 4 → E4 → V), IsOpen U →
    (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    ∀ (t : ℝ) (x : E4), t • x ∈ U → ∀ i j : Fin 4,
      originalCurvature (dilatedConnection t A) i j x =
        t ^ 2 • originalCurvature A i j (t • x)

def ExpectedActualFixedConnectionDilationEnergy : Prop :=
  let C := Metric.closedBall (0 : E4) 1
  ∀ (U : Set E4) (A : Fin 4 → E4 → V) (g : E4 → Gram) (ρ : E4 → ℝ),
    IsOpen U → C ⊆ U → (∀ i, ContDiffOn ℝ ∞ (A i) U) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) → ContinuousOn ρ U →
    (∀ x ∈ C, (g x).PosDef ∧ ρ x = Real.sqrt (g x).det) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      let gₜ := fun x : E4 => g (t • x)
      let ρₜ := fun x : E4 => ρ (t • x)
      originalBallCurvatureEnergy gₜ ρₜ (dilatedConnection t A) 1 =
        originalBallCurvatureEnergy g ρ A t) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      let gₜ := fun x : E4 => g (t • x)
      let ρₜ := fun x : E4 => ρ (t • x)
      let f := curvatureSize gₜ (dilatedConnection t A)
      MemLp f 3 (weightedBallVolume ρₜ 1) ∧
      (eLpNorm f 3 (weightedBallVolume ρₜ 1)).toReal ≤ M)


open Function

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def dilationLinear (t : ℝ) : E4 →L[ℝ] E4 :=
  t • ContinuousLinearMap.id ℝ E4

private theorem derivative_of_dilated_connection
    {U : Set E4} {A : Fin 4 → E4 → V} (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U) (t : ℝ) (x : E4) (hx : t • x ∈ U)
    (i : Fin 4) (v : E4) :
    fderiv ℝ (dilatedConnection t A i) x v = t ^ 2 • fderiv ℝ (A i) (t • x) v := by
  have hA : DifferentiableAt ℝ (A i) (t • x) :=
    ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h : HasFDerivAt (dilatedConnection t A i)
      (t • (fderiv ℝ (A i) (t • x)).comp (dilationLinear t)) x :=
    (hA.hasFDerivAt.comp x (dilationLinear t).hasFDerivAt).const_smul t
  rw [h.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, dilationLinear,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_two]

private theorem dilation_of_bracket (t : ℝ) (a b : V) :
    OriginalPairing (t • a) (t • b) = t ^ 2 • OriginalPairing a b := by
  simp only [map_smul, _root_.smul_apply, smul_smul, pow_two]

theorem the_same_connection_dilation_has_its_actual_curvature_rows :
    ExpectedActualOriginalCurvatureDilation := by
  intro U A hU ha t x hx i j
  simp only [originalCurvature, derivative_of_dilated_connection hU ha t x hx,
    dilatedConnection, dilation_of_bracket, smul_add, smul_sub]

private def sumFour (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, r i j k l

private theorem sumFour_mul (c : ℝ) (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    sumFour (fun i j k l => c * r i j k l) = c * sumFour r := by
  simp only [sumFour, Finset.mul_sum]

private theorem inner_smul_pair {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (t : ℝ) (a b : Y) :
    inner ℝ (t ^ 2 • a) (t ^ 2 • b) = t ^ 4 * inner ℝ a b := by
  rw [real_inner_smul_left a (t ^ 2 • b), real_inner_smul_right a b]
  ring

private theorem metricTwoSquare_smul (H : Gram) (F : Fin 4 → Fin 4 → V) (t : ℝ) :
    metricTwoSquare H (fun i j => t ^ 2 • F i j) = t ^ 4 * metricTwoSquare H F := by
  let term (i j k l : Fin 4) := (H i k * H j l) * inner ℝ (F i j) (F k l)
  let scaled (i j k l : Fin 4) :=
    (H i k * H j l) * inner ℝ (t ^ 2 • F i j) (t ^ 2 • F k l)
  have he : scaled = fun i j k l => t ^ 4 * term i j k l := by
    funext i j k l
    dsimp only [scaled, term]
    rw [inner_smul_pair t (F i j) (F k l)]
    exact mul_left_comm _ _ _
  change (1 / 2 : ℝ) * sumFour scaled = t ^ 4 * ((1 / 2 : ℝ) * sumFour term)
  rw [he, sumFour_mul]
  exact mul_left_comm _ _ _

private theorem curvatureSize_dilation
    {U : Set E4} {A : Fin 4 → E4 → V} (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U) (g : E4 → Gram)
    (t : ℝ) (x : E4) (hx : t • x ∈ U) :
    curvatureSize (fun y => g (t • y)) (dilatedConnection t A) x =
      t ^ 2 * curvatureSize g A (t • x) := by
  unfold curvatureSize
  simp_rw [the_same_connection_dilation_has_its_actual_curvature_rows U A hU ha t x hx]
  rw [metricTwoSquare_smul, Real.sqrt_mul (by positivity : 0 ≤ t ^ 4)]
  rw [show t ^ 4 = (t ^ 2) ^ 2 from by ring, Real.sqrt_sq (sq_nonneg t)]


private abbrev unitClosed : Set E4 := Metric.closedBall (0 : E4) 1

private def plainBallVolume (r : ℝ) : Measure E4 :=
  (volume : Measure E4).restrict (Metric.ball (0 : E4) r)

private theorem dilation_maps_unitClosed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (fun x : E4 => t • x) unitClosed unitClosed := by
  intro x hx
  have hNorm : ‖x‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  change dist (t • x) (0 : E4) ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left hNorm ht.1).trans (by simpa only [mul_one] using ht.2)

private theorem continuousOn_dilation {Y : Type*} [TopologicalSpace Y] {f : E4 → Y}
    (hf : ContinuousOn f unitClosed) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun x => f (t • x)) unitClosed :=
  hf.comp (continuous_const_smul t).continuousOn (dilation_maps_unitClosed ht)

private theorem continuousOn_curvature_expression
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (bracket : Y →L[ℝ] Y →L[ℝ] Y) {U : Set X} {A : Fin 4 → X → Y}
    (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (b : Fin 4 → X) (i j : Fin 4) :
    ContinuousOn (fun x => fderiv ℝ (A j) x (b i) -
      fderiv ℝ (A i) x (b j) + bracket (A i x) (A j x)) U := by
  have hDeriv (k l : Fin 4) :
      ContinuousOn (fun x => fderiv ℝ (A l) x (b k)) U :=
    ((ha l).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hBracket := (bracket.continuous.comp_continuousOn' (ha i).continuousOn).clm_apply
    (ha j).continuousOn
  exact ((hDeriv i j).sub (hDeriv j i)).add hBracket

private theorem originalCurvatureSize_continuousOn
    {U : Set E4} {A : Fin 4 → E4 → V} {g : E4 → Gram} (hU : IsOpen U)
    (hCU : unitClosed ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hPos : ∀ x ∈ unitClosed, (g x).PosDef) :
    ContinuousOn (curvatureSize g A) unitClosed := by
  have hG : ContinuousOn g unitClosed := by
    change ContinuousOn (fun x i j => g x i j) unitClosed
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (hg i j).continuousOn.mono hCU
  have hInv : ContinuousOn (fun x => (g x)⁻¹) unitClosed := by
    intro x hx
    have hd : (g x).det ≠ 0 := (hPos x hx).det_pos.ne'
    have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd
    exact (continuousAt_matrix_inv (g x) hReal).comp_continuousWithinAt (hG x hx)
  have hInvEntry (i j : Fin 4) : ContinuousOn (fun x => ((g x)⁻¹) i j) unitClosed :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInv
  have hF (i j : Fin 4) : ContinuousOn (originalCurvature A i j) unitClosed :=
    (continuousOn_curvature_expression OriginalPairing hU ha S4StereographicMetric.basis i j).mono hCU
  unfold curvatureSize metricTwoSquare
  apply Real.continuous_sqrt.comp_continuousOn'
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro k _
  apply continuousOn_finsetSum
  intro l _
  exact ((hInvEntry i k).mul (hInvEntry j l)).mul ((hF i j).inner (𝕜 := ℝ) (hF k l))

private theorem dilatedCurvatureSize_continuousOn
    {U : Set E4} {A : Fin 4 → E4 → V} {g : E4 → Gram} (hU : IsOpen U)
    (hCU : unitClosed ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hF : ContinuousOn (curvatureSize g A) unitClosed) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (curvatureSize (fun x => g (t • x)) (dilatedConnection t A)) unitClosed := by
  have hComp := continuousOn_dilation hF ht
  have h : ContinuousOn (fun x => t ^ 2 * curvatureSize g A (t • x)) unitClosed :=
    continuousOn_const.mul hComp
  apply h.congr
  intro x hx
  exact curvatureSize_dilation hU ha g t x (hCU (dilation_maps_unitClosed ht hx))

private theorem dilation_maps_ballVolume {t : ℝ} (ht : 0 < t) :
    Measure.map (fun x : E4 => t • x) (plainBallVolume 1) =
      ENNReal.ofReal (t ^ 4)⁻¹ • plainBallVolume t := by
  have hDimension : Module.finrank ℝ E4 = 4 := by
    simp [E4, S4StereographicMetric.E4]
  let T : E4 → E4 := fun x => t • x
  have hT : Measurable T := (continuous_const_smul t).measurable
  have hPre : T ⁻¹' Metric.ball (0 : E4) t = Metric.ball (0 : E4) 1 := by
    ext x
    change (t • x ∈ Metric.ball (0 : E4) t) ↔ x ∈ Metric.ball (0 : E4) 1
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ ht : t * ‖x‖ < t * 1 ↔ ‖x‖ < 1)
  have hMap : Measure.map T (volume : Measure E4) =
      ENNReal.ofReal (t ^ 4)⁻¹ • (volume : Measure E4) := by
    have h := Measure.map_addHaar_smul (volume : Measure E4) ht.ne'
    rw [hDimension, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le 4))] at h
    exact h
  have hRestrict :
      Measure.map T (plainBallVolume 1) = (Measure.map T (volume : Measure E4)).restrict
        (Metric.ball (0 : E4) t) := by
    ext s hs
    rw [plainBallVolume, Measure.map_apply hT hs, Measure.restrict_apply (hT hs),
      Measure.restrict_apply hs, Measure.map_apply hT (hs.inter Metric.isOpen_ball.measurableSet),
      Set.preimage_inter, hPre]
  rw [hRestrict, hMap, Measure.restrict_smul, plainBallVolume]

private theorem weighted_energy_at_positive_dilation
    {U : Set E4} {A : Fin 4 → E4 → V} {g : E4 → Gram} {ρ : E4 → ℝ}
    (hU : IsOpen U) (hCU : unitClosed ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hF : ContinuousOn (curvatureSize g A) unitClosed) (hρ : ContinuousOn ρ unitClosed)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    originalBallCurvatureEnergy (fun x => g (t • x)) (fun x => ρ (t • x))
      (dilatedConnection t A) 1 = originalBallCurvatureEnergy g ρ A t := by
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  have hOne : Metric.ball (0 : E4) 1 ⊆ unitClosed := Metric.ball_subset_closedBall
  have hSmall : Metric.ball (0 : E4) t ⊆ unitClosed :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall ht1)
  let T : E4 → E4 := fun x => t • x
  let f := curvatureSize g A
  let fₜ := curvatureSize (fun x => g (t • x)) (dilatedConnection t A)
  let q (x : E4) := ENNReal.ofReal (ρ x) * ENNReal.ofReal (f x ^ 2)
  let κ := ENNReal.ofReal (t ^ 4)
  let σ := ENNReal.ofReal (t ^ 4)⁻¹
  have hκ : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hScale : Measure.map T (plainBallVolume 1) = σ • plainBallVolume t :=
    dilation_maps_ballVolume ht0
  have hRρ : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (plainBallVolume t) :=
    ((hρ.mono hSmall).aemeasurable Metric.isOpen_ball.measurableSet).ennreal_ofReal
  have hRF : AEMeasurable (fun x => ENNReal.ofReal (f x ^ 2)) (plainBallVolume t) :=
    (((hF.mono hSmall).pow 2).aemeasurable Metric.isOpen_ball.measurableSet).ennreal_ofReal
  have hLρ : AEMeasurable (fun x => ENNReal.ofReal (ρ (t • x))) (plainBallVolume 1) :=
    (((continuousOn_dilation hρ ht).mono hOne).aemeasurable
      Metric.isOpen_ball.measurableSet).ennreal_ofReal
  have hLF : AEMeasurable (fun x => ENNReal.ofReal (fₜ x ^ 2)) (plainBallVolume 1) :=
    ((((dilatedCurvatureSize_continuousOn hU hCU ha hF ht).mono hOne).pow 2).aemeasurable
      Metric.isOpen_ball.measurableSet).ennreal_ofReal
  have hQmap : AEMeasurable q (Measure.map T (plainBallVolume 1)) := by
    rw [hScale]
    exact (hRρ.mul hRF).smul_measure σ
  have hCancel : κ * σ = 1 := by
    dsimp only [κ, σ]
    rw [← ENNReal.ofReal_mul (pow_nonneg ht0.le 4), mul_inv_cancel₀ (pow_ne_zero 4 ht0.ne'),
      ENNReal.ofReal_one]
  calc
    originalBallCurvatureEnergy (fun x => g (t • x)) (fun x => ρ (t • x))
        (dilatedConnection t A) 1
        = ∫⁻ x, ENNReal.ofReal (ρ (t • x)) * ENNReal.ofReal (fₜ x ^ 2) ∂plainBallVolume 1 :=
          lintegral_withDensity_eq_lintegral_mul₀ hLρ hLF
    _ = ∫⁻ x, κ * q (T x) ∂plainBallVolume 1 := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
        (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : E4) 1))] with x hx
      have hxIn := hCU (dilation_maps_unitClosed ht (hOne hx))
      have hfₜ : fₜ x = t ^ 2 * f (t • x) := curvatureSize_dilation hU ha g t x hxIn
      dsimp only [q, κ, T]
      rw [hfₜ, show (t ^ 2 * f (t • x)) ^ 2 = t ^ 4 * f (t • x) ^ 2 from by ring,
        ENNReal.ofReal_mul (pow_nonneg ht0.le 4)]
      exact mul_left_comm _ _ _
    _ = κ * ∫⁻ x, q (T x) ∂plainBallVolume 1 := lintegral_const_mul' κ _ hκ
    _ = κ * ∫⁻ y, q y ∂Measure.map T (plainBallVolume 1) := by
      rw [lintegral_map' hQmap (continuous_const_smul t).measurable.aemeasurable]
    _ = κ * (σ * ∫⁻ y, q y ∂plainBallVolume t) := by
      rw [hScale, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ y, q y ∂plainBallVolume t := by rw [← mul_assoc, hCancel, one_mul]
    _ = originalBallCurvatureEnergy g ρ A t :=
      (lintegral_withDensity_eq_lintegral_mul₀ hRρ hRF).symm

private theorem zero_dilation_energy
    {U : Set E4} {A : Fin 4 → E4 → V} {g : E4 → Gram} {ρ : E4 → ℝ}
    (hU : IsOpen U) (hCU : unitClosed ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U) :
    originalBallCurvatureEnergy (fun x => g ((0 : ℝ) • x)) (fun x => ρ ((0 : ℝ) • x))
      (dilatedConnection 0 A) 1 = originalBallCurvatureEnergy g ρ A 0 := by
  have h0 : (0 : E4) ∈ U := hCU (Metric.mem_closedBall_self (by norm_num))
  have hZero (x : E4) :
      curvatureSize (fun x => g ((0 : ℝ) • x)) (dilatedConnection 0 A) x = 0 := by
    have hx : (0 : ℝ) • x ∈ U := by simpa using h0
    simpa using curvatureSize_dilation hU ha g 0 x hx
  have hMeasure : weightedBallVolume ρ 0 = 0 := by simp [weightedBallVolume]
  simp only [originalBallCurvatureEnergy, hZero, hMeasure, zero_pow (by decide : (2 : ℕ) ≠ 0),
    ENNReal.ofReal_zero, lintegral_zero, lintegral_zero_measure]


private theorem curvature_path_uniform_l3
    {U : Set E4} {A : Fin 4 → E4 → V} {g : E4 → Gram} {ρ : E4 → ℝ}
    (hU : IsOpen U) (hCU : unitClosed ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hF : ContinuousOn (curvatureSize g A) unitClosed) (hρ : ContinuousOn ρ unitClosed) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      let gₜ := fun x : E4 => g (t • x)
      let ρₜ := fun x : E4 => ρ (t • x)
      let f := curvatureSize gₜ (dilatedConnection t A)
      MemLp f 3 (weightedBallVolume ρₜ 1) ∧
      (eLpNorm f 3 (weightedBallVolume ρₜ 1)).toReal ≤ M := by
  have hCompact : IsCompact unitClosed := isCompact_closedBall _ _
  obtain ⟨F₀, hF₀⟩ := hCompact.exists_bound_of_continuousOn hF
  obtain ⟨D₀, hD₀⟩ := hCompact.exists_bound_of_continuousOn hρ
  let Fmax := max F₀ 0
  let Dmax := max D₀ 0
  have hFmax : 0 ≤ Fmax := le_max_right _ _
  have hOne : Metric.ball (0 : E4) 1 ⊆ unitClosed := Metric.ball_subset_closedBall
  have hBallFinite : plainBallVolume 1 Set.univ ≠ ⊤ := by
    rw [plainBallVolume, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (lt_of_le_of_lt (measure_mono hOne) hCompact.measure_lt_top).ne
  let mass := ENNReal.ofReal Dmax * plainBallVolume 1 Set.univ
  have hMassFinite : mass ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBallFinite
  let bound := mass ^ ((3 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal Fmax
  have hExponent : 0 ≤ ((3 : ℝ≥0∞).toReal)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hBoundFinite : bound ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hExponent hMassFinite) ENNReal.ofReal_ne_top
  refine ⟨bound.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  dsimp only
  let f := curvatureSize (fun x => g (t • x)) (dilatedConnection t A)
  let μ := weightedBallVolume (fun x => ρ (t • x)) 1
  have hB : MeasurableSet (Metric.ball (0 : E4) 1) := Metric.isOpen_ball.measurableSet
  have hOnBall : ∀ᵐ x ∂plainBallVolume 1, x ∈ Metric.ball (0 : E4) 1 := ae_restrict_mem hB
  have hμ : μ ≪ plainBallVolume 1 := withDensity_absolutelyContinuous _ _
  have hf : AEStronglyMeasurable f μ := by
    have hCont := (dilatedCurvatureSize_continuousOn hU hCU ha hF ht).mono hOne
    exact ((hCont.aemeasurable hB).aestronglyMeasurable).mono_ac hμ
  have hDensity : ∀ᵐ x ∂plainBallVolume 1, ENNReal.ofReal (ρ (t • x)) ≤ ENNReal.ofReal Dmax := by
    filter_upwards [hOnBall] with x hx
    apply ENNReal.ofReal_le_ofReal
    have hxC := dilation_maps_unitClosed ht (hOne hx)
    calc
      ρ (t • x) ≤ |ρ (t • x)| := le_abs_self _
      _ = ‖ρ (t • x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ D₀ := hD₀ _ hxC
      _ ≤ Dmax := le_max_left _ _
  have hMass : μ Set.univ ≤ mass := by
    calc
      μ Set.univ = ∫⁻ x, ENNReal.ofReal (ρ (t • x)) ∂plainBallVolume 1 := by
        simp only [μ, weightedBallVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          plainBallVolume]
      _ ≤ ∫⁻ _, ENNReal.ofReal Dmax ∂plainBallVolume 1 := lintegral_mono_ae hDensity
      _ = mass := by rw [lintegral_const]
  have hSize : ∀ᵐ x ∂μ, ‖f x‖ ≤ Fmax := by
    apply hμ
    filter_upwards [hOnBall] with x hx
    have hxC := dilation_maps_unitClosed ht (hOne hx)
    have hfScale : f x = t ^ 2 * curvatureSize g A (t • x) :=
      curvatureSize_dilation hU ha g t x (hCU hxC)
    have ht2 : t ^ 2 ≤ 1 := by
      nlinarith [ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    rw [hfScale, norm_mul, Real.norm_of_nonneg (sq_nonneg t)]
    calc
      _ ≤ t ^ 2 * Fmax :=
        mul_le_mul_of_nonneg_left ((hF₀ _ hxC).trans (le_max_left _ _)) (sq_nonneg _)
      _ ≤ 1 * Fmax := mul_le_mul_of_nonneg_right ht2 hFmax
      _ = _ := one_mul _
  have hLp : eLpNorm f 3 μ ≤ bound := by
    refine (eLpNorm_le_of_ae_bound hf hSize).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hMass hExponent) bot_le
  have hMem : MemLp f 3 μ := hLp.trans_lt (lt_top_iff_ne_top.mpr hBoundFinite)
  exact ⟨hMem, ENNReal.toReal_mono hBoundFinite hLp⟩

theorem the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound :
    ExpectedActualFixedConnectionDilationEnergy := by
  intro U A g ρ hU hCU ha hg hρ hGeom
  have hF : ContinuousOn (curvatureSize g A) unitClosed :=
    originalCurvatureSize_continuousOn hU hCU ha hg (fun x hx => (hGeom x hx).1)
  have hρC : ContinuousOn ρ unitClosed := hρ.mono hCU
  refine ⟨?_, curvature_path_uniform_l3 hU hCU ha hF hρC⟩
  intro t ht
  by_cases hZero : t = 0
  · subst t
    exact zero_dilation_energy hU hCU ha
  · exact weighted_energy_at_positive_dilation hU hCU ha hF hρC
      (lt_of_le_of_ne ht.1 (Ne.symm hZero)) ht.2

#print axioms the_same_fixed_connection_dilation_keeps_its_actual_energy_and_l3_bound

#print axioms the_same_connection_dilation_has_its_actual_curvature_rows

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
