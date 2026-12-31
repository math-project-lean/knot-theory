import KnotHolonomy.ProofExecution20261113.OriginalAffineRescalingPreservesItsActualCurvatureMass

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B936:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f817d4e4d7a3_B936_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Coordinates := S4StereographicMetric.E4

private def affineHomeomorph (y : Coordinates) (ρ : ℝ) (hρ : ρ ≠ 0) :
    Coordinates ≃ₜ Coordinates :=
  (Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addLeft y)

private theorem affine_inverse (y : Coordinates) (ρ : ℝ) (hρ : ρ ≠ 0) (z : Coordinates) :
    (affineHomeomorph y ρ hρ).symm z = ρ⁻¹ • (z - y) := by
  apply (affineHomeomorph y ρ hρ).injective
  rw [Homeomorph.apply_symm_apply]
  change z = y + ρ • (ρ⁻¹ • (z - y))
  rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
  abel

private theorem affine_distance (y : Coordinates) (ρ : ℝ) (hρ : 0 < ρ)
    (x z : Coordinates) :
    dist (y + ρ • x) (y + ρ • z) = ρ * dist x z := by
  simp only [dist_eq_norm]
  have h : y + ρ • x - (y + ρ • z) = ρ • (x - z) := by
    rw [smul_sub]
    abel
  rw [h, norm_smul, Real.norm_of_nonneg hρ.le]

private theorem map_affine_volume (y : Coordinates) (ρ : ℝ) (hρ : 0 < ρ) :
    Measure.map (fun x : Coordinates => y + ρ • x) volume =
      ENNReal.ofReal ((ρ ^ 4)⁻¹) • (volume : Measure Coordinates) := by
  let addY : Coordinates → Coordinates := fun x => y + x
  let dilate : Coordinates → Coordinates := fun x => ρ • x
  have hAdd : MeasurePreserving addY volume volume := measurePreserving_add_left volume y
  have hDilate : Measurable dilate := (continuous_id.const_smul ρ).measurable
  have hRank : Module.finrank ℝ Coordinates = 4 := finrank_euclideanSpace_fin
  have hMapDilate : Measure.map dilate volume =
      ENNReal.ofReal ((ρ ^ 4)⁻¹) • (volume : Measure Coordinates) := by
    simpa only [hRank, abs_of_pos (inv_pos.mpr (pow_pos hρ 4))] using
      (Measure.map_addHaar_smul (volume : Measure Coordinates) hρ.ne')
  change Measure.map (addY ∘ dilate) volume = _
  rw [← Measure.map_map hAdd.measurable hDilate, hMapDilate,
    Measure.map_smul _ hAdd.measurable.aemeasurable, hAdd.map_eq]

run_cmd recordBoundary "ACTUAL_AFFINE_VOLUME_AND_INVERSE"

set_option linter.unusedTactic false in
theorem the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling :
let E4 := S4StereographicMetric.E4;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let μ : Measure E4 := volume;
  let dφ := fun (φ : E4 → ℝ) (j : Fin 4) (x : E4) =>
    fderiv ℝ φ x (S4StereographicMetric.basis j);
  let WD := fun (K O : Set E4) (j : Fin 4) (a aD : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => aD x * φ x) (μ.restrict K) ∧
      Integrable (fun x : E4 => a x * dφ φ j x) (μ.restrict K) ∧
      (∫ x : E4, aD x * φ x ∂(μ.restrict K)) =
        -(∫ x : E4, a x * dφ φ j x ∂(μ.restrict K));
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ) (H : Matrix (Fin m) (Fin m) ℝ),
  let F := fun (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
        (c : Fin m) (k : Fin 6) (x : E4) =>
    J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
    J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
    ∑ d : Fin m, ∑ e : Fin m,
      κ c d e * u d (ASDGeometry.pairFirst k) x * u e (ASDGeometry.pairSecond k) x;
  let pairInv := fun (G : G4) (j k : Fin 6) =>
    (G⁻¹) (ASDGeometry.pairFirst j) (ASDGeometry.pairFirst k) *
      (G⁻¹) (ASDGeometry.pairSecond j) (ASDGeometry.pairSecond k) -
    (G⁻¹) (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond k) *
      (G⁻¹) (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst k);
  let energy := fun (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
      (g : E4 → G4) (x : E4) =>
    ∑ c : Fin m, ∑ d : Fin m, ∑ j : Fin 6, ∑ k : Fin 6,
      H c d * (Real.sqrt (g x).det * pairInv (g x) j k) * F u J c j x * F u J d k x;
  ∀ (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (g : E4 → G4), (∀ c j i, WD K O j (u c i) (J c j i)) →
  ∀ (y : E4) (ρ : ℝ), 0 < ρ →
    let ψ : E4 → E4 := fun x => y + ρ • x;
    let Kρ := ψ ⁻¹' K;
    let Oρ := ψ ⁻¹' O;
    let uρ := fun c i x => ρ * u c i (ψ x);
    let Jρ := fun c j i x => ρ ^ 2 * J c j i (ψ x);
    let gρ := fun x => g (ψ x);
    IsCompact Kρ ∧ IsOpen Oρ ∧ Oρ ⊆ Kρ ∧
    (∀ c j i, WD Kρ Oρ j (uρ c i) (Jρ c j i)) ∧
    (∀ (x : E4) (r : ℝ),
      ψ '' Metric.ball x r = Metric.ball (ψ x) (ρ * r) ∧
      ψ '' Metric.closedBall x r = Metric.closedBall (ψ x) (ρ * r)) ∧
    (∀ (Q : Set E4), MeasurableSet Q →
      Measure.map ψ (μ.restrict Q) =
        ENNReal.ofReal ((ρ ^ 4)⁻¹) • μ.restrict (ψ '' Q)) ∧
    (∀ (x : E4) (c : Fin m) (k : Fin 6), F uρ Jρ c k x = ρ ^ 2 * F u J c k (ψ x)) ∧
    (∀ x : E4, energy uρ Jρ gρ x = ρ ^ 4 * energy u J g (ψ x)) ∧
    (∀ (Q : Set E4), MeasurableSet Q →
      (∫ x in Q, energy uρ Jρ gρ x) = ∫ x in ψ '' Q, energy u J g x) ∧
    (∀ (x : E4) (r : ℝ),
      (∫ z in Metric.closedBall x r, energy uρ Jρ gρ z) =
        ∫ z in Metric.closedBall (ψ x) (ρ * r), energy u J g z) := by
  intro E4 G4 μ dφ WD K O hK hO hOK m κ H F pairInv energy u J g hWeak y ρ hρ
    ψ Kρ Oρ uρ Jρ gρ
  let chart := affineHomeomorph y ρ hρ.ne'
  have hSurj : Function.Surjective ψ := chart.surjective
  have hEmb : MeasurableEmbedding ψ := chart.measurableEmbedding
  have hCompact : IsCompact Kρ := chart.isCompact_preimage.mpr hK
  have hOpen : IsOpen Oρ := hO.preimage chart.continuous
  have hSubset : Oρ ⊆ Kρ := Set.preimage_mono hOK
  have hDist (x z : E4) : dist (ψ x) (ψ z) = ρ * dist x z :=
    affine_distance y ρ hρ x z
  have hBalls (x : E4) (r : ℝ) :
      ψ '' Metric.ball x r = Metric.ball (ψ x) (ρ * r) ∧
        ψ '' Metric.closedBall x r = Metric.closedBall (ψ x) (ρ * r) := by
    constructor
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change dist (ψ w) (ψ x) < ρ * r
        rw [hDist]
        exact (mul_lt_mul_iff_of_pos_left hρ).mpr hw
      · intro hz
        obtain ⟨w, rfl⟩ := hSurj z
        change dist (ψ w) (ψ x) < ρ * r at hz
        rw [hDist] at hz
        exact ⟨w, (mul_lt_mul_iff_of_pos_left hρ).mp hz, rfl⟩
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change dist (ψ w) (ψ x) ≤ ρ * r
        rw [hDist]
        exact (mul_le_mul_iff_of_pos_left hρ).mpr hw
      · intro hz
        obtain ⟨w, rfl⟩ := hSurj z
        change dist (ψ w) (ψ x) ≤ ρ * r at hz
        rw [hDist] at hz
        exact ⟨w, (mul_le_mul_iff_of_pos_left hρ).mp hz, rfl⟩
  let factor := ENNReal.ofReal ((ρ ^ 4)⁻¹)
  have hFactor : factor.toReal = (ρ ^ 4)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hρ.le 4))
  have hFactorFinite : factor ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hMapAll : Measure.map ψ μ = factor • μ := map_affine_volume y ρ hρ
  have hMap (Q : Set E4) : Measure.map ψ (μ.restrict Q) = factor • μ.restrict (ψ '' Q) := by
    calc
      Measure.map ψ (μ.restrict Q) = (Measure.map ψ μ).restrict (ψ '' Q) := by
        rw [hEmb.restrict_map, Set.preimage_image_eq Q hEmb.injective]
      _ = _ := by rw [hMapAll, Measure.restrict_smul]
  have hIntegral (Q : Set E4) (f : E4 → ℝ) :
      (∫ x, f (ψ x) ∂(μ.restrict Q)) = (ρ ^ 4)⁻¹ * (∫ x, f x ∂(μ.restrict (ψ '' Q))) := by
    calc
      _ = ∫ x, f x ∂Measure.map ψ (μ.restrict Q) := (hEmb.integral_map f).symm
      _ = _ := by rw [hMap Q, integral_smul_measure, hFactor, smul_eq_mul]
  have hImageK : ψ '' Kρ = K := Set.image_preimage_eq K hSurj
  have hMapK : Measure.map ψ (μ.restrict Kρ) = factor • μ.restrict K := by
    rw [hMap Kρ, hImageK]
  have hPullIntegrable (f : E4 → ℝ) (hf : Integrable f (μ.restrict K)) :
      Integrable (fun x => ρ ^ 2 * f (ψ x)) (μ.restrict Kρ) := by
    have hWeighted : Integrable f (Measure.map ψ (μ.restrict Kρ)) := by
      rw [hMapK]
      exact hf.smul_measure hFactorFinite
    exact (hWeighted.comp_measurable hEmb.measurable).const_mul _
  have hTwo : ρ ^ 2 ≠ 0 := pow_ne_zero _ hρ.ne'
  have hFour : ρ ^ 4 ≠ 0 := pow_ne_zero _ hρ.ne'
  have hWeakFactor : ρ ^ 2 * (ρ ^ 4)⁻¹ = (ρ ^ 2)⁻¹ := by
    apply mul_left_cancel₀ hTwo
    calc
      ρ ^ 2 * (ρ ^ 2 * (ρ ^ 4)⁻¹) = ρ ^ 4 * (ρ ^ 4)⁻¹ := by ring
      _ = ρ ^ 2 * (ρ ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hFour, mul_inv_cancel₀ hTwo]
  have hWeakIntegral (f : E4 → ℝ) :
      (∫ x, ρ ^ 2 * f (ψ x) ∂(μ.restrict Kρ)) = (ρ ^ 2)⁻¹ * (∫ x, f x ∂(μ.restrict K)) := by
    rw [integral_const_mul, hIntegral Kρ, hImageK, ← mul_assoc, hWeakFactor]
  run_tac liftM (recordBoundary "ACTUAL_RESTRICTED_MAP_AND_RHO_INVERSE_SQUARE")

  have hInv : (chart.symm : E4 → E4) = fun z => ρ⁻¹ • (z - y) :=
    funext (affine_inverse y ρ hρ.ne')
  have hInvSmooth : ContDiff ℝ ∞ (chart.symm : E4 → E4) := by
    rw [hInv]
    exact (contDiff_id.sub contDiff_const).const_smul _
  have hInvDerivative (z : E4) :
      HasFDerivAt (chart.symm : E4 → E4) (ρ⁻¹ • ContinuousLinearMap.id ℝ E4) z := by
    rw [hInv]
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).const_smul ρ⁻¹
  have hWeakRescaled (c : Fin m) (j i : Fin 4) : WD Kρ Oρ j (uρ c i) (Jρ c j i) := by
    intro φ hφ hφCompact hφSupport
    let test : E4 → ℝ := φ ∘ chart.symm
    have hTestSmooth : ContDiff ℝ ∞ test := hφ.comp hInvSmooth
    have hSupport : tsupport test = chart.symm ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ chart.symm
    have hTestCompact : HasCompactSupport test := by
      change IsCompact (tsupport test)
      rw [hSupport]
      exact chart.symm.isCompact_preimage.mpr hφCompact
    have hTestSupport : tsupport test ⊆ O := by
      rw [hSupport]
      intro z hz
      have hz' := hφSupport hz
      change ψ (chart.symm z) ∈ O at hz'
      rw [show ψ (chart.symm z) = z from chart.apply_symm_apply z] at hz'
      exact hz'
    have hValue (x : E4) : test (ψ x) = φ x :=
      congrArg φ (chart.symm_apply_apply x)
    have hTestDerivative (x : E4) : dφ test j (ψ x) = ρ⁻¹ * dφ φ j x := by
      have hDifferentiable : Differentiable ℝ φ := hφ.differentiable (by simp)
      have hChain :=
        (hDifferentiable (chart.symm (ψ x))).hasFDerivAt.comp (ψ x) (hInvDerivative (ψ x))
      have hRead : fderiv ℝ test (ψ x) =
          (fderiv ℝ φ (chart.symm (ψ x))).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ E4) :=
        hChain.fderiv
      unfold dφ
      rw [hRead]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul]
      rw [show chart.symm (ψ x) = x from chart.symm_apply_apply x]
    let left : E4 → ℝ := fun z => J c j i z * test z
    let right : E4 → ℝ := fun z => u c i z * dφ test j z
    have hOriginal := hWeak c j i test hTestSmooth hTestCompact hTestSupport
    have hL : (fun x => Jρ c j i x * φ x) = fun x => ρ ^ 2 * left (ψ x) := by
      funext x
      rw [show left (ψ x) = J c j i (ψ x) * φ x by simp only [left, hValue]]
      dsimp only [Jρ]
      ring
    have hR : (fun x => uρ c i x * dφ φ j x) = fun x => ρ ^ 2 * right (ψ x) := by
      funext x
      have hρInv : ρ ^ 2 * ρ⁻¹ = ρ := by
        rw [pow_two, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
      dsimp only [uρ, right]
      rw [hTestDerivative x]
      calc
        _ = (ρ ^ 2 * ρ⁻¹) * u c i (ψ x) * dφ φ j x := by rw [hρInv]
        _ = _ := by ring
    have hEq : (∫ x, left x ∂(μ.restrict K)) = -(∫ x, right x ∂(μ.restrict K)) :=
      hOriginal.2.2
    refine ⟨hL.symm ▸ hPullIntegrable left hOriginal.1, hR.symm ▸ hPullIntegrable right hOriginal.2.1, ?_⟩
    change (∫ x, (fun z => Jρ c j i z * φ z) x ∂(μ.restrict Kρ)) =
      -(∫ x, (fun z => uρ c i z * dφ φ j z) x ∂(μ.restrict Kρ))
    rw [hL, hR, hWeakIntegral left, hWeakIntegral right, hEq, mul_neg]
  run_tac liftM (recordBoundary "SAME_WEAK_TEST_IDENTITY_AND_BOTH_INTEGRABILITIES")

  have hCurvature (x : E4) (c : Fin m) (k : Fin 6) : F uρ Jρ c k x = ρ ^ 2 * F u J c k (ψ x) := by
    have hBracket :
        (∑ a : Fin m, ∑ b : Fin m,
          κ c a b * uρ a (ASDGeometry.pairFirst k) x * uρ b (ASDGeometry.pairSecond k) x) =
        ρ ^ 2 * (∑ a : Fin m, ∑ b : Fin m,
          κ c a b * u a (ASDGeometry.pairFirst k) (ψ x) * u b (ASDGeometry.pairSecond k) (ψ x)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [uρ]
      ring
    unfold F
    rw [hBracket]
    dsimp only [Jρ]
    ring
  have hDensity (x : E4) : energy uρ Jρ gρ x = ρ ^ 4 * energy u J g (ψ x) := by
    unfold energy
    simp only [gρ, hCurvature, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hMass (Q : Set E4) :
      (∫ x in Q, energy uρ Jρ gρ x) = ∫ x in ψ '' Q, energy u J g x := by
    simp_rw [hDensity]
    rw [integral_const_mul, hIntegral Q, ← mul_assoc, mul_inv_cancel₀ hFour, one_mul]
  run_tac liftM (recordBoundary "SAME_RHO_SQUARED_CURVATURE_AND_FINITE_REGION_MASS")
  refine ⟨hCompact,hOpen,hSubset,hWeakRescaled,hBalls,fun Q _ => hMap Q,hCurvature,hDensity,
    fun Q _ => hMass Q,?_⟩
  intro x r
  rw [hMass (Metric.closedBall x r), (hBalls x r).2]

run_cmd recordBoundary "EXACT_WEAK_AFFINE_CURVATURE_AND_MASS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
