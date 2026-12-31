import KnotHolonomy.ProofExecution20261113.OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualSmoothMetric

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball ClosedBall Sphere MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation (pullGram)

def actualAffineScale (y : E4) (r : ℝ) (x : E4) : E4 := y + r • x

def actualCentredRotation (x₀ : E4) (rot : E4 ≃ₗᵢ[ℝ] E4) (x : E4) : E4 :=
  x₀ + rot (x - x₀)

def ExpectedActualLocalMetricHasOneExactSmoothUnitRepresentative : Prop :=
  ∀ (U : Set E4) (x₀ : E4) (g : MetricField),
    IsOpen U → x₀ ∈ U → (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
    ∃ (r : ℝ) (ĝ «Ĝ» : MetricField) («ρ̂» : E4 → ℝ) («n̂» : Sphere → Fin 4 → ℝ),
      0 < r ∧ (∀ x ∈ ClosedBall, actualAffineScale x₀ r x ∈ U) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => ĝ x i j)) ∧
      (∀ x ∈ ClosedBall, (ĝ x).PosDef ∧ ĝ x = g (actualAffineScale x₀ r x)) ∧
      ĝ 0 = 1 ∧ physicalCoefficientRows ĝ «ρ̂» «Ĝ» «n̂»

def ExpectedActualMovedScaleStaysInTheSameNormalizedBall : Prop :=
  ∀ (x₀ : E4) (R : ℝ) (y : ℕ → E4) (s : ℕ → ℝ),
    0 < R → Tendsto y atTop (nhds x₀) → Tendsto s atTop (nhds 0) →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ ClosedBall,
      ‖R⁻¹ • (actualAffineScale (y n) (s n) x - x₀)‖ < ε

def ExpectedActualMovedScaleIntertwinesTheSameDeckRotation : Prop :=
  ∀ (x₀ y : E4) (s : ℝ) (rot : E4 ≃ₗᵢ[ℝ] E4),
    rot (y - x₀) = y - x₀ →
    ∀ x, actualAffineScale y s (rot x) = actualCentredRotation x₀ rot (actualAffineScale y s x)

def ExpectedActualMovedRescalingHasItsPhysicalSmoothMetricCoefficients : Prop :=
  ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (U : Set E4) (x₀ : E4) (g : MetricField),
    IsOpen U → x₀ ∈ U → (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
    (∀ (γ : Γ) x, x ∈ U → actualCentredRotation x₀ (rot γ) x ∈ U →
      g (actualCentredRotation x₀ (rot γ) x) = pullGram (rot γ) (g x)) →
    ∀ (y : ℕ → E4) (s : ℕ → ℝ),
      Tendsto y atTop (nhds x₀) → Tendsto s atTop (nhds 0) → (∀ n, 0 < s n) →
      (∀ n γ, rot γ (y n - x₀) = y n - x₀) →
      ∀ ε > (0 : ℝ), ∀ η₀ > (0 : ℝ), ∀ η₁ > (0 : ℝ),
        ∀ᶠ n in atTop,
          ∃ (gₙ Gₙ : MetricField) (ρₙ : E4 → ℝ) (nₙ : Sphere → Fin 4 → ℝ),
            (∀ i j, ContDiff ℝ ∞ (fun x => gₙ x i j)) ∧
            physicalCoefficientRows gₙ ρₙ Gₙ nₙ ∧
            (∀ x ∈ ClosedBall, actualAffineScale (y n) (s n) x ∈ U ∧ (gₙ x).PosDef ∧
              gₙ x = g (actualAffineScale (y n) (s n) x)) ∧
            (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
              fderiv ℝ (fun z => gₙ z i j) x (S4StereographicMetric.basis k) =
                s n * fderiv ℝ (fun z => g z i j) (actualAffineScale (y n) (s n) x)
                    (S4StereographicMetric.basis k)) ∧
            (∀ x ∈ ClosedBall, ‖gₙ x - 1‖ < ε) ∧
            (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((gₙ x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) ∧
            (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(Gₙ x - 1) i j| ≤ η₀) ∧
            (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
              |fderiv ℝ (fun z => Gₙ z i j) x (S4StereographicMetric.basis k)| ≤ η₁) ∧
            ∀ (γ : Γ) x, x ∈ ClosedBall →
              ρₙ (rot γ x) = ρₙ x ∧
              (gₙ (rot γ x))⁻¹ = pullGram (rot γ) ((gₙ x)⁻¹) ∧
              ∀ i j : Fin 4, Gₙ (rot γ x) i j = ∑ k : Fin 4, ∑ l : Fin 4,
                rotationEntry (rot γ) i k * Gₙ x k l * rotationEntry (rot γ) j l

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds
  (the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds)
open private rotated_closed_ball pullGram_entry common_derivative_bound same_deck_coefficient_rows from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation

private theorem smooth_affine (y : E4) (r : ℝ) : ContDiff ℝ ∞ (actualAffineScale y r) :=
  contDiff_const.add (contDiff_id.const_smul r)

private theorem affine_derivative (f : E4 → ℝ) (y : E4) (r : ℝ) (x v : E4)
    (hf : DifferentiableAt ℝ f (actualAffineScale y r x)) :
    fderiv ℝ (fun z => f (actualAffineScale y r z)) x v =
      r * fderiv ℝ f (actualAffineScale y r x) v := by
  have hMap : HasFDerivAt (actualAffineScale y r) (r • ContinuousLinearMap.id ℝ E4) x :=
    ((hasFDerivAt_id x).const_smul r).const_add y
  have h := (hf.hasFDerivAt.comp x hMap).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] using
      congrArg (fun D : E4 →L[ℝ] ℝ => D v) h

private theorem norm_le_one_of_closed {x : E4} (hx : x ∈ ClosedBall) : ‖x‖ ≤ 1 := by
  simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right] using hx

private theorem closed_of_norm_le_one {x : E4} (hx : ‖x‖ ≤ 1) : x ∈ ClosedBall := by
  simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right] using hx

private theorem fixed_scale_fits_outer_ball (U : Set E4) (x₀ : E4)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ R > (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : E4) 2, actualAffineScale x₀ R x ∈ U := by
  obtain ⟨δ, hδ, hSub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  let R := δ / 4
  have hR : 0 < R := div_pos hδ (by norm_num)
  refine ⟨R, hR, fun x hx => hSub ?_⟩
  have hx' : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖x₀ + R • x - x₀‖ < δ
  have he : x₀ + R • x - x₀ = R • x := by abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  calc
    _ ≤ R * 2 := mul_le_mul_of_nonneg_left hx' hR.le
    _ < δ := by dsimp only [R]; linarith

private theorem smooth_cutoff_entry
    (U : Set E4) (hU : IsOpen U) (f : E4 → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (A : E4 → E4) (hA : ContDiff ℝ ∞ A) (b : ContDiffBump (0 : E4))
    (hFits : ∀ x ∈ Metric.closedBall (0 : E4) b.rOut, A x ∈ U) :
    ContDiff ℝ ∞ (fun x => b x * f (A x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (b : E4 → ℝ)
  · rw [b.tsupport_eq] at hx
    exact b.contDiffAt.mul ((hf.contDiffAt (hU.mem_nhds (hFits x hx))).comp x hA.contDiffAt)
  · have he : (b : E4 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E4 => (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [he] with z hz
    change b z = 0 at hz
    rw [hz, zero_mul]

private theorem actual_unit_coefficient_rows (g : MetricField)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) :
    ∃ (ρ : E4 → ℝ) (G : MetricField) (n : Sphere → Fin 4 → ℝ),
      physicalCoefficientRows g ρ G n := by
  have supplied := the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds g hg hPos
  obtain ⟨ρ, β, G, n, mρ, Mρ, mβ, Mβ, Lβ, K, m₀, m₁, hρ, _, hG, hBounds, hCoeff, hNormal, _⟩ :=
    supplied
  refine ⟨ρ, G, n, hρ, hG, ?_, fun θ => (hNormal θ).2.1⟩
  intro x hx
  have h := hCoeff x hx
  exact ⟨hBounds.1.trans_le h.2.2.1, h.1, h.2.1⟩

theorem the_same_actual_local_metric_has_its_exact_smooth_unit_representative :
    ExpectedActualLocalMetricHasOneExactSmoothUnitRepresentative := by
  intro U x₀ g hU hx₀ hg hPos hg₀
  obtain ⟨R, hR, hFits⟩ := fixed_scale_fits_outer_ball U x₀ hU hx₀
  let A := actualAffineScale x₀ R
  let b : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩
  let ĝ : MetricField := fun x => b x • g (A x)
  have hSmooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x => ĝ x i j) :=
    smooth_cutoff_entry U hU (fun x => g x i j) (hg i j) A (smooth_affine x₀ R) b hFits
  have hU₁ (x : E4) (hx : x ∈ ClosedBall) : A x ∈ U :=
    hFits x (Metric.closedBall_subset_closedBall (by norm_num) hx)
  have hEq (x : E4) (hx : x ∈ ClosedBall) : ĝ x = g (A x) := by
    change b x • g (A x) = g (A x)
    rw [b.one_of_mem_closedBall hx, one_smul]
  have hSPD (x : E4) (hx : x ∈ ClosedBall) : (ĝ x).PosDef := by
    rw [hEq x hx]
    exact hPos _ (hU₁ x hx)
  have hZero : ĝ 0 = 1 := by
    rw [hEq 0 (Metric.mem_closedBall_self zero_le_one)]
    simpa only [A, actualAffineScale, smul_zero, add_zero] using hg₀
  obtain ⟨rhoHat, weightedHat, normalHat, hRows⟩ := actual_unit_coefficient_rows ĝ hSmooth hSPD
  exact ⟨R, ĝ, weightedHat, rhoHat, normalHat, hR, hU₁, hSmooth, fun x hx => ⟨hSPD x hx, hEq x hx⟩, hZero, hRows⟩

set_option maxHeartbeats 350000 in
private theorem affine_sub_center (x₀ y : E4) (s : ℝ) (x : E4) :
    actualAffineScale y s x - x₀ = (y - x₀) + s • x := by
  unfold actualAffineScale
  abel

private def normalizedPoint (x₀ : E4) (R : ℝ) (y : E4) (s : ℝ) (x : E4) : E4 :=
  R⁻¹ • (actualAffineScale y s x - x₀)

set_option maxHeartbeats 350000 in
private theorem normalized_affine (x₀ : E4) (R : ℝ) (y : E4) (s : ℝ) :
    normalizedPoint x₀ R y s = actualAffineScale (R⁻¹ • (y - x₀)) (R⁻¹ * s) := by
  funext x
  unfold normalizedPoint
  rw [affine_sub_center, smul_add, smul_smul]
  rfl

set_option maxHeartbeats 350000 in
private theorem same_physical_point (x₀ : E4) (R : ℝ) (hR : R ≠ 0)
    (y : E4) (s : ℝ) (x : E4) :
    actualAffineScale x₀ R (normalizedPoint x₀ R y s x) = actualAffineScale y s x := by
  change x₀ + R • (R⁻¹ • (actualAffineScale y s x - x₀)) = actualAffineScale y s x
  rw [smul_smul, mul_inv_cancel₀ hR, one_smul]
  abel

set_option maxHeartbeats 350000 in
theorem the_same_actual_moved_scale_stays_in_the_normalized_ball :
    ExpectedActualMovedScaleStaysInTheSameNormalizedBall := by
  intro x₀ R y s hR hy hs ε hε
  have hh : 0 < R * ε / 2 := half_pos (mul_pos hR hε)
  have hY : ∀ᶠ n in atTop, ‖y n - x₀‖ < R * ε / 2 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hy _ hh
  have hS : ∀ᶠ n in atTop, |s n| < R * ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hs _ hh
  filter_upwards [hY, hS] with n hnY hnS
  intro x hx
  have hScale : ‖s n • x‖ ≤ |s n| := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_le_one_of_closed hx) (abs_nonneg _)
  rw [affine_sub_center, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  calc
    _ ≤ R⁻¹ * (‖y n - x₀‖ + ‖s n • x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hR.le)
    _ < R⁻¹ * (R * ε / 2 + R * ε / 2) :=
      mul_lt_mul_of_pos_left (add_lt_add hnY (hScale.trans_lt hnS)) (inv_pos.mpr hR)
    _ = ε := by
      rw [add_halves, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]

set_option maxHeartbeats 350000 in
theorem the_same_actual_moved_scale_intertwines_the_original_deck_rotation :
    ExpectedActualMovedScaleIntertwinesTheSameDeckRotation := by
  intro x₀ y s rot hFixed x
  unfold actualCentredRotation
  rw [affine_sub_center, rot.map_add, rot.map_smul, hFixed]
  unfold actualAffineScale
  abel

set_option maxHeartbeats 350000 in
private theorem uniform_near_normalized_origin (g G : MetricField) (ρ : E4 → ℝ)
    (n : Sphere → Fin 4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) (hZero : g 0 = 1)
    (hRows : physicalCoefficientRows g ρ G n)
    (ε : ℝ) (hε : 0 < ε) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∀ᶠ x : E4 in 𝓝 0,
      ‖g x - 1‖ < ε ∧
      (∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| < (1 / 128 : ℝ)) ∧
      ∀ i j : Fin 4, |(G x - 1) i j| < η₀ := by
  obtain ⟨_, hG, hCoeff, _⟩ := hRows
  have h₀ : (0 : E4) ∈ ClosedBall := Metric.mem_closedBall_self zero_le_one
  have hρ₀ : ρ 0 = 1 := by
    rw [(hCoeff _ h₀).2.1, hZero, Matrix.det_one, Real.sqrt_one]
  have hG₀ : G 0 = 1 := by
    rw [(hCoeff _ h₀).2.2, hρ₀, hZero, inv_one, one_smul]
  have hCont : Continuous g := continuous_matrix fun i j => (hg i j).continuous
  have hNorm : Continuous (fun x : E4 => ‖g x - 1‖) := (hCont.sub continuous_const).norm
  have hNear : ∀ᶠ x : E4 in 𝓝 0, ‖g x - 1‖ < ε := by
    apply (isOpen_lt hNorm continuous_const).mem_nhds
    change ‖g 0 - 1‖ < ε
    simpa only [hZero, sub_self, norm_zero] using hε
  have hScalarInv : ContinuousAt (Ring.inverse : ℝ → ℝ) (g 0).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hPos _ h₀).det_pos.ne'
  have hInv : ContinuousAt (fun x : E4 => (g x)⁻¹) 0 :=
    (continuousAt_matrix_inv (g 0) hScalarInv).comp hCont.continuousAt
  have hNearInv : ∀ᶠ x : E4 in 𝓝 0, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| < (1 / 128 : ℝ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h : ContinuousAt (fun x : E4 => ((g x)⁻¹) i j) 0 :=
      (continuous_id.matrix_elem i j).continuousAt.comp hInv
    simpa only [Real.dist_eq, hZero, inv_one, Matrix.sub_apply] using
      Metric.tendsto_nhds.mp h (1 / 128 : ℝ) (by norm_num)
  have hNearG : ∀ᶠ x : E4 in 𝓝 0, ∀ i j : Fin 4, |(G x - 1) i j| < η₀ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h : ContinuousAt (fun x : E4 => G x i j) 0 := (hG i j).continuous.continuousAt
    simpa only [Real.dist_eq, hG₀, Matrix.sub_apply] using Metric.tendsto_nhds.mp h η₀ hη₀
  exact hNear.and (hNearInv.and hNearG)

private theorem smooth_normalized_point (x₀ : E4) (R : ℝ) (y : E4) (s : ℝ) :
    ContDiff ℝ ∞ (normalizedPoint x₀ R y s) := by
  rw [normalized_affine]
  exact smooth_affine _ _

private theorem normalized_derivative (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (x₀ : E4) (R : ℝ) (y : E4) (s : ℝ) (x v : E4) :
    fderiv ℝ (fun z => f (normalizedPoint x₀ R y s z)) x v =
      (R⁻¹ * s) * fderiv ℝ f (normalizedPoint x₀ R y s x) v := by
  rw [normalized_affine]
  exact affine_derivative f _ _ x v (hf.differentiable (by simp) _)

set_option maxHeartbeats 10000000 in
theorem the_same_actual_moved_rescaling_has_its_physical_smooth_metric_coefficients :
    ExpectedActualMovedRescalingHasItsPhysicalSmoothMetricCoefficients.{u} := by
  intro Γ rot U x₀ g hU hx₀ hg hPos hg₀ hDeck y s hy hs hs_pos hFixed ε hε η₀ hη₀ η₁ hη₁
  obtain ⟨R, ĝ, weightedHat, rhoHat, normalHat, hR, hFits, hSmooth, hOriginal, hZero, hRows⟩ :=
    the_same_actual_local_metric_has_its_exact_smooth_unit_representative U x₀ g hU hx₀ hg hPos hg₀
  have hSPD (x : E4) (hx : x ∈ ClosedBall) : (ĝ x).PosDef := (hOriginal x hx).1
  have hNear := uniform_near_normalized_origin ĝ weightedHat rhoHat normalHat hSmooth hSPD hZero
    hRows ε hε η₀ hη₀
  obtain ⟨d, hd, hNearby⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨hρ, hG, hCoeff, _⟩ := hRows
  obtain ⟨M, hM, hBoundG⟩ := common_derivative_bound weightedHat hG
  have hMoved := the_same_actual_moved_scale_stays_in_the_normalized_ball x₀ R y s hR hy hs
    (min 1 d) (lt_min zero_lt_one hd)
  have hScaleLimit : Tendsto (fun n => R⁻¹ * s n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := R⁻¹)).mul hs
  have hSmallScale : ∀ᶠ n in atTop, R⁻¹ * s n < η₁ / M :=
    (tendsto_order.1 hScaleLimit).2 _ (div_pos hη₁ hM)
  filter_upwards [hMoved, hSmallScale] with n hn hnScale
  let q := normalizedPoint x₀ R (y n) (s n)
  let gₙ : MetricField := ĝ ∘ q
  let Gₙ : MetricField := weightedHat ∘ q
  let ρₙ : E4 → ℝ := rhoHat ∘ q
  let nₙ := normalFromGram gₙ
  have hQ : ContDiff ℝ ∞ q := smooth_normalized_point x₀ R (y n) (s n)
  have hSmall (x : E4) (hx : x ∈ ClosedBall) : ‖q x‖ < 1 := (hn x hx).trans_le (min_le_left _ _)
  have hInside (x : E4) (hx : x ∈ ClosedBall) : q x ∈ ClosedBall :=
    closed_of_norm_le_one (hSmall x hx).le
  have hNeigh (x : E4) (hx : x ∈ ClosedBall) : q x ∈ Metric.ball 0 d := by
    apply Metric.mem_ball.2
    rw [dist_zero_right]
    exact (hn x hx).trans_le (min_le_right _ _)
  have hExact (x : E4) (hx : ‖q x‖ ≤ 1) :
      actualAffineScale (y n) (s n) x ∈ U ∧ (gₙ x).PosDef ∧
        gₙ x = g (actualAffineScale (y n) (s n) x) := by
    have hLocal := closed_of_norm_le_one hx
    have hPoint : actualAffineScale x₀ R (q x) = actualAffineScale (y n) (s n) x :=
      same_physical_point x₀ R hR.ne' (y n) (s n) x
    refine ⟨?_, (hOriginal _ hLocal).1, ?_⟩
    · rw [← hPoint]
      exact hFits _ hLocal
    · rw [← hPoint]
      exact (hOriginal _ hLocal).2
  have hRowsₙ : physicalCoefficientRows gₙ ρₙ Gₙ nₙ :=
    ⟨hρ.comp hQ, fun i j => (hG i j).comp hQ, fun x hx => hCoeff _ (hInside x hx), fun _ => rfl⟩
  refine ⟨gₙ, Gₙ, ρₙ, nₙ, fun i j => (hSmooth i j).comp hQ, hRowsₙ,
    fun x hx => hExact x (hSmall x hx).le, ?_,
    fun x hx => (hNearby (hNeigh x hx)).1,
    fun x hx i j => ((hNearby (hNeigh x hx)).2.1 i j).le,
    fun x hx i j => ((hNearby (hNeigh x hx)).2.2 i j).le, ?_, ?_⟩
  · intro x hx i j k
    have hOpenNear : ∀ᶠ z in 𝓝 x, ‖q z‖ < 1 :=
      (isOpen_lt hQ.continuous.norm continuous_const).mem_nhds (hSmall x hx)
    have hSame : (fun z => gₙ z i j) =ᶠ[𝓝 x] fun z => g (actualAffineScale (y n) (s n) z) i j := by
      filter_upwards [hOpenNear] with z hz
      exact congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => m i j) (hExact z hz.le).2.2
    rw [hSame.fderiv_eq]
    exact affine_derivative (fun z => g z i j) (y n) (s n) x _
      (((hg i j).contDiffAt (hU.mem_nhds (hExact x (hSmall x hx).le).1)).differentiableAt (by simp))
  · intro x hx i j k
    change |fderiv ℝ (fun z => weightedHat (normalizedPoint x₀ R (y n) (s n) z) i j) x
      (S4StereographicMetric.basis k)| ≤ η₁
    have hNonneg : 0 ≤ R⁻¹ * s n := mul_nonneg (inv_nonneg.mpr hR.le) (hs_pos n).le
    rw [normalized_derivative (fun z => weightedHat z i j) (hG i j), abs_mul, abs_of_nonneg hNonneg]
    exact (mul_le_mul_of_nonneg_left (hBoundG _ (hInside x hx) i j k) hNonneg).trans
      ((le_div_iff₀ hM).mp hnScale.le)
  · intro γ x hx
    have hx' := rotated_closed_ball (rot γ) hx
    have hSame := the_same_actual_moved_scale_intertwines_the_original_deck_rotation
      x₀ (y n) (s n) (rot γ) (hFixed n γ) x
    have hAt := hExact x (hSmall x hx).le
    have hAtRot := hExact (rot γ x) (hSmall _ hx').le
    have hUrot : actualCentredRotation x₀ (rot γ) (actualAffineScale (y n) (s n) x) ∈ U := by
      rw [← hSame]
      exact hAtRot.1
    have hDeckₙ : gₙ (rot γ x) = pullGram (rot γ) (gₙ x) := by
      rw [hAtRot.2.2, hSame, hAt.2.2]
      exact hDeck γ _ hAt.1 hUrot
    have hDeckRows := same_deck_coefficient_rows gₙ Gₙ ρₙ (rot γ)
      (fun z hz => (hExact z (hSmall z hz).le).2.1) hRowsₙ.2.2.1 hx hDeckₙ
    refine ⟨hDeckRows.1, hDeckRows.2.1, fun i j => ?_⟩
    rw [hDeckRows.2.2]
    exact pullGram_entry (rot γ) (Gₙ x) i j

#print axioms the_same_actual_local_metric_has_its_exact_smooth_unit_representative
#print axioms the_same_actual_moved_scale_stays_in_the_normalized_ball
#print axioms the_same_actual_moved_scale_intertwines_the_original_deck_rotation
#print axioms the_same_actual_moved_rescaling_has_its_physical_smooth_metric_coefficients

end KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualSmoothMetric
