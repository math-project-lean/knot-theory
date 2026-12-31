import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualSmoothMetric
import KnotHolonomy.ProofExecution20261113.OriginalRescalingSuppliesItsActualMetricChristoffelAndForcing

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingCombinesItsActualMetricAndForcing

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball ClosedBall Sphere MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation (pullGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalMovedRescalingHasItsActualSmoothMetric (actualAffineScale actualCentredRotation)

def nativeMetricDerivative (g : MetricField) (x : E4) (j i l : Fin 4) : ℝ :=
  fderiv ℝ (fun z => g z i l) x (S4StereographicMetric.basis j)

def nativeChristoffel (g : MetricField) (x : E4) (j i k : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, (g x)⁻¹ k l *
    (nativeMetricDerivative g x j i l + nativeMetricDerivative g x i j l -
      nativeMetricDerivative g x l j i)

def ExpectedActualAffineMetricRowsDetermineTheSameChristoffel : Prop :=
  ∀ (g q : MetricField) (x z : E4) (s : ℝ),
    q x = g z →
    (∀ i j l, nativeMetricDerivative q x j i l = s * nativeMetricDerivative g z j i l) →
    ∀ j i k, nativeChristoffel q x j i k = s * nativeChristoffel g z j i k

def ExpectedSameSquareScaledForcingHasItsVanishingThreshold : Prop :=
  ∀ (K : Set E4) (m : ℕ) (s : ℕ → ℝ)
    (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ) (M : ℝ),
    Tendsto s atTop (nhds 0) →
    (∀ n c k, ∀ᵐ x ∂(volume : Measure E4).restrict K, ‖ζ n c k x‖ ≤ s n ^ 2 * M) →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ c k,
      ∀ᵐ x ∂(volume : Measure E4).restrict K, ‖ζ n c k x‖ ≤ ε

def ExpectedActualMovingRescalingHasOnePhysicalMetricAndForcingStage : Prop :=
  ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (U : Set E4) (x₀ : E4) (g : MetricField),
    IsOpen U → x₀ ∈ U → (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
    (∀ (γ : Γ) x, x ∈ U → actualCentredRotation x₀ (rot γ) x ∈ U →
      g (actualCentredRotation x₀ (rot γ) x) = pullGram (rot γ) (g x)) →
    ∀ (y : ℕ → E4) (s : ℕ → ℝ),
      Tendsto y atTop (nhds x₀) → Tendsto s atTop (nhds 0) → (∀ n, 0 < s n) →
      (∀ n γ, rot γ (y n - x₀) = y n - x₀) →
      ∀ (m : ℕ) (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ) (M : ℝ), 0 ≤ M →
        (∀ n c k, AEStronglyMeasurable (ζ n c k) ((volume : Measure E4).restrict U)) →
        (∀ n c k, ∀ᵐ x ∂(volume : Measure E4).restrict U, ‖ζ n c k x‖ ≤ M) →
        ∃ (W : Set E4) (gm : ℕ → MetricField) (C : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (Z : ℕ → Fin m → Fin 6 → E4 → ℝ),
          IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable fun x => (gm n x)⁻¹ j i) ∧
          (∀ n j i k, Measurable fun x => C n x j i k) ∧
          (∀ n x, actualAffineScale (y n) (s n) x ∈ W →
            gm n x = g (actualAffineScale (y n) (s n) x) ∧
            (∀ j i k, C n x j i k = s n * nativeChristoffel g (actualAffineScale (y n) (s n) x) j i k) ∧
            ∀ c k, Z n c k x = s n ^ 2 * ζ n c k (actualAffineScale (y n) (s n) x)) ∧
          (∀ K : Set E4, IsCompact K →
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε) ∧
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i,
              ‖(gm n x)⁻¹ j i - (1 : Matrix (Fin 4) (Fin 4) ℝ) j i‖ ≤ ε) ∧
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖C n x j i k‖ ≤ ε) ∧
            (∀ n c k, MemLp (Z n c k) ⊤ ((volume : Measure E4).restrict K)) ∧
            (∀ n c k, ∀ᵐ x ∂(volume : Measure E4).restrict K, ‖Z n c k x‖ ≤ s n ^ 2 * M) ∧
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ c k,
              ∀ᵐ x ∂(volume : Measure E4).restrict K, ‖Z n c k x‖ ≤ ε)) ∧
          ∀ ε > (0 : ℝ), ∀ η₀ > (0 : ℝ), ∀ η₁ > (0 : ℝ), ∀ᶠ n in atTop,
            ∃ (q G : MetricField) (d : E4 → ℝ) (ν : Sphere → Fin 4 → ℝ),
              (∀ i j, ContDiff ℝ ∞ (fun x => q x i j)) ∧ physicalCoefficientRows q d G ν ∧
              (∀ x ∈ ClosedBall, actualAffineScale (y n) (s n) x ∈ W ∧ (q x).PosDef ∧
                q x = gm n x ∧ ‖q x - 1‖ < ε) ∧
              (∀ x ∈ ClosedBall, ∀ j i l,
                nativeMetricDerivative q x j i l = nativeMetricDerivative (gm n) x j i l) ∧
              (∀ x ∈ ClosedBall, ∀ j i k, nativeChristoffel q x j i k = C n x j i k) ∧
              (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((q x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) ∧
              (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) ∧
              (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
                |fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis k)| ≤ η₁) ∧
              ∀ (γ : Γ) x, x ∈ ClosedBall →
                d (rot γ x) = d x ∧
                (q (rot γ x))⁻¹ = pullGram (rot γ) ((q x)⁻¹) ∧
                ∀ i j : Fin 4, G (rot γ x) i j = ∑ k : Fin 4, ∑ l : Fin 4,
                  rotationEntry (rot γ) i k * G x k l * rotationEntry (rot γ) j l

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open OriginalMovedRescalingHasItsActualSmoothMetric
  (the_same_actual_moved_rescaling_has_its_physical_smooth_metric_coefficients)
open OriginalRescalingSuppliesItsActualMetricChristoffelAndForcing
  (the_same_original_rescaling_supplies_its_metric_inverse_christoffel_and_forcing)
open private scale_christoffel_sum from
  KnotHolonomy.ProofExecution20261113.OriginalRescalingSuppliesItsActualMetricChristoffelAndForcing

theorem the_actual_affine_metric_rows_determine_the_same_christoffel :
    ExpectedActualAffineMetricRowsDetermineTheSameChristoffel := by
  intro g q x z s hMetric hDeriv j i k
  simpa only [nativeChristoffel, hMetric, hDeriv] using
    scale_christoffel_sum s (fun l => (g z)⁻¹ k l)
      (fun l => nativeMetricDerivative g z j i l)
      (fun l => nativeMetricDerivative g z i j l)
      (fun l => nativeMetricDerivative g z l j i)

theorem the_same_square_scaled_forcing_has_its_vanishing_threshold :
    ExpectedSameSquareScaledForcingHasItsVanishingThreshold := by
  intro K m s ζ M hs hBound ε hε
  have hLimit : Tendsto (fun n => s n ^ 2 * M) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using (hs.pow 2).mul_const M
  filter_upwards [(tendsto_order.mp hLimit).2 ε hε] with n hn c k
  exact (hBound n c k).mono fun _ hx => hx.trans hn.le

private theorem matrix_chart_is_c1 (U : Set E4) (g : MetricField)
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) : ContDiffOn ℝ 1 g U := by
  exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => (h i j).of_le (by simp)

private abbrev Forcing (m : ℕ) := ℕ → Fin m → Fin 6 → E4 → ℝ

private structure MeasuredRescaling (U : Set E4) (x₀ : E4) (g : MetricField)
    (y : ℕ → E4) (s : ℕ → ℝ) {m : ℕ} (ζ : Forcing m) (M : ℝ) where
  domain : Set E4
  metric : ℕ → MetricField
  christoffel : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  forcing : Forcing m
  openDomain : IsOpen domain
  center : x₀ ∈ domain
  subsetDomain : domain ⊆ U
  measuredMetric : ∀ n, Measurable (metric n)
  measuredInverse : ∀ n j i, Measurable fun x => (metric n x)⁻¹ j i
  measuredChristoffel : ∀ n j i k, Measurable fun x => christoffel n x j i k
  pointRead : ∀ n x, actualAffineScale (y n) (s n) x ∈ domain →
    metric n x = g (actualAffineScale (y n) (s n) x) ∧
    (∀ j i l, nativeMetricDerivative (metric n) x j i l =
      s n * nativeMetricDerivative g (actualAffineScale (y n) (s n) x) j i l) ∧
    (∀ j i k, christoffel n x j i k =
      s n * nativeChristoffel g (actualAffineScale (y n) (s n) x) j i k) ∧
    (∀ j i k, nativeChristoffel (metric n) x j i k = christoffel n x j i k) ∧
    ∀ c k, forcing n c k x = s n ^ 2 * ζ n c k (actualAffineScale (y n) (s n) x)
  compactRead : ∀ K : Set E4, IsCompact K →
    (∀ᶠ n in atTop, ∀ x ∈ K, actualAffineScale (y n) (s n) x ∈ domain) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ‖metric n x - 1‖ ≤ ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i,
      ‖(metric n x)⁻¹ j i - (1 : Matrix (Fin 4) (Fin 4) ℝ) j i‖ ≤ ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖christoffel n x j i k‖ ≤ ε) ∧
    (∀ n c k, MemLp (forcing n c k) ⊤ ((volume : Measure E4).restrict K)) ∧
    ∀ n c k, ∀ᵐ x ∂((volume : Measure E4).restrict K), ‖forcing n c k x‖ ≤ s n ^ 2 * M

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actual_b938_measured_rescaling
    (U : Set E4) (x₀ : E4) (g : MetricField)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) (hg₀ : g x₀ = 1)
    (y : ℕ → E4) (s : ℕ → ℝ)
    (hy : Tendsto y atTop (nhds x₀)) (hs : Tendsto s atTop (nhds 0)) (hs_pos : ∀ n, 0 < s n)
    {m : ℕ} (ζ : Forcing m) (M : ℝ) (hM : 0 ≤ M)
    (hAsm : ∀ n c k, AEStronglyMeasurable (ζ n c k) ((volume : Measure E4).restrict U))
    (hBound : ∀ n c k, ∀ᵐ x ∂((volume : Measure E4).restrict U), ‖ζ n c k x‖ ≤ M) :
    Nonempty (MeasuredRescaling U x₀ g y s ζ M) := by
  classical
  have hOriginal :=
    the_same_original_rescaling_supplies_its_metric_inverse_christoffel_and_forcing
      U x₀ g hU hx₀ (matrix_chart_is_c1 U g hg) hg₀
  refine Exists.elim hOriginal (fun W hDomain => ?_)
  have hW : IsOpen W := hDomain.1
  have hCenter : x₀ ∈ W := hDomain.2.1
  have hWU : W ⊆ U := hDomain.2.2.1
  have hSource := hDomain.2.2.2.2
  have hStage := hSource.2.2.2.2 y s hy hs hs_pos
  let Φ (n : ℕ) := actualAffineScale (y n) (s n)
  let gm (n : ℕ) (x : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
    if Φ n x ∈ W then g (Φ n x) else 1
  let C (n : ℕ) (x : E4) (j i k : Fin 4) : ℝ :=
    s n * (if Φ n x ∈ W then nativeChristoffel g (Φ n x) j i k else 0)
  let Z (n : ℕ) (c : Fin m) (k : Fin 6) (x : E4) : ℝ :=
    if Φ n x ∈ W then s n ^ 2 * ζ n c k (Φ n x) else 0
  have hLe : (volume : Measure E4).restrict W ≤ (volume : Measure E4).restrict U :=
    Measure.restrict_mono_set _ hWU
  have hAsmW (n : ℕ) (c : Fin m) (k : Fin 6) :
      AEStronglyMeasurable (ζ n c k) ((volume : Measure E4).restrict W) :=
    (hAsm n c k).mono_measure hLe
  have hBoundW (n : ℕ) (c : Fin m) (k : Fin 6) :
      ∀ᵐ x ∂((volume : Measure E4).restrict W), ‖ζ n c k x‖ ≤ M :=
    (hBound n c k).filter_mono (ae_mono hLe)
  refine ⟨{ domain := W, metric := gm, christoffel := C, forcing := Z, openDomain := hW,
            center := hCenter, subsetDomain := hWU, measuredMetric := hStage.1,
            measuredInverse := hStage.2.1, measuredChristoffel := hStage.2.2.1,
            pointRead := ?_, compactRead := ?_ }⟩
  · intro n x hx
    have h := hStage.2.2.2.1 n x hx
    refine ⟨h.1, h.2.1, ?_, h.2.2, ?_⟩
    · intro j i k
      change s n * (if Φ n x ∈ W then nativeChristoffel g (Φ n x) j i k else 0) = _
      rw [ite_eq_left hx]
    · intro c k
      change (if Φ n x ∈ W then s n ^ 2 * ζ n c k (Φ n x) else 0) = _
      rw [ite_eq_left hx]
  · intro K hK
    have h := hStage.2.2.2.2 K hK
    have hF := h.2.2.2.2 m ζ M hM hAsmW hBoundW
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hF.1, hF.2⟩

set_option maxHeartbeats 7000000 in
theorem the_same_actual_moving_rescaling_has_its_physical_metric_and_forcing :
    ExpectedActualMovingRescalingHasOnePhysicalMetricAndForcingStage.{u} := by
  intro Γ rot U x₀ g hU hx₀ hg hPos hg₀ hDeck y s hy hs hs_pos hFixed m ζ M hM hAsm hBound
  obtain ⟨measured⟩ :=
    actual_b938_measured_rescaling U x₀ g hU hx₀ hg hg₀ y s hy hs hs_pos ζ M hM hAsm hBound
  refine ⟨measured.domain, measured.metric, measured.christoffel, measured.forcing,
    measured.openDomain, measured.center, measured.subsetDomain, measured.measuredMetric,
    measured.measuredInverse, measured.measuredChristoffel, ?_, ?_, ?_⟩
  · intro n x hx
    have h := measured.pointRead n x hx
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · intro K hK
    have h := measured.compactRead K hK
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      the_same_square_scaled_forcing_has_its_vanishing_threshold
        K m s measured.forcing M hs h.2.2.2.2.2⟩
  · intro ε hε η₀ hη₀ η₁ hη₁
    have hMovedUnit : ∀ᶠ n in atTop, ∀ x ∈ ClosedBall, actualAffineScale (y n) (s n) x ∈ measured.domain :=
      (measured.compactRead ClosedBall (isCompact_closedBall (0 : E4) 1)).1
    have hSmoothStage := the_same_actual_moved_rescaling_has_its_physical_smooth_metric_coefficients
      Γ rot U x₀ g hU hx₀ hg hPos hg₀ hDeck y s hy hs hs_pos hFixed ε hε η₀ hη₀ η₁ hη₁
    filter_upwards [hMovedUnit, hSmoothStage] with n hIn hStage
    obtain ⟨q, G, d, ν, hSmooth, hPhys, hOrig, hScale, hNear, hInv, hG, hDG, hDeckRows⟩ := hStage
    have hQ (x : E4) (hx : x ∈ ClosedBall) : q x = measured.metric n x :=
      (hOrig x hx).2.2.trans (measured.pointRead n x (hIn x hx)).1.symm
    have hD (x : E4) (hx : x ∈ ClosedBall) (j i l : Fin 4) :
        nativeMetricDerivative q x j i l = nativeMetricDerivative (measured.metric n) x j i l := by
      have hq : nativeMetricDerivative q x j i l =
          s n * nativeMetricDerivative g (actualAffineScale (y n) (s n) x) j i l :=
        hScale x hx i l j
      exact hq.trans ((measured.pointRead n x (hIn x hx)).2.1 j i l).symm
    have hC (x : E4) (hx : x ∈ ClosedBall) (j i k : Fin 4) :
        nativeChristoffel q x j i k = measured.christoffel n x j i k := by
      calc
        _ = (1 : ℝ) * nativeChristoffel (measured.metric n) x j i k :=
          the_actual_affine_metric_rows_determine_the_same_christoffel
            (measured.metric n) q x x 1 (hQ x hx)
              (fun i j l => by simpa only [one_mul] using hD x hx j i l) j i k
        _ = _ := by rw [one_mul, (measured.pointRead n x (hIn x hx)).2.2.2.1 j i k]
    exact ⟨q, G, d, ν, hSmooth, hPhys,
      fun x hx => ⟨hIn x hx, (hOrig x hx).2.1, hQ x hx, hNear x hx⟩,
      hD, hC, hInv, hG, hDG, hDeckRows⟩

#print axioms the_actual_affine_metric_rows_determine_the_same_christoffel
#print axioms the_same_square_scaled_forcing_has_its_vanishing_threshold
#print axioms the_same_actual_moving_rescaling_has_its_physical_metric_and_forcing

end KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingCombinesItsActualMetricAndForcing
