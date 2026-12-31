import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph

noncomputable section

open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCutoffReadsItsActualPuncturedWindows

open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (coordinateTwoSquare)

set_option linter.unusedVariables false in
def ExpectedWholeB2631 : Prop :=
  ∀ (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (E₀ : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (J n)
    let rawObs := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw n)
    let cutObs := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e n)
    IsCompact K₀ → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g₀ x i j) K₀) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x ∂(volume : Measure E4)) ≤ E₀) →
    ∀ (x₀ : E4) (s₀ : ℕ → ℕ) (N : ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
      (g r₂ : ℕ → ℕ) (α : ℝ) (νAtlas : ℕ),
      let AtlasIndex := Option
        (ℕ × OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup νAtlas)
      ∀ (Fv : AtlasIndex → E4 → Fin 4 → Fin 4 → V) (indexAt : E4 → AtlasIndex),
      let stage := g ∘ r₂
      let baseIndex := fun n => s₀ (n + N)
      let ψ := fun n (x : E4) => y (stage n) + ρ (stage n) • x
      let q := fun n x => (ρ (stage n)) ^ 4 * e (baseIndex (stage n)) (ψ n x)
      let fEnergy := fun z => coordinateTwoSquare (Fv (indexAt z) z)
      x₀ ∈ U → IsOpen U → Tendsto y atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) →
      (∀ n, 0 < ρ n) → StrictMono s₀ → StrictMono g → StrictMono r₂ →
      (∀ C : Set E4, IsCompact C →
        Tendsto (fun n => ∫ x in C, ‖q n x - fEnergy x‖ ∂(volume : Measure E4)) atTop (𝓝 0)) →
      Integrable fEnergy (volume : Measure E4) →
      0 < α → α ≤ (∫ x, fEnergy x ∂(volume : Measure E4)) →
      (∀ n, IntegrableOn (raw n) K₀ (volume : Measure E4) ∧
        Integrable (e n) (volume : Measure E4) ∧
        (∀ x, 0 ≤ e n x) ∧ (∀ x ∉ K₀, e n x = 0) ∧ EqOn (e n) (raw n) U ∧
        (∫ x, e n x ∂(volume : Measure E4)) ≤
          (∫ x in K₀, raw n x ∂(volume : Measure E4)) ∧
        (∫ x, e n x ∂(volume : Measure E4)) ≤ E₀) ∧
      x₀ ∈ U ∧ IsOpen U ∧ Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < ρ n) ∧ StrictMono s₀ ∧ StrictMono g ∧ StrictMono r₂ ∧
      StrictMono stage ∧ StrictMono (baseIndex ∘ stage) ∧ (∀ n, 0 < ρ (stage n)) ∧
      (∀ n, Integrable (q n) (volume : Measure E4) ∧ (∀ x, 0 ≤ q n x) ∧
        (∫ x, q n x ∂(volume : Measure E4)) ≤ E₀) ∧
      (∀ n (Q : Set E4), MeasurableSet Q →
        MeasurableSet (ψ n '' Q) ∧
        (∫ x in Q, q n x ∂(volume : Measure E4)) =
          ∫ x in ψ n '' Q, e (baseIndex (stage n)) x ∂(volume : Measure E4)) ∧
      (∀ C : Set E4, IsCompact C →
        Tendsto (fun n => ∫ x in C, ‖q n x - fEnergy x‖ ∂(volume : Measure E4)) atTop (𝓝 0)) ∧
      (∀ R : ℝ, 0 < R → Tendsto
        (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖ ∂(volume : Measure E4))
        atTop (𝓝 0)) ∧
      Integrable fEnergy (volume : Measure E4) ∧
      0 < α ∧ α ≤ (∫ x, fEnergy x ∂(volume : Measure E4)) ∧
      ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
        ψ n '' Metric.closedBall (0 : E4) R ⊆ U ∧
        ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Metric.closedBall (0 : E4) R →
          rawObs (baseIndex (stage n)) (ψ n '' Q) = cutObs (baseIndex (stage n)) (ψ n '' Q) ∧
          (∫ x in ψ n '' Q, raw (baseIndex (stage n)) x ∂(volume : Measure E4)) =
            ∫ x in ψ n '' Q, e (baseIndex (stage n)) x ∂(volume : Measure E4)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

theorem the_same_observed_cutoff_reads_its_actual_punctured_windows :
    ExpectedWholeB2631 := by
  intro K₀ O U θ g₀ A J E₀ raw e rawObs cutObs hK₀ hUO hOK hθ hθRange hPlateau
    hgCont hgPos hWeak hA4 hE₀ hRawBound x₀ s₀ N y ρ g r₂ α νAtlas AtlasIndex Fv indexAt
    stage baseIndex ψ q fEnergy hx₀ hU hy hρLimit hρ hs₀ hg hr₂ hLocal hfEnergy hα hαMass
  have hCutoff (n : ℕ) :=
    OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
      K₀ U θ g₀ (A n) (J n) hK₀ (hUO.trans hOK) hθ hθRange hPlateau hgCont hgPos
      (hA4 n) (hWeak n).2.1
  have hDensity (n : ℕ) : Integrable (e n) (volume : Measure E4) := (hCutoff n).2.1
  have hNonneg (n : ℕ) (x : E4) : 0 ≤ e n x := (hCutoff n).2.2.1 x
  have hEqual (n : ℕ) : EqOn (e n) (raw n) U := (hCutoff n).2.2.2.2.1
  have hCutoffBudget (n : ℕ) : (∫ x, e n x ∂(volume : Measure E4)) ≤ E₀ :=
    (hCutoff n).2.2.2.2.2.trans (hRawBound n)
  have hStage : StrictMono stage := hg.comp hr₂
  have hBaseIndex : StrictMono baseIndex := fun _ _ h => hs₀ (Nat.add_lt_add_right h N)
  have hSelectedρ (n : ℕ) : 0 < ρ (stage n) := hρ (stage n)
  have hAffine (n : ℕ) :=
    OriginalPositivePlateauFitsTheActualInnerGoodBall.the_actual_affine_quartic_mass_uses_its_own_image
      (e (baseIndex (stage n))) (y (stage n)) (ρ (stage n)) (hSelectedρ n)
      (hDensity (baseIndex (stage n)))
  let windowMap (n : ℕ) : E4 ≃ₜ E4 :=
    (Homeomorph.smulOfNeZero (ρ (stage n)) (hSelectedρ n).ne').trans
      (Homeomorph.addLeft (y (stage n)))
  have hWindowMap (n : ℕ) : (windowMap n : E4 → E4) = ψ n := rfl
  have hMeasurableImage (n : ℕ) (Q : Set E4) (hQ : MeasurableSet Q) :
      MeasurableSet (ψ n '' Q) := by
    rw [← hWindowMap n]
    exact (windowMap n).toMeasurableEquiv.measurableSet_image.2 hQ
  have hFullImage (n : ℕ) : ψ n '' Set.univ = Set.univ := by
    rw [← hWindowMap n, Set.image_univ, (windowMap n).surjective.range_eq]
  have hQBudget (n : ℕ) : (∫ x, q n x ∂(volume : Measure E4)) ≤ E₀ := by
    have hRead : (∫ x in (Set.univ : Set E4), q n x ∂(volume : Measure E4)) =
        ∫ x in ψ n '' Set.univ, e (baseIndex (stage n)) x ∂(volume : Measure E4) :=
      (hAffine n).2 Set.univ MeasurableSet.univ
    rw [hFullImage n, Measure.restrict_univ] at hRead
    rw [hRead]
    exact hCutoffBudget (baseIndex (stage n))
  refine ⟨?_, hx₀, hU, hy, hρLimit, hρ, hs₀, hg, hr₂, hStage, hBaseIndex.comp hStage,
    hSelectedρ, ?_, ?_, hLocal, ?_, hfEnergy, hα, hαMass, ?_⟩
  · intro n
    obtain ⟨hRaw, hE, hPos, hSupport, hEq, hBound⟩ := hCutoff n
    exact ⟨hRaw, hE, hPos, hSupport, hEq, hBound, hCutoffBudget n⟩
  · intro n
    exact ⟨(hAffine n).1,
      (fun x => mul_nonneg (pow_nonneg (hSelectedρ n).le 4)
        (hNonneg (baseIndex (stage n)) (ψ n x))), hQBudget n⟩
  · intro n Q hQ
    exact ⟨hMeasurableImage n Q hQ, (hAffine n).2 Q hQ⟩
  · intro R _
    exact hLocal (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
  intro R hR
  obtain ⟨d, hd, hBall⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hCenters : ∀ᶠ n in atTop, dist (y (stage n)) x₀ < d / 2 :=
    (hy.comp hStage.tendsto_atTop).eventually (Metric.ball_mem_nhds x₀ (half_pos hd))
  have hScaleLimit : Tendsto (fun n => ρ (stage n) * R) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (hρLimit.comp hStage.tendsto_atTop).mul_const R
  have hScales : ∀ᶠ n in atTop, ρ (stage n) * R < d / 2 :=
    (tendsto_order.mp hScaleLimit).2 (d / 2) (half_pos hd)
  filter_upwards [hCenters, hScales] with n hnCenter hnScale
  have hInside : ψ n '' Metric.closedBall (0 : E4) R ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    apply hBall
    have hxNorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hSubtract : ψ n x - y (stage n) = ρ (stage n) • x := by
      change y (stage n) + ρ (stage n) • x - y (stage n) = ρ (stage n) • x
      abel
    have hDist : dist (ψ n x) (y (stage n)) = ρ (stage n) * ‖x‖ := by
      rw [dist_eq_norm, hSubtract, norm_smul, Real.norm_eq_abs, abs_of_pos (hSelectedρ n)]
    have hStep : dist (ψ n x) (y (stage n)) < d / 2 := by
      rw [hDist]
      exact (mul_le_mul_of_nonneg_left hxNorm (hSelectedρ n).le).trans_lt hnScale
    change dist (ψ n x) x₀ < d
    exact (dist_triangle _ (y (stage n)) _).trans_lt (by linarith)
  refine ⟨hInside, ?_⟩
  intro Q hQ hQR
  have hImage : MeasurableSet (ψ n '' Q) := hMeasurableImage n Q hQ
  have hAgreement : EqOn (raw (baseIndex (stage n))) (e (baseIndex (stage n))) (ψ n '' Q) :=
    fun x hx => (hEqual (baseIndex (stage n)) (hInside (Set.image_mono hQR hx))).symm
  refine ⟨?_, setIntegral_congr_fun hImage hAgreement⟩
  change (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw (baseIndex (stage n))) (ψ n '' Q) =
    (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e (baseIndex (stage n))) (ψ n '' Q)
  rw [MeasureTheory.withDensity_apply _ hImage, MeasureTheory.withDensity_apply _ hImage]
  exact setLIntegral_congr_fun hImage (fun x hx => congrArg ENNReal.ofReal (hAgreement hx))

end KnotHolonomy.ProofExecution20261113.OriginalObservedCutoffReadsItsActualPuncturedWindows
