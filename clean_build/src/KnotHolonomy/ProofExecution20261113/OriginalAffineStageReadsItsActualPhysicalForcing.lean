import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins
import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineStageReadsItsActualPhysicalForcing

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball MetricField)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)

def ExpectedActualAffineStageMapsItsSamePhysicalVolume : Prop :=
  ∀ (y : E4) (r : ℝ) (d₀ d : E4 → ℝ),
    let ψ := fun x : E4 => y + r • x
    0 < r → Measurable d₀ → Measurable d →
    (∀ x ∈ Ball, d x = d₀ (ψ x)) →
    Measure.map ψ (physicalVolume Ball d) =
      ENNReal.ofReal ((r ^ 4)⁻¹) • physicalVolume (ψ '' Ball) d₀

def ExpectedActualAffinePhysicalForcingKeepsItsExactSquareBound : Prop :=
  ∀ (y : E4) (r M : ℝ) (d₀ d : E4 → ℝ) (ξ : E4 → PairValues),
    let ψ := fun x : E4 => y + r • x
    let Z := fun (x : E4) (p : Fin 6) => r ^ 2 • ξ (ψ x) p
    0 < r → 0 ≤ M → Measurable d₀ → Measurable d →
    (∀ x ∈ Ball, d x = d₀ (ψ x)) →
    (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume (ψ '' Ball) d₀) ∧
      eLpNorm (fun x => ξ x p) ⊤ (physicalVolume (ψ '' Ball) d₀) ≤ ENNReal.ofReal M) →
    (∀ p, MemLp (fun x => Z x p) ⊤ (physicalVolume Ball d) ∧
      eLpNorm (fun x => Z x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (r ^ 2 * M)) ∧
    ∀ᵐ x ∂physicalVolume Ball d, ∀ p, ‖Z x p‖ ≤ r ^ 2 * M

def ExpectedActualAffineStageReadsTheSamePositiveProjectedForcing : Prop :=
  ∀ (y : E4) (r M : ℝ) (g₀ g : MetricField) (d₀ d : E4 → ℝ)
    (F₀ F : E4 → Fin 4 → Fin 4 → V) (ξ : E4 → PairValues),
    let ψ := fun x : E4 => y + r • x
    let Z := fun (x : E4) (p : Fin 6) => r ^ 2 • ξ (ψ x) p
    0 < r → 0 ≤ M → Measurable d₀ → Measurable d →
    (∀ x ∈ Ball, g x = g₀ (ψ x) ∧ d x = d₀ (ψ x)) →
    (∀ᵐ x ∂(volume : Measure E4).restrict Ball, ∀ i j, F x i j = r ^ 2 • F₀ (ψ x) i j) →
    (∀ᵐ x ∂physicalVolume (ψ '' Ball) d₀, ∀ p,
      positiveProjectedPair (g₀ x) (nativePairRead (F₀ x)) p = ξ x p) →
    (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume (ψ '' Ball) d₀) ∧
      eLpNorm (fun x => ξ x p) ⊤ (physicalVolume (ψ '' Ball) d₀) ≤ ENNReal.ofReal M) →
    (∀ p, MemLp (fun x => Z x p) ⊤ (physicalVolume Ball d) ∧
      eLpNorm (fun x => Z x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (r ^ 2 * M)) ∧
    (∀ᵐ x ∂physicalVolume Ball d, ∀ p, ‖Z x p‖ ≤ r ^ 2 * M) ∧
    ∀ᵐ x ∂physicalVolume Ball d, ∀ p,
      positiveProjectedPair (g x) (nativePairRead (F x)) p = Z x p


open private affineHomeomorph map_affine_volume from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private theorem map_restricted_affine_volume (y : E4) (r : ℝ) (hr : 0 < r) (Q : Set E4) :
    let ψ := fun x : E4 => y + r • x
    Measure.map ψ ((volume : Measure E4).restrict Q) =
      ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E4).restrict (ψ '' Q) := by
  intro ψ
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  calc
    _ = (Measure.map ψ (volume : Measure E4)).restrict (ψ '' Q) := by
      rw [hEmb.restrict_map, Set.preimage_image_eq Q hEmb.injective]
    _ = _ := by
      rw [show Measure.map ψ (volume : Measure E4) =
        ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E4) from map_affine_volume y r hr,
        Measure.restrict_smul]

theorem the_actual_affine_stage_maps_its_same_physical_volume :
    ExpectedActualAffineStageMapsItsSamePhysicalVolume := by
  intro y r d₀ d ψ hr hMeas₀ hMeas hd
  let μ : Measure E4 := volume.restrict Ball
  let c := ENNReal.ofReal ((r ^ 4)⁻¹)
  let w₀ := fun x => ENNReal.ofReal (d₀ x)
  let w := fun x => ENNReal.ofReal (d x)
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  have hW₀ : Measurable w₀ := hMeas₀.ennreal_ofReal
  have hW : w =ᵐ[μ] (w₀ ∘ ψ) :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
      congrArg ENNReal.ofReal (hd x hx)
  have hMap : Measure.map ψ μ = c • (volume : Measure E4).restrict (ψ '' Ball) :=
    map_restricted_affine_volume y r hr Ball
  change Measure.map ψ (μ.withDensity w) =
    c • ((volume : Measure E4).restrict (ψ '' Ball)).withDensity w₀
  rw [withDensity_congr_ae hW, ← withDensity_smul_measure, ← hMap]
  apply Measure.ext
  intro s hs
  rw [hEmb.map_apply _ s, withDensity_apply _ (hEmb.measurable hs), withDensity_apply _ hs,
    hEmb.restrict_map, lintegral_map hW₀ hEmb.measurable]
  rfl

private theorem pull_actual_ae_of_scaled_map {ψ : E4 → E4} {μ ν : Measure E4} {c : ℝ≥0∞}
    (hEmb : MeasurableEmbedding ψ) (hMap : Measure.map ψ μ = c • ν)
    {p : E4 → Prop} (h : ∀ᵐ z ∂ν, p z) : ∀ᵐ x ∂μ, p (ψ x) := by
  apply hEmb.ae_map_iff.mp
  rw [hMap]
  exact Measure.ae_smul_measure h c

private theorem actual_ae_bound_of_top_norm {ν : Measure E4} {u : E4 → V} {M : ℝ}
    (hM : 0 ≤ M) (hMem : MemLp u ⊤ ν) (hBound : eLpNorm u ⊤ ν ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂ν, ‖u x‖ ≤ M := by
  rw [eLpNorm_exponent_top hMem.aestronglyMeasurable] at hBound
  filter_upwards [ae_le_eLpNormEssSup (μ := ν) (f := u)] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp
    (by simpa only [ofReal_norm] using hx.trans hBound)

theorem the_actual_affine_physical_forcing_keeps_its_exact_square_bound :
    ExpectedActualAffinePhysicalForcingKeepsItsExactSquareBound := by
  intro y r M d₀ d ξ ψ Z hr hM hMeas₀ hMeas hd hSource
  let ν := physicalVolume (ψ '' Ball) d₀
  let μ := physicalVolume Ball d
  let c := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  have hMap : Measure.map ψ μ = c • ν :=
    the_actual_affine_stage_maps_its_same_physical_volume y r d₀ d hr hMeas₀ hMeas hd
  have hZBound (p : Fin 6) : ∀ᵐ x ∂μ, ‖Z x p‖ ≤ r ^ 2 * M := by
    have hPull : ∀ᵐ x ∂μ, ‖ξ (ψ x) p‖ ≤ M :=
      pull_actual_ae_of_scaled_map hEmb hMap
        (actual_ae_bound_of_top_norm hM (hSource p).1 (hSource p).2)
    filter_upwards [hPull] with x hx
    change ‖r ^ 2 • ξ (ψ x) p‖ ≤ r ^ 2 * M
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg r)
  refine ⟨?_, eventually_all.mpr hZBound⟩
  intro p
  have hAEMeas : AEStronglyMeasurable (fun z => ξ z p) (Measure.map ψ μ) := by
    rw [hMap]
    exact (hSource p).1.aestronglyMeasurable.smul_measure c
  have hZMeas : AEStronglyMeasurable (fun x => Z x p) μ :=
    (hAEMeas.comp_aemeasurable hEmb.measurable.aemeasurable).const_smul (r ^ 2)
  refine ⟨memLp_top_of_bound hZMeas _ (hZBound p), ?_⟩
  rw [eLpNorm_exponent_top hZMeas]
  exact eLpNormEssSup_le_of_ae_bound (hZBound p)

private theorem projection_of_scaled_original_pair (g : Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℝ) (F : Fin 4 → Fin 4 → V) (p : Fin 6) :
    positiveProjectedPair g (nativePairRead (fun i j => c • F i j)) p =
      c • positiveProjectedPair g (nativePairRead F) p := by
  let b := nativePairRead F
  let h := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g p
  change (1 / 2 : ℝ) • (c • b p + ∑ q : Fin 6, h q • (c • b q)) =
    c • ((1 / 2 : ℝ) • (b p + ∑ q : Fin 6, h q • b q))
  have hSum : (∑ q : Fin 6, h q • (c • b q)) = c • (∑ q : Fin 6, h q • b q) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact smul_comm _ _ _
  rw [hSum, ← smul_add, smul_comm (1 / 2 : ℝ) c]

theorem the_same_actual_affine_stage_reads_its_positive_projected_forcing :
    ExpectedActualAffineStageReadsTheSamePositiveProjectedForcing := by
  intro y r M g₀ g d₀ d F₀ F ξ ψ Z hr hM hMeas₀ hMeas hStage hScale hProjection hSource
  let μ := physicalVolume Ball d
  let ν := physicalVolume (ψ '' Ball) d₀
  let c := ENNReal.ofReal ((r ^ 4)⁻¹)
  have hd (x : E4) (hx : x ∈ Ball) : d x = d₀ (ψ x) := (hStage x hx).2
  obtain ⟨hTop, hBound⟩ :=
    the_actual_affine_physical_forcing_keeps_its_exact_square_bound
      y r M d₀ d ξ hr hM hMeas₀ hMeas hd hSource
  refine ⟨hTop, hBound, ?_⟩
  have hEmb : MeasurableEmbedding ψ := (affineHomeomorph y r hr.ne').measurableEmbedding
  have hMap : Measure.map ψ μ = c • ν :=
    the_actual_affine_stage_maps_its_same_physical_volume y r d₀ d hr hMeas₀ hMeas hd
  have hPull : ∀ᵐ x ∂μ, ∀ p,
      positiveProjectedPair (g₀ (ψ x)) (nativePairRead (F₀ (ψ x))) p = ξ (ψ x) p :=
    pull_actual_ae_of_scaled_map hEmb hMap hProjection
  have hAC : μ ≪ (volume : Measure E4).restrict Ball := withDensity_absolutelyContinuous _ _
  have hOnBall : ∀ᵐ x ∂μ, x ∈ Ball := hAC.ae_le (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [hOnBall, hAC.ae_le hScale, hPull] with x hx hxF hxProjection
  intro p
  have hF : F x = fun i j => r ^ 2 • F₀ (ψ x) i j := funext fun i => funext (hxF i)
  rw [(hStage x hx).1, hF, projection_of_scaled_original_pair, hxProjection p]

end KnotHolonomy.ProofExecution20261113.OriginalAffineStageReadsItsActualPhysicalForcing
