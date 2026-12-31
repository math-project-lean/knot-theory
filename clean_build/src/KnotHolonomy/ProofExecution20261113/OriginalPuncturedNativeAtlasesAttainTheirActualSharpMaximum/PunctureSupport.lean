import KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget
import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasReturnsItsActualProtectedRescalePacket

noncomputable section
open Set Filter MeasureTheory
open scoped Classical _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType
open private bufferedWindow_compact exists_bufferedWindow_mass
  local_integrals_tendsto eventually_avoids_moving_holes from
  KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass
open private large_ball_captures_integrable_energy from
  KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget

/-- The only convergence needed at a known finite set of child centers is on
compact sets missing that set. No mass estimate near these points is imposed on the stages. -/
def OffFiniteNativeMassConvergence (S : Finset E4) (q : ℕ → E4 → ℝ)
    (f : E4 → ℝ) : Prop :=
  ∀ W : Set E4, IsCompact W → Disjoint W (S : Set E4) →
    Tendsto (fun n => ∫ x in W, q n x) atTop (𝓝 (∫ x in W, f x))

theorem original_buffer_omits_each_named_child (R δ : ℝ) (S P : Finset E4)
    (hδ : 0 < δ) :
    Disjoint (Metric.closedBall (0 : E4) R \ ⋃ p ∈ P ∪ S, Metric.ball p δ) (S : Set E4) := by
  refine Set.disjoint_left.2 ?_
  intro p hp hpS
  exact hp.2 (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2
    ⟨Finset.mem_union_right P hpS, Metric.mem_ball_self hδ⟩⟩)

/-- Exact epsilon window avoiding the true finite child set as well as every
point requested by the collision slot. The only discarded mass is that of the integrable limit. -/
theorem actual_compact_punctured_windows_keep_any_lower_limit
    (S P : Finset E4) (q : ℕ → E4 → ℝ) (f : E4 → ℝ) (lower : ℝ)
    (hf : Integrable f (volume : Measure E4))
    (hLower : lower < ∫ x, f x ∂(volume : Measure E4))
    (hLocal : OffFiniteNativeMassConvergence S q f) :
    ∃ R δ : ℝ, 1 < R ∧ 0 < δ ∧
      let W := Metric.closedBall (0 : E4) R \ ⋃ p ∈ P ∪ S, Metric.ball p δ
      IsCompact W ∧ MeasurableSet W ∧ Disjoint W (S : Set E4) ∧
      (lower < ∫ x in W, f x) ∧
      Tendsto (fun n => ∫ x in W, q n x) atTop (𝓝 (∫ x in W, f x)) := by
  obtain ⟨R, hR, hBall⟩ := large_ball_captures_integrable_energy hf hLower
  obtain ⟨δ, hδ, hMass⟩ := exists_bufferedWindow_mass R lower (P ∪ S) hf hBall
  have hCompact := bufferedWindow_compact R (P ∪ S) δ
  have hDisj := original_buffer_omits_each_named_child R δ S P hδ
  exact ⟨R, δ, hR, hδ, hCompact, hCompact.isClosed.measurableSet, hDisj,
    hMass, hLocal _ hCompact hDisj⟩

/-- Construct the unchanged original protected-read predicate. Its public
window only removes P, so the sharp verified subwindow removes P ∪ S and
nonnegativity transfers the prelimit lower bound back to the project window. -/
theorem actual_off_finite_native_reads_supply_the_original_protected_window
    (S : Finset E4) {U : Set E4} {raw e q : ℕ → E4 → ℝ} {fEnergy : E4 → ℝ}
    {sourceIndex : ℕ → ℕ} {ψ : ℕ → E4 → E4}
    (hf : Integrable fEnergy (volume : Measure E4))
    (hfNonneg : ∀ x, 0 ≤ fEnergy x)
    (hPositive : 0 < ∫ x, fEnergy x ∂(volume : Measure E4))
    (hq : ∀ n, Integrable (q n) (volume : Measure E4)) (hqNonneg : ∀ n x, 0 ≤ q n x)
    (he : ∀ n, Integrable (e n) (volume : Measure E4)) (heNonneg : ∀ n x, 0 ≤ e n x)
    (hImage : ∀ n (Q : Set E4), MeasurableSet Q →
      MeasurableSet (ψ n '' Q) ∧
      (∫ x in Q, q n x) = ∫ x in ψ n '' Q, e (sourceIndex n) x)
    (hLocal : OffFiniteNativeMassConvergence S q fEnergy)
    (hRaw : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      ψ n '' Metric.closedBall (0 : E4) R ⊆ U ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Metric.closedBall (0 : E4) R →
        (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw (sourceIndex n)) (ψ n '' Q) =
          (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e (sourceIndex n)) (ψ n '' Q) ∧
        (∫ x in ψ n '' Q, raw (sourceIndex n) x) = ∫ x in ψ n '' Q, e (sourceIndex n) x) :
    protectedObservedWindow U raw e q fEnergy sourceIndex ψ := by
  let lower := (∫ x, fEnergy x ∂(volume : Measure E4)) / 2
  have hLower : lower < ∫ x, fEnergy x ∂(volume : Measure E4) := half_lt_self hPositive
  obtain ⟨R, hR, hBall⟩ := large_ball_captures_integrable_energy hf hLower
  refine ⟨hq, hqNonneg, (fun n Q hQ => (hImage n Q hQ).2), R, hR, ?_⟩
  intro P
  obtain ⟨δ, hδ, hMass⟩ := exists_bufferedWindow_mass R lower (P ∪ S) hf hBall
  let W : Set E4 := Metric.closedBall (0 : E4) R \ ⋃ p ∈ P, Metric.ball p δ
  let Wgood : Set E4 := Metric.closedBall (0 : E4) R \ ⋃ p ∈ P ∪ S, Metric.ball p δ
  have hCW : IsCompact W := bufferedWindow_compact R P δ
  have hCG : IsCompact Wgood := bufferedWindow_compact R (P ∪ S) δ
  have hGW : Wgood ⊆ W := by
    intro x hx
    refine ⟨hx.1, fun h => hx.2 ?_⟩
    rcases Set.mem_iUnion.1 h with ⟨p, hp⟩
    rcases Set.mem_iUnion.1 hp with ⟨hpP, hxball⟩
    exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨Finset.mem_union_left S hpP, hxball⟩⟩
  have hMW : MeasurableSet W := hCW.isClosed.measurableSet
  have hFw : (∫ x in Wgood, fEnergy x) ≤ ∫ x in W, fEnergy x :=
    setIntegral_mono_set hf.integrableOn (Eventually.of_forall hfNonneg) (Eventually.of_forall fun _ hx => hGW hx)
  refine ⟨δ, hδ, hCW, hMW, hMass.trans_le hFw, (fun n => (hImage n W hMW).1), ?_⟩
  intro pseq hole hpseq hhole
  have hLimit := hLocal Wgood hCG (original_buffer_omits_each_named_child R δ S P hδ)
  have hHalf := (tendsto_order.1 hLimit).1 lower hMass
  have hRPos := zero_lt_one.trans hR
  have hSubset : W ⊆ Metric.closedBall (0 : E4) R := Set.sdiff_subset
  filter_upwards [eventually_avoids_moving_holes R P hδ pseq hole hpseq hhole,
    hHalf, hRaw R hRPos] with n hDisjoint hGood hOriginal
  have hStage : (∫ x in Wgood, q n x) ≤ ∫ x in W, q n x :=
    setIntegral_mono_set (hq n).integrableOn (Eventually.of_forall (hqNonneg n)) (Eventually.of_forall fun _ hx => hGW hx)
  have hWindow : lower ≤ ∫ x in W, q n x := hGood.le.trans hStage
  refine ⟨hDisjoint, hWindow, ?_, (Set.image_mono hSubset).trans hOriginal.1,
    (hOriginal.2 W hMW hSubset).1, (hOriginal.2 W hMW hSubset).2⟩
  calc
    ENNReal.ofReal lower ≤ ENNReal.ofReal (∫ x in W, q n x) :=
      ENNReal.ofReal_le_ofReal hWindow
    _ = ENNReal.ofReal (∫ x in ψ n '' W, e (sourceIndex n) x) :=
      congrArg ENNReal.ofReal (hImage n W hMW).2
    _ = _ := by
      rw [withDensity_apply _ (hImage n W hMW).1]
      exact ofReal_integral_eq_lintegral_ofReal (he (sourceIndex n)).integrableOn
        (Eventually.of_forall (heNonneg (sourceIndex n)))

theorem old_full_native_ball_rows_give_the_empty_puncture
    (q : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hq : ∀ n, Integrable (q n) (volume : Measure E4))
    (hf : Integrable f (volume : Measure E4))
    (hLocal : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - f x‖) atTop (𝓝 0)) :
    OffFiniteNativeMassConvergence ∅ q f := by
  intro W hW _
  obtain ⟨R, hR⟩ := hW.isBounded.subset_closedBall (0 : E4)
  let R' := max 1 R
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSubset : W ⊆ Metric.closedBall (0 : E4) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  exact local_integrals_tendsto hSubset hf hq (hLocal R' hR')

/-- The same compact read survives the actual orthogonal deck rechart with
each omitted child transported to its own image, not deleted from prelimit mass. -/
theorem off_finite_mass_reads_survive_the_actual_orthogonal_sheet
    (G : E4 ≃ₗᵢ[ℝ] E4) (S : Finset E4) (q r : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hLocal : OffFiniteNativeMassConvergence S q f)
    (hRead : ∀ R : ℝ, ∀ᶠ n in atTop,
      r n =ᵐ[(volume : Measure E4).restrict (Metric.closedBall 0 R)]
        (fun x => q n (G.symm x))) :
    OffFiniteNativeMassConvergence (S.image G) r (fun x => f (G.symm x)) := by
  intro W hW hBad
  let V : Set E4 := G.symm '' W
  have hV : IsCompact V := hW.image G.symm.continuous
  have hAway : Disjoint V (S : Set E4) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨x, hx, rfl⟩ hz
    apply Set.disjoint_left.1 hBad hx
    exact Finset.mem_image.2 ⟨G.symm x, hz, G.apply_symm_apply x⟩
  have href := hLocal V hV hAway
  have hMove := G.symm.measurePreserving.setIntegral_image_emb
    G.symm.toMeasurableEquiv.measurableEmbedding f W
  rw [show (∫ x in W, f (G.symm x)) = ∫ x in V, f x from hMove.symm]
  apply href.congr'
  obtain ⟨R, hR⟩ := hW.isBounded.subset_closedBall (0 : E4)
  filter_upwards [hRead R] with n hn
  calc
    (∫ x in V, q n x) = ∫ x in W, q n (G.symm x) :=
      G.symm.measurePreserving.setIntegral_image_emb
        G.symm.toMeasurableEquiv.measurableEmbedding (q n) W
    _ = ∫ x in W, r n x :=
      (integral_congr_ae (ae_mono (Measure.restrict_mono hR le_rfl) hn)).symm

/-- Round measure on the same selected sphere, without any all-ball
convergence requirement on the original sequence. -/
theorem the_same_punctured_profile_retains_its_actual_total_round_energy
    (energyUp : S4StereographicMetric.S4 → ℝ)
    (hUp : Integrable energyUp S4RoundVolume.roundVolume) (b : E4) (f : E4 → ℝ)
    (hPull : (fun x : E4 => energyUp (S4StereographicMetric.sphereMap false x) *
      S4StereographicMetric.conformalDensity x) =ᵐ[(volume : Measure E4)] (fun x => f (x-b))) :
    (∫ x, f x ∂(volume : Measure E4)) = ∫ p, energyUp p ∂S4RoundVolume.roundVolume := by
  calc
    (∫ x, f x ∂(volume : Measure E4)) = ∫ x, f (x-b) ∂(volume : Measure E4) := by
      symm
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure E4)) f (-b)
    _ = ∫ x, energyUp (S4StereographicMetric.sphereMap false x) *
        S4StereographicMetric.conformalDensity x ∂(volume : Measure E4) :=
      (integral_congr_ae hPull).symm
    _ = ∫ p, energyUp p ∂S4RoundVolume.roundVolume :=
      (OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_outward_round_density_transports_its_actual_integral_in_both_charts
        energyUp hUp false).2.symm

def ExpectedB2795Puncture0 : Prop :=
  ∀ (R δ : ℝ) (S P : Finset E4)
    (hδ : 0 < δ),
  Disjoint (Metric.closedBall (0 : E4) R \ ⋃ p ∈ P ∪ S, Metric.ball p δ) (S : Set E4)

def ExpectedB2795Puncture1 : Prop :=
  ∀ (S P : Finset E4) (q : ℕ → E4 → ℝ) (f : E4 → ℝ) (lower : ℝ)
    (hf : Integrable f (volume : Measure E4))
    (hLower : lower < ∫ x, f x ∂(volume : Measure E4))
    (hLocal : OffFiniteNativeMassConvergence S q f),
  ∃ R δ : ℝ, 1 < R ∧ 0 < δ ∧
      let W := Metric.closedBall (0 : E4) R \ ⋃ p ∈ P ∪ S, Metric.ball p δ
      IsCompact W ∧ MeasurableSet W ∧ Disjoint W (S : Set E4) ∧
      (lower < ∫ x in W, f x) ∧
      Tendsto (fun n => ∫ x in W, q n x) atTop (𝓝 (∫ x in W, f x))

def ExpectedB2795Puncture2 : Prop :=
  ∀ (S : Finset E4) {U : Set E4} {raw e q : ℕ → E4 → ℝ} {fEnergy : E4 → ℝ}
    {sourceIndex : ℕ → ℕ} {ψ : ℕ → E4 → E4}
    (hf : Integrable fEnergy (volume : Measure E4))
    (hfNonneg : ∀ x, 0 ≤ fEnergy x)
    (hPositive : 0 < ∫ x, fEnergy x ∂(volume : Measure E4))
    (hq : ∀ n, Integrable (q n) (volume : Measure E4)) (hqNonneg : ∀ n x, 0 ≤ q n x)
    (he : ∀ n, Integrable (e n) (volume : Measure E4)) (heNonneg : ∀ n x, 0 ≤ e n x)
    (hImage : ∀ n (Q : Set E4), MeasurableSet Q →
      MeasurableSet (ψ n '' Q) ∧
      (∫ x in Q, q n x) = ∫ x in ψ n '' Q, e (sourceIndex n) x)
    (hLocal : OffFiniteNativeMassConvergence S q fEnergy)
    (hRaw : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      ψ n '' Metric.closedBall (0 : E4) R ⊆ U ∧
      ∀ Q : Set E4, MeasurableSet Q → Q ⊆ Metric.closedBall (0 : E4) R →
        (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw (sourceIndex n)) (ψ n '' Q) =
          (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e (sourceIndex n)) (ψ n '' Q) ∧
        (∫ x in ψ n '' Q, raw (sourceIndex n) x) = ∫ x in ψ n '' Q, e (sourceIndex n) x),
  protectedObservedWindow U raw e q fEnergy sourceIndex ψ

def ExpectedB2795Puncture3 : Prop :=
  ∀ (q : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hq : ∀ n, Integrable (q n) (volume : Measure E4))
    (hf : Integrable f (volume : Measure E4))
    (hLocal : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - f x‖) atTop (𝓝 0)),
  OffFiniteNativeMassConvergence ∅ q f

def ExpectedB2795Puncture4 : Prop :=
  ∀ (G : E4 ≃ₗᵢ[ℝ] E4) (S : Finset E4) (q r : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hLocal : OffFiniteNativeMassConvergence S q f)
    (hRead : ∀ R : ℝ, ∀ᶠ n in atTop,
      r n =ᵐ[(volume : Measure E4).restrict (Metric.closedBall 0 R)]
        (fun x => q n (G.symm x))),
  OffFiniteNativeMassConvergence (S.image G) r (fun x => f (G.symm x))

def ExpectedB2795Puncture5 : Prop :=
  ∀ (energyUp : S4StereographicMetric.S4 → ℝ)
    (hUp : Integrable energyUp S4RoundVolume.roundVolume) (b : E4) (f : E4 → ℝ)
    (hPull : (fun x : E4 => energyUp (S4StereographicMetric.sphereMap false x) *
      S4StereographicMetric.conformalDensity x) =ᵐ[(volume : Measure E4)] (fun x => f (x-b))),
  (∫ x, f x ∂(volume : Measure E4)) = ∫ p, energyUp p ∂S4RoundVolume.roundVolume

/-- On each retained compact the same physical metric and all native L²
curvature rows are identified with the observed stage and the selected round read.
This is an input to the punctured family, not a conclusion extracted from weak measures. -/
def OriginalSurvivingCompactStrongRows (W : Set E4)
    (q : ℕ → E4 → ℝ) (f : E4 → ℝ) : Prop :=
  ∃ (F : ℕ → E4 → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (L : E4 → Fin 4 → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (H : ℕ → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.MetricField) (d : ℕ → E4 → ℝ),
    let μ : Measure E4 := volume.restrict W
    (∀ n, AEStronglyMeasurable (d n) μ) ∧
    (∀ n i j, AEStronglyMeasurable (fun x => H n x i j) μ) ∧
    (∀ n, ∀ᵐ x ∂μ, 0 ≤ d n x ∧ d n x ≤ 2 ∧ ∀ i j, |H n x i j| ≤ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ W,
      |d n x - 1| ≤ ε ∧ ∀ i j, |H n x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε) ∧
    (∀ n i j, MemLp (fun x => F n x i j) 2 μ) ∧
    (∀ i j, MemLp (fun x => L x i j) 2 μ) ∧
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 μ) atTop (𝓝 0)) ∧
    (∀ n, q n =ᵐ[μ] (fun x =>
      OriginalGoodBallStrongCurvatureKeepsItsActualEnergy.actualPhysicalCurvatureDensity (d n x) (H n x) (F n x))) ∧
    f =ᵐ[μ] (fun x => OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (L x))

theorem genuinely_identified_native_compact_curvature_supplies_the_punctured_mass_row
    (S : Finset E4) (q : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hRows : ∀ W : Set E4, IsCompact W → Disjoint W (S : Set E4) →
      OriginalSurvivingCompactStrongRows W q f) :
    OffFiniteNativeMassConvergence S q f := by
  intro W hW hDisj
  obtain ⟨F, L, H, d, hd, hH, hBound, hClose, hF, hL, hStrong, hq, hf⟩ := hRows W hW hDisj
  have h := (OriginalGoodBallStrongCurvatureKeepsItsActualEnergy.the_actual_native_l2_curvature_keeps_its_physical_energy_limit
    W hW F L H d hd hH hBound hClose hF hL hStrong).2.2
  rw [integral_congr_ae hf]
  exact h.congr' (Eventually.of_forall fun n => (integral_congr_ae (hq n)).symm)


def ExpectedB2795NativeCompactBridge : Prop :=
  ∀ (S :Finset E4) (q : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hRows : ∀ W : Set E4, IsCompact W → Disjoint W (S : Set E4) →
      OriginalSurvivingCompactStrongRows W q f),
    OffFiniteNativeMassConvergence S q f

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.BudgetSupport

universe u

open KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport (OffFiniteNativeMassConvergence
  original_buffer_omits_each_named_child
  actual_off_finite_native_reads_supply_the_original_protected_window)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (the_actual_native_curvature_cutoff_keeps_its_own_energy)
open OriginalPositivePlateauFitsTheActualInnerGoodBall (the_actual_affine_quartic_mass_uses_its_own_image)
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass


open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

set_option linter.unusedVariables false in
def ExpectedNativePuncturedSharpBudgetB2795 : Prop :=
  ∀ (J : Type u) [DecidableEq J] [Countable J]
    (ν : ℕ) (E : ℝ) (K₀ O U : Set E4) (θ : E4 → ℝ) (g₀ : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (weakJ : ℕ → Fin 4 → Fin 4 → E4 → V)
    (bad : J → Finset E4) (fEnergy : J → E4 → ℝ) (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ),
    let raw := fun n => nativeObservedEnergyDensity g₀ (A n) (weakJ n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g₀ (A n) (weakJ n)
    let rawOnK := fun n => K₀.indicator (raw n)
    let μ := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw n)
    let μK := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ rawOnK n)
    let μcut := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e n)
    let energy := fun i => ∫ x, fEnergy i x ∂(volume : Measure E4)
    let ψ := fun i n (x : E4) => center i n + radius i n • x
    let q := fun i n x => (radius i n)^4 * e (sourceIndex n) (ψ i n x)
    0 < ν → 0 ≤ E → IsCompact K₀ → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g₀ x i j) K₀) →
    (∀ x ∈ K₀, (g₀ x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (weakJ n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ n, (∫ x in K₀, raw n x ∂(volume : Measure E4)) ≤ E) →
    (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ energy i) →
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
    (∀ i, Integrable (fEnergy i) (volume : Measure E4)) →
    (∀ i x, 0 ≤ fEnergy i x) →
    (∀ i, OffFiniteNativeMassConvergence (bad i) (q i) (fEnergy i)) →
    (∀ i R, ∀ᶠ n in atTop, ψ i n '' Metric.closedBall (0 : E4) R ⊆ U) →

    let relativeCenter := fun i j n =>
      (radius i n + radius j n)⁻¹ • (center j n - center i n)
    let scalePart := fun i j n => radius j n / (radius i n + radius j n)
    let compactCenter := fun i j n =>
      (1 + ‖relativeCenter i j n‖)⁻¹ • relativeCenter i j n
    ∃ (subseq : ℕ → ℕ) (collision : J → J → Option E4)
      (scaleLimit : J → J → ℝ) (centerLimit : J → J → E4),
      let c := fun i n => center i (subseq n)
      let r := fun i n => radius i (subseq n)
      let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
      let ratio := fun i j n => r j n / r i n
      let sourceIndex' := sourceIndex ∘ subseq
      let q' := fun i n => q i (subseq n)
      let ψ' := fun i n => ψ i (subseq n)
      StrictMono subseq ∧
      (∀ i j,
        scaleLimit i j ∈ Icc 0 1 ∧ centerLimit i j ∈ Metric.closedBall (0 : E4) 1 ∧
        Tendsto (scalePart i j ∘ subseq) atTop (𝓝 (scaleLimit i j)) ∧
        Tendsto (compactCenter i j ∘ subseq) atTop (𝓝 (centerLimit i j))) ∧
      (∀ i j, i ≠ j →
        Tendsto (fun n => dist (c i n) (c j n) / (r i n + r j n)) atTop atTop ∨
        (∃ p, collision i j = some p ∧ Tendsto (normalizedCenter i j) atTop (𝓝 p) ∧
          Tendsto (ratio i j) atTop (𝓝 0)) ∨
        (∃ p, collision j i = some p ∧ Tendsto (normalizedCenter j i) atTop (𝓝 p) ∧
          Tendsto (ratio j i) atTop (𝓝 0))) ∧
      (∀ i, protectedObservedWindow U raw e (q' i) (fEnergy i) sourceIndex' (ψ' i)) ∧
      (∀ (I : Finset J) (ε : ℝ), 0 < ε →
        ∃ (R δ : J → ℝ),
          let P := fun i => I.image (fun j => (collision i j).getD 0) ∪ bad i
          let W := fun i => Metric.closedBall (0 : E4) (R i) \
            ⋃ p ∈ P i, Metric.ball p (δ i)
          (∀ i ∈ I, 1 < R i ∧ 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
            Disjoint (W i) (bad i : Set E4) ∧ energy i - ε < ∫ x in W i, fEnergy i x) ∧
          (∀ i ∈ I, Tendsto (fun n => ∫ x in W i, q' i n x)
            atTop (𝓝 (∫ x in W i, fEnergy i x))) ∧
          ∀ᶠ n in atTop,
            (∀ i ∈ I,
              let K := ψ' i n '' W i
              MeasurableSet K ∧ K ⊆ U ∧
              μK (sourceIndex' n) K = μ (sourceIndex' n) K ∧
              μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
              (∫ x in K, raw (sourceIndex' n) x) =
                ∫ x in K, e (sourceIndex' n) x ∧
              energy i - ε ≤ (∫ x in W i, q' i n x) ∧
              ENNReal.ofReal (energy i - ε) ≤ μ (sourceIndex' n) K) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j))) ∧
      (∀ I : Finset J, (∑ i ∈ I, energy i) ≤ E) ∧
      Finite J ∧ (Nat.card J : ℝ) ≤ E / (4 * Real.pi ^ 2 / (ν : ℝ))


open private bufferedWindow bufferedWindow_compact exists_bufferedWindow_mass
  local_integrals_tendsto eventually_avoids_moving_holes from
  KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass
open private far_affine_windows nested_affine_windows from
  KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction
open private energy_agrees_on_measurable_subset from
  KnotHolonomy.ProofExecution20261113.OriginalCompactRawEnergyBoundsItsActualSeparatedWindows

open private large_ball_captures_integrable_energy from
  KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsHaveTheirActualFullEnergyBudget

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Use the original compact raw budget with genuine compact reads off finite child sets.
The loss is absorbed in the limiting smooth profile, not assumed away at finite stages. -/
theorem the_same_native_punctured_windows_have_their_actual_sharp_budget :
    ExpectedNativePuncturedSharpBudgetB2795.{u} := by
  intro J _ _ ν E K₀ O U θ g₀ A weakJ bad fEnergy axis sourceIndex center radius
    raw e rawOnK μ μK μcut energy ψ q hν hE hK hUO hOK hθ hθRange hθOne hg hgPos
    hWeak hA hRawBudget hLower hRadius hSep hf hfn hLocal hEventuallyInside
    relativeCenter scalePart compactCenter
  have hNative n := the_actual_native_curvature_cutoff_keeps_its_own_energy
    K₀ U θ g₀ (A n) (weakJ n) hK (hUO.trans hOK) hθ hθRange hθOne hg hgPos (hA n) (hWeak n).2.1
  have he (n : ℕ) : Integrable (e n) (volume : Measure E4) := (hNative n).2.1
  have hNon (n : ℕ) (x : E4) : 0 ≤ e n x := (hNative n).2.2.1 x
  have hAffine (i : J) (n : ℕ) := the_actual_affine_quartic_mass_uses_its_own_image
    (e (sourceIndex n)) (center i n) (radius i n) (hRadius i n) (he _)
  have hAffineImage (i : J) (n : ℕ) (Q : Set E4) (hQ : MeasurableSet Q) :
      MeasurableSet (ψ i n '' Q) ∧
      (∫ x in Q, q i n x) = ∫ x in ψ i n '' Q, e (sourceIndex n) x := by
    have hEmb : MeasurableEmbedding (ψ i n) :=
      (affineHomeomorph (center i n) (radius i n) (hRadius i n).ne').measurableEmbedding
    exact ⟨hEmb.measurableSet_image.2 hQ, (hAffine i n).2 Q hQ⟩
  have hνpos₀ : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hFloorPos (i : J) : 0 < energy i := by
    have h := hLower i
    cases hAxis : axis i <;> simp only [hAxis, Bool.false_eq_true, ↓reduceIte] at h
    · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2) h
    · exact lt_of_lt_of_le (div_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2) hνpos₀) h
  have hWindow (i : J) :
      protectedObservedWindow U raw e (q i) (fEnergy i) sourceIndex (ψ i) := by
    apply actual_off_finite_native_reads_supply_the_original_protected_window (bad i)
      (hf i) (hfn i) (hFloorPos i) (fun n => (hAffine i n).1)
      (fun n x => mul_nonneg (pow_nonneg (hRadius i n).le _) (hNon _ _)) he hNon
      (hAffineImage i) (hLocal i)
    intro R _
    filter_upwards [hEventuallyInside i R] with n hn
    exact ⟨hn, fun Q hQ hs => energy_agrees_on_measurable_subset
      (fun _ hx => ((hNative (sourceIndex n)).2.2.2.2.1 hx).symm)
      (hAffineImage i n Q hQ).1 ((Set.image_mono hs).trans hn)⟩
  obtain ⟨hOnK, subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions,
    hProtected, _, _, hRescale, _, hFinite, _, _⟩ :=
    OriginalCompactRawEnergyBoundsItsActualSeparatedWindows.the_same_compact_raw_energy_bounds_its_actual_separated_windows.{u}
      J ν E K₀ O U θ g₀ A weakJ fEnergy axis sourceIndex center radius
      hν hE hK hUO hOK hθ hθRange hθOne hg hgPos hWeak hA hRawBudget hLower hRadius hSep hWindow
  let c := fun i n => center i (subseq n)
  let r := fun i n => radius i (subseq n)
  let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
  let ratio := fun i j n => r j n / r i n
  let sourceIndex' := sourceIndex ∘ subseq
  let q' := fun i n => q i (subseq n)
  let ψ' := fun i n => ψ i (subseq n)
  have hr (i : J) (n : ℕ) : 0 < r i n := hRadius i (subseq n)
  have hCutSame (n : ℕ) : EqOn (raw n) (e n) U := by
    intro x hx
    change raw n x = K₀.indicator (fun y => θ y * raw n y) x
    rw [indicator_of_mem (hOK (hUO hx)), hθOne x hx, one_mul]
  have hOnKNonneg (n : ℕ) (x : E4) : 0 ≤ rawOnK n x := by
    change 0 ≤ K₀.indicator (raw n) x
    by_cases hx : x ∈ K₀
    · rw [indicator_of_mem hx]
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · rw [indicator_of_notMem hx]
  have hWindows (I : Finset J) (ε : ℝ) (hε : 0 < ε) :
      ∃ (R δ : J → ℝ),
        let P := fun i => I.image (fun j => (collision i j).getD 0) ∪ bad i
        let W := fun i => Metric.closedBall (0 : E4) (R i) \
          ⋃ p ∈ P i, Metric.ball p (δ i)
        (∀ i ∈ I, 1 < R i ∧ 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
          Disjoint (W i) (bad i : Set E4) ∧ energy i - ε < ∫ x in W i, fEnergy i x) ∧
        (∀ i ∈ I, Tendsto (fun n => ∫ x in W i, q' i n x)
          atTop (𝓝 (∫ x in W i, fEnergy i x))) ∧
        ∀ᶠ n in atTop,
          (∀ i ∈ I,
            let K := ψ' i n '' W i
            MeasurableSet K ∧ K ⊆ U ∧
            μK (sourceIndex' n) K = μ (sourceIndex' n) K ∧
            μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
            (∫ x in K, raw (sourceIndex' n) x) =
              ∫ x in K, e (sourceIndex' n) x ∧
            energy i - ε ≤ (∫ x in W i, q' i n x) ∧
            ENNReal.ofReal (energy i - ε) ≤ μ (sourceIndex' n) K) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j)) := by
    choose R hR hBallMass using fun i =>
      large_ball_captures_integrable_energy (hf i) (sub_lt_self (energy i) hε)
    let P (i : J) : Finset E4 := I.image (fun j => (collision i j).getD 0) ∪ bad i
    choose δ hδ hFull using fun i =>
      exists_bufferedWindow_mass (R i) (energy i - ε) (P i) (hf i) (hBallMass i)
    let W (i : J) : Set E4 := bufferedWindow (R i) (P i) (δ i)
    have hWBall (i : J) : W i ⊆ Metric.closedBall 0 (R i) := sdiff_subset
    have hCompact (i : J) : IsCompact (W i) := bufferedWindow_compact (R i) (P i) (δ i)
    have hMeas (i : J) : MeasurableSet (W i) := (hCompact i).isClosed.measurableSet
    have hAway (i : J) : Disjoint (W i) (bad i : Set E4) :=
      original_buffer_omits_each_named_child (R i) (δ i) (bad i)
        (I.image (fun j => (collision i j).getD 0)) (hδ i)
    have hLimit (i : J) :
        Tendsto (fun n => ∫ x in W i, q' i n x) atTop (𝓝 (∫ x in W i, fEnergy i x)) :=
      (hLocal i (W i) (hCompact i) (hAway i)).comp hMono.tendsto_atTop
    have hOne (i : J) : ∀ᶠ n in atTop,
        let K := ψ' i n '' W i
        MeasurableSet K ∧ K ⊆ U ∧
        μK (sourceIndex' n) K = μ (sourceIndex' n) K ∧
        μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
        (∫ x in K, raw (sourceIndex' n) x) = ∫ x in K, e (sourceIndex' n) x ∧
        energy i - ε ≤ (∫ x in W i, q' i n x) ∧
        ENNReal.ofReal (energy i - ε) ≤ μ (sourceIndex' n) K := by
      have hInside := hMono.tendsto_atTop.eventually (hEventuallyInside i (R i))
      have hMass := (tendsto_order.1 (hLimit i)).1 _ (hFull i)
      filter_upwards [hInside, hMass] with n hn hMassN
      let K := ψ' i n '' W i
      let m := sourceIndex' n
      have hψ : Continuous (ψ' i n) := continuous_const.add (continuous_id.const_smul (r i n))
      have hKm : MeasurableSet K := ((hCompact i).image hψ).isClosed.measurableSet
      have hKU : K ⊆ U := (Set.image_mono (hWBall i)).trans hn
      obtain ⟨hμK, hRawOnK⟩ := (hOnK m).2.2 K hKm hKU
      obtain ⟨hμCut, hRawCut⟩ := energy_agrees_on_measurable_subset (hCutSame m) hKm hKU
      have hReadMass : μK m K = ENNReal.ofReal (∫ x in W i, q' i n x) := by
        rw [(hRescale i n).2.2 (W i) (hMeas i)]
        change μK m K = ENNReal.ofReal (∫ x in K, e m x)
        rw [← hRawCut, ← hRawOnK]
        change (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (rawOnK m x)) K = _
        rw [withDensity_apply _ hKm]
        exact (ofReal_integral_eq_lintegral_ofReal (hOnK m).1.integrableOn
          (Eventually.of_forall (hOnKNonneg m))).symm
      exact ⟨hKm, hKU, hμK, hμCut, hRawCut, hMassN.le,
        (ENNReal.ofReal_le_ofReal hMassN.le).trans (hReadMass.symm.trans hμK).le⟩
    have hNested (i j : J) (hj : j ∈ I) (p : E4) (hCollision : collision i j = some p)
        (hCenter : Tendsto (normalizedCenter i j) atTop (𝓝 p))
        (hRatio : Tendsto (ratio i j) atTop (𝓝 0)) :
        ∀ᶠ n in atTop, Disjoint (ψ' i n '' W i) (ψ' j n '' W j) := by
      have hp : p ∈ P i :=
        Finset.mem_union_left (bad i) (Finset.mem_image.mpr ⟨j, hj, by simp [hCollision]⟩)
      let pseq (v : E4) (n : ℕ) := if v = p then normalizedCenter i j n else v
      let hole (v : E4) (n : ℕ) := if v = p then ratio i j n * R j else 0
      have hpseq (v : E4) (_ : v ∈ P i) : Tendsto (pseq v) atTop (𝓝 v) := by
        by_cases hv : v = p
        · subst v
          simpa [pseq] using hCenter
        · simp [pseq, hv]
      have hhole (v : E4) (_ : v ∈ P i) : Tendsto (hole v) atTop (𝓝 0) := by
        by_cases hv : v = p
        · subst v
          have hProduct : Tendsto (fun n => ratio i j n * R j) atTop (𝓝 (0 * R j)) :=
            hRatio.mul tendsto_const_nhds
          simpa [hole] using hProduct
        · simp [hole, hv]
      have hMoving := eventually_avoids_moving_holes (R i) (P i) (hδ i) pseq hole hpseq hhole
      filter_upwards [hMoving] with n hn
      have hHole : Disjoint (W i)
          (Metric.closedBall (normalizedCenter i j n) (ratio i j n * R j)) := by
        simpa [pseq, hole] using hn p hp
      exact nested_affine_windows (hr i n) (hr j n) (hWBall j) hHole
    have hPairs : ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (ψ' i n '' W i) (ψ' j n '' W j) := by
      refine (eventually_all_finset I).2 (fun i hi =>
        (eventually_all_finset I).2 (fun j hj => ?_))
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ hne => (hne hij).elim
      · have hPair : ∀ᶠ n in atTop, Disjoint (ψ' i n '' W i) (ψ' j n '' W j) := by
          rcases hCollisions i j hij with hFar | ⟨p, hp, hc, hn⟩ | ⟨p, hp, hc, hn⟩
          · exact far_affine_windows (c i) (c j) (r i) (r j)
              (R i) (R j) (W i) (W j) (hr i) (hr j) (hWBall i) (hWBall j) hFar
          · exact hNested i j hj p hp hc hn
          · exact (hNested j i hi p hp hc hn).mono fun _ h => h.symm
        exact hPair.mono fun _ h _ => h
    exact ⟨R, δ, (fun i _ => ⟨hR i, hδ i, hCompact i, hMeas i, hAway i, hFull i⟩),
      (fun i _ => hLimit i), ((eventually_all_finset I).2 fun i _ => hOne i).and hPairs⟩
  let quantum := 4 * Real.pi ^ 2 / (ν : ℝ)
  have hνpos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hνone : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hQuantum : 0 < quantum := by
    dsimp only [quantum]
    positivity
  have hQuantumLe : quantum ≤ 4 * Real.pi ^ 2 := div_le_self (by positivity) hνone
  have hEnergyGe (i : J) : quantum ≤ energy i := by
    have h := hLower i
    cases hAxis : axis i <;> simp only [hAxis, Bool.false_eq_true, ↓reduceIte] at h
    · exact hQuantumLe.trans h
    · exact h
  have hApprox (I : Finset J) (ε : ℝ) (hε : 0 < ε) (hεq : ε ≤ quantum) :
      (∑ i ∈ I, (energy i - ε)) ≤ E := by
    obtain ⟨R, δ, _, _, hEventually⟩ := hWindows I ε hε
    obtain ⟨n, hImages, hDisjoint⟩ := hEventually.exists
    let W := fun i => bufferedWindow (R i) (I.image (fun j => (collision i j).getD 0) ∪ bad i) (δ i)
    let K := fun i => ψ' i n '' W i
    let m := sourceIndex' n
    have hPairwise : (↑I : Set J).PairwiseDisjoint K := by
      intro i hi j hj hij
      exact hDisjoint i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij
    have hLowerMass (i : J) (hi : i ∈ I) : ENNReal.ofReal (energy i - ε) ≤ μK m (K i) := by
      obtain ⟨_, _, hSame, _, _, _, hLow⟩ := hImages i hi
      exact hLow.trans_eq hSame.symm
    have hBound : ENNReal.ofReal (∑ i ∈ I, (energy i - ε)) ≤ ENNReal.ofReal E := by
      calc
        ENNReal.ofReal (∑ i ∈ I, (energy i - ε)) = ∑ i ∈ I, ENNReal.ofReal (energy i - ε) :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hεq.trans (hEnergyGe i)))
        _ ≤ ∑ i ∈ I, μK m (K i) := Finset.sum_le_sum hLowerMass
        _ = μK m (⋃ i ∈ I, K i) :=
          (measure_biUnion_finset hPairwise (fun i hi => (hImages i hi).1)).symm
        _ ≤ μK m Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ ENNReal.ofReal E := (hOnK m).2.1
    exact (ENNReal.ofReal_le_ofReal_iff hE).mp hBound
  have hBudget (I : Finset J) : (∑ i ∈ I, energy i) ≤ E := by
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let ε := min quantum (τ / ((I.card : ℝ) + 1))
    have hDenom : 0 < (I.card : ℝ) + 1 := by positivity
    have hε : 0 < ε := lt_min hQuantum (div_pos hτ hDenom)
    have hεq : ε ≤ quantum := min_le_left _ _
    have hLoss : (I.card : ℝ) * ε ≤ τ := by
      have hεUpper : ε ≤ τ / ((I.card : ℝ) + 1) := min_le_right _ _
      have hMul := (le_div_iff₀ hDenom).mp hεUpper
      nlinarith [hε.le]
    have h := hApprox I ε hε hεq
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
    linarith
  have hCard : (Nat.card J : ℝ) ≤ E / quantum := by
    let : Finite J := hFinite
    let : Fintype J := Fintype.ofFinite J
    apply (le_div_iff₀ hQuantum).mpr
    calc
      (Nat.card J : ℝ) * quantum = ∑ i ∈ (Finset.univ : Finset J), quantum := by
        rw [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ ∑ i ∈ (Finset.univ : Finset J), energy i :=
        Finset.sum_le_sum (fun i _ => hEnergyGe i)
      _ ≤ E := hBudget Finset.univ
  exact ⟨subseq, collision, scaleLimit, centerLimit, hMono, hLimits, hCollisions,
    hProtected, hWindows, hBudget, hFinite, hCard⟩


end KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.BudgetSupport
