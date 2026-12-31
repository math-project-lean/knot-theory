import KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound
import KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

noncomputable section
open Set Filter MeasureTheory Function
open scoped BigOperators ENNReal NNReal Topology
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)

local notation "nativeObservedEnergyDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeObservedEnergyDensity
local notation "nativeCutoffEnergyDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.nativeCutoffEnergyDensity
local notation "physicalMetricPlusDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.physicalMetricPlusDensity
local notation "orderedNativeLogWedgeDensity" => _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.orderedNativeLogWedgeDensity
local notation "the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split" => _root_.KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit.the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split
local notation "curvatureRow" => _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow
local notation "actualClippedUnitLogShell" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport.actualClippedUnitLogShell
local notation "OriginalNativeAffineWeakRows" => _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph.OriginalNativeAffineWeakRows
local notation "the_actual_native_curvature_cutoff_keeps_its_own_energy" => _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_curvature_cutoff_keeps_its_own_energy
local notation "ActualRawPhysicalLogShellDecision" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualRawPhysicalLogShellDecision
local notation "ActualUniformSmallFixedWidthLogShellBranch" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualUniformSmallFixedWidthLogShellBranch
local notation "ActualRawLargeUnitLogShellBranch" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport.ActualRawLargeUnitLogShellBranch
local notation "ActualB2150NativeProjectedEnvelope" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound.ActualB2150NativeProjectedEnvelope
local notation "the_same_b2150_rows_bound_their_actual_small_physical_plus_mass" => _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound.the_same_b2150_rows_bound_their_actual_small_physical_plus_mass

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private volume_ball_scale from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl

/-- The actual open physical cut, with its true inner closed ball removed. -/
def originalLogDefectRing (c : E4) (r R : ℝ) : Set E4 :=
  Metric.ball c R \ Metric.closedBall c r

/-- Coordinate volume restricted to the exact upper lift of the physical annulus. -/
def originalLogDefectVolume (c : E4) (r R : ℝ) : Measure E4 :=
  (volume : Measure E4).restrict (originalLogDefectRing c r R)

/-- The signed measure is the original native ordered κ coefficient with its
    original 4π² multiplier, not the unsigned positive Hodge measure. -/
def originalNormalizedLogSignedBulk (ν : Measure E4) (κ : E4 → ℝ) :
    VectorMeasure E4 ℝ :=
  ν.withDensityᵥ (fun x => (4 * Real.pi ^ 2) * κ x)

/-- Real YM measure minus the genuine signed curvature measure on the same ring. -/
def originalWeakLogSignedMassDefect (ν : Measure E4) (raw κ : E4 → ℝ) :
    VectorMeasure E4 ℝ :=
  ν.withDensityᵥ raw - originalNormalizedLogSignedBulk ν κ

/-- Auxiliary scalar reduction; the actual weak input will supply hsplit and hpos
    pointwise from its B2848 matrix frame, not assume them in the final theorem. -/
private theorem actual_ordered_split_gives_true_signed_defect
    (ν : Measure E4) (raw κ plus : E4 → ℝ)
    (hraw : Integrable raw ν) (hplus : Integrable plus ν)
    (hsplit : raw =ᵐ[ν] fun x => (4 * Real.pi ^ 2) * κ x + 2 * plus x)
    (hpos : ∀ᵐ x ∂ν, 0 ≤ plus x) :
    Integrable κ ν ∧
    Integrable (fun x => (4 * Real.pi ^ 2) * κ x) ν ∧
    originalWeakLogSignedMassDefect ν raw κ = ν.withDensityᵥ (fun x => 2 * plus x) ∧
    (originalWeakLogSignedMassDefect ν raw κ).variation =
      ν.withDensity (fun x => ENNReal.ofReal (2 * plus x)) ∧
    ∀ B : Set E4, MeasurableSet B →
      originalWeakLogSignedMassDefect ν raw κ B =
        ((ν.withDensity (fun x => ENNReal.ofReal (2 * plus x))) B).toReal ∧
      0 ≤ originalWeakLogSignedMassDefect ν raw κ B := by
  let a : ℝ := 4 * Real.pi ^ 2
  have ha : a ≠ 0 := by
    dsimp [a]
    positivity
  have hp2 : Integrable (fun x => 2 * plus x) ν := hplus.const_mul 2
  have he : (fun x => raw x - 2 * plus x) =ᵐ[ν] fun x => a * κ x := by
    filter_upwards [hsplit] with x hx
    change raw x = a * κ x + 2 * plus x at hx
    rw [hx, add_sub_cancel_right]
  have hκa : Integrable (fun x => a * κ x) ν := (hraw.sub hp2).congr he
  have hκ : Integrable κ ν := by
    apply (hκa.const_mul a⁻¹).congr
    exact ae_of_all _ (fun x => by
      change a⁻¹ * (a * κ x) = κ x
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul])
  have hDiff : (fun x => raw x - a * κ x) =ᵐ[ν] fun x => 2 * plus x := by
    filter_upwards [hsplit] with x hx
    change raw x = a * κ x + 2 * plus x at hx
    rw [hx, add_sub_cancel_left]
  have hVector : originalWeakLogSignedMassDefect ν raw κ = ν.withDensityᵥ (fun x => 2 * plus x) := by
    change ν.withDensityᵥ raw - ν.withDensityᵥ (fun x => a * κ x) =
      ν.withDensityᵥ (fun x => 2 * plus x)
    rw [← withDensityᵥ_sub' hraw hκa]
    exact ((hraw.sub hκa).withDensityᵥ_eq_iff hp2).2 hDiff
  have hVariation : (originalWeakLogSignedMassDefect ν raw κ).variation =
      ν.withDensity (fun x => ENNReal.ofReal (2 * plus x)) := by
    rw [hVector, Measure.variation_withDensityᵥ hp2]
    apply withDensity_congr_ae
    filter_upwards [hpos] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * plus x)]
  refine ⟨hκ, hκa, hVector, hVariation, ?_⟩
  intro B hB
  have hPosB : ∀ᵐ x ∂ν.restrict B, 0 ≤ plus x :=
    ae_mono Measure.restrict_le_self hpos
  have hTwoNonnegative : 0 ≤ᵐ[ν.restrict B] (fun x => 2 * plus x) := by
    filter_upwards [hPosB] with x hx
    exact mul_nonneg (by norm_num) hx
  have hIfB : IntegrableOn (fun x => 2 * plus x) B ν := hp2.integrableOn
  have hvalue : originalWeakLogSignedMassDefect ν raw κ B =
      ((ν.withDensity (fun x => ENNReal.ofReal (2 * plus x))) B).toReal := by
    rw [hVector, withDensityᵥ_apply hp2 hB, withDensity_apply _ hB]
    exact integral_eq_lintegral_of_nonneg_ae hTwoNonnegative hIfB.aestronglyMeasurable
  exact ⟨hvalue, by rw [hvalue]; exact ENNReal.toReal_nonneg⟩

private theorem actual_open_ring_has_sharp_upper_volume
    (c : E4) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    (volume : Measure E4) (originalLogDefectRing c r R) ≠ ⊤ ∧
    ((volume : Measure E4) (originalLogDefectRing c r R)).toReal ≤
      ((volume : Measure E4) (Metric.ball (0 : E4) 1)).toReal * (R ^ 4 - r ^ 4) := by
  have hB : Metric.ball c r ⊆ Metric.ball c R :=
    Metric.ball_subset_ball hrR.le
  have hS : originalLogDefectRing c r R ⊆ Metric.ball c R \ Metric.ball c r :=
    fun _ hx => ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_closedBall hb)⟩
  have hIsFinR : (volume : Measure E4) (Metric.ball c R) ≠ ⊤ :=
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne
  have hIsFinr : (volume : Measure E4) (Metric.ball c r) ≠ ⊤ :=
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne
  have hM : (volume : Measure E4) (originalLogDefectRing c r R) ≠ ⊤ :=
    ne_top_of_le_ne_top hIsFinR (measure_mono Set.sdiff_subset)
  have hD : (volume : Measure E4) (Metric.ball c R \ Metric.ball c r) ≠ ⊤ :=
    ne_top_of_le_ne_top hIsFinR (measure_mono Set.sdiff_subset)
  refine ⟨hM, (ENNReal.toReal_mono hD (measure_mono hS)).trans_eq ?_⟩
  rw [measure_sdiff hB measurableSet_ball.nullMeasurableSet hIsFinr,
    ENNReal.toReal_sub_of_le (measure_mono hB) hIsFinR]
  have hR0 : 0 < R := hr.trans hrR
  have hvR := volume_ball_scale c hR0
  have hvr := volume_ball_scale c hr
  change ((volume : Measure E4) (Metric.ball c R)).toReal =
    R ^ 4 * ((volume : Measure E4) (Metric.ball (0 : E4) 1)).toReal at hvR
  change ((volume : Measure E4) (Metric.ball c r)).toReal =
    r ^ 4 * ((volume : Measure E4) (Metric.ball (0 : E4) 1)).toReal at hvr
  rw [hvR,hvr]
  ring

private theorem actual_disjoint_portions_add_as_real_defect
    {ι : Type*} [Fintype ι] (m : Measure E4) [IsFiniteMeasure m]
    (δ : VectorMeasure E4 ℝ) (Y : ι → Set E4)
    (hY : ∀ i, MeasurableSet (Y i)) (hDis : Pairwise (Disjoint on Y))
    (hδ : ∀ s : Set E4, MeasurableSet s → δ s = (m s).toReal) :
    (∑ i, |δ (Y i)|) = (m (⋃ i, Y i)).toReal := by
  classical
  have hh (i : ι) : |δ (Y i)| = (m (Y i)).toReal := by
    rw [hδ _ (hY i), abs_of_nonneg ENNReal.toReal_nonneg]
  simp only [hh]
  rw [measure_iUnion hDis hY, tsum_fintype, ENNReal.toReal_sum]
  exact fun i _ => (measure_lt_top m (Y i)).ne



/-- The exact original ordered local signed curvature density, evaluated on the
    same affine weak curvature as raw YM and the metric-frame plus component. -/
def originalWeakLogSignedCoordinateDensity (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (x : E4) : ℝ :=
  orderedNativeLogWedgeDensity (curvatureRow (fun i => A i x) (fun i j => J i j x))

def ExpectedOriginalWeakLogSignedMeasureCore : Prop :=
  ∀ (g : MetricField) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (c : E4) (r R : ℝ),
    let N := originalLogDefectRing c r R
    let ν := originalLogDefectVolume c r R
    let raw := nativeObservedEnergyDensity g A J
    let plus := physicalMetricPlusDensity g A J
    let κ := originalWeakLogSignedCoordinateDensity A J
    let δ := originalWeakLogSignedMassDefect ν raw κ
    (∀ x ∈ N, (g x).PosDef) →
    Integrable raw ν → Integrable plus ν →
    Integrable κ ν ∧ Integrable (fun x => (4 * Real.pi ^ 2) * κ x) ν ∧
    δ = ν.withDensityᵥ (fun x => 2 * plus x) ∧
    δ.variation = ν.withDensity (fun x => ENNReal.ofReal (2 * plus x)) ∧
    (∀ B : Set E4, MeasurableSet B →
      δ B = ((ν.withDensity (fun x => ENNReal.ofReal (2 * plus x))) B).toReal ∧ 0 ≤ δ B)

theorem the_original_weak_log_rows_have_their_actual_signed_measure_core :
    ExpectedOriginalWeakLogSignedMeasureCore := by
  intro g A J c r R N ν raw plus κ δ hPos hRaw hPlus
  have hN : MeasurableSet N := measurableSet_ball.diff measurableSet_closedBall
  have hSplit : ∀ᵐ x ∂ν, raw x = (4 * Real.pi ^ 2) * κ x + 2 * plus x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hN] with x hx
    have h := the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split
      g A J x (hPos x hx)
    exact h.2.2.1
  have hP : ∀ᵐ x ∂ν, 0 ≤ plus x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hN] with x hx
    have h := the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split
      g A J x (hPos x hx)
    exact h.2.1
  exact actual_ordered_split_gives_true_signed_defect ν raw κ plus hRaw hPlus hSplit hP



/-- Exact B2826 finite cell-cover rows hand off the individual original
    finite measure, and B1942 supplies the genuine weak raw integrability
    and the true plateau equality, not a postulated equality of integrals. -/
def ExpectedOriginalB2862FixedSelectedNativeCutoffBridge : Prop :=
  ∀ (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ)
    (K : ℕ → ℕ) (ρ : ℕ → E4 → ℝ≥0∞),
    let N := fun j => originalLogDefectRing (c j) (r j) (R j)
    let v := fun j => originalLogDefectVolume (c j) (r j) (R j)
    let raw := fun j => nativeObservedEnergyDensity g (A (source j)) (J (source j))
    let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A (source j)) (J (source j))
    let cell := fun j (i : Fin (K j)) =>
      actualClippedUnitLogShell (c j) (Real.log (r j)) (R j) i.val
    IsCompact K₀ → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i k : Fin 4, ContinuousOn (fun x => g x i k) K₀) → (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ j, ρ j =ᵐ[(volume : Measure E4)] (fun x => ENNReal.ofReal (cutoff j x)) ∧
      (m j : Measure E4) = (volume : Measure E4).withDensity (ρ j)) →
    (∀ j, N j = ⋃ i, cell j i) →
    (∀ j i, cell j i ⊆ U) →
    ∀ j,
      N j ⊆ U ∧ MeasurableSet (N j) ∧ Integrable (raw j) (v j) ∧
      (m j : Measure E4).restrict (N j) =
        (v j).withDensity (fun x => ENNReal.ofReal (raw j x)) ∧
      (v j).withDensityᵥ (raw j) = ((m j : Measure E4).restrict (N j)).toSignedMeasure

theorem the_same_weak_selected_cutoff_provides_its_actual_real_ring_measure :
    ExpectedOriginalB2862FixedSelectedNativeCutoffBridge := by
  intro K₀ O U θ g A J source m c r R K ρ N v raw cutoff cell
    hK hUO hOK hθ hθK hθU hG hPos hWeak hA hρ hCover hCells j
  have hUK : U ⊆ K₀ := hUO.trans hOK
  have hNU : N j ⊆ U := by
    intro x hx
    rw [hCover j] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact hCells j i hi
  have hNj : MeasurableSet (N j) := measurableSet_ball.diff measurableSet_closedBall
  have hJ : ∀ i k, MemLp (J (source j) i k) 2 ((volume : Measure E4).restrict K₀) :=
    (hWeak (source j)).2.1
  obtain ⟨hRawK,hCut,hCutPos,hCutOut,hEq,hIntegral⟩ :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g
      (A (source j)) (J (source j)) hK hUK hθ hθK hθU hG hPos (hA (source j)) hJ
  have hi : Integrable (raw j) (v j) := hRawK.mono_set (hNU.trans hUK)
  have hμ : (m j : Measure E4).restrict (N j) =
      (v j).withDensity (fun x => ENNReal.ofReal (raw j x)) := by
    change (m j : Measure E4).restrict (N j) =
      ((volume : Measure E4).restrict (N j)).withDensity (fun x => ENNReal.ofReal (raw j x))
    rw [(hρ j).2,withDensity_congr_ae (hρ j).1,MeasureTheory.restrict_withDensity hNj]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hNj] with x hx
    exact congrArg ENNReal.ofReal (show cutoff j x = raw j x from hEq (hNU hx))
  refine ⟨hNU,hNj,hi,hμ,?_⟩
  ext B hB
  have hRawPos (x : E4) : 0 ≤ raw j x := by
    change 0 ≤ Real.sqrt ((g x).det) * (Real.sqrt _) ^ 2
    positivity
  rw [withDensityᵥ_apply hi hB,Measure.toSignedMeasure_apply_measurable hB,hμ]
  change (∫ x in B, raw j x ∂(v j)) =
    (((v j).withDensity (fun x => ENNReal.ofReal (raw j x))) B).toReal
  rw [withDensity_apply _ hB]
  have hiB : IntegrableOn (raw j) B (v j) := hi.integrableOn
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hRawPos) hiB.aestronglyMeasurable

open private actual_shell_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative

/-- Raw, signed and positive projection all read precisely the one B2826
    reindexed weak stage. Quoted `m` is the finite measure at that stage, not its
    compactness-limit measure. -/
def ExpectedOriginalWeakLogFamilySignedDefectVariation : Prop :=
  ∀ (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (Mforce : ℝ)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ),
    let raw := fun j => nativeObservedEnergyDensity g (A (source j)) (J (source j))
    let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A (source j)) (J (source j))
    let plus := fun j => physicalMetricPlusDensity g (A (source j)) (J (source j))
    let κ := fun j => originalWeakLogSignedCoordinateDensity (A (source j)) (J (source j))
    let ring := fun j => originalLogDefectRing (c j) (r j) (R j)
    let ν := fun j => originalLogDefectVolume (c j) (r j) (R j)
    let δ := fun j => originalWeakLogSignedMassDefect (ν j) (raw j) (κ j)
    IsCompact K₀ → IsOpen U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g → (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ Mforce → ActualB2150NativeProjectedEnvelope g U A J Mforce →
    (∀ j, 0 < r j ∧ r j < R j) → Tendsto R atTop (𝓝 0) →
    ActualRawPhysicalLogShellDecision U raw cutoff m c r R →
    ∃ (K : ℕ → ℕ) (C : ℝ),
      let Y := fun j (i : Fin (K j)) =>
        actualClippedUnitLogShell (c j) (Real.log (r j)) (R j) i.val
      let M := fun j => ⨆ i : Fin (K j), (m j : Measure E4) (Y j i)
      0 < C ∧ Tendsto K atTop atTop ∧
      (ActualUniformSmallFixedWidthLogShellBranch m c r R M ∨
        ActualRawLargeUnitLogShellBranch raw m c r R K) ∧
      (∀ j, 0 < K j ∧ Real.exp (Real.log (r j) + ((K j - 1 : ℕ) : ℝ)) < R j ∧
        R j ≤ Real.exp (Real.log (r j) + (K j : ℝ))) ∧
      (∀ j,
        Pairwise (Disjoint on Y j) ∧ (⋃ i, Y j i) = ring j ∧
        ((m j : Measure E4).restrict (ring j)) =
          (ν j).withDensity (fun x => ENNReal.ofReal (raw j x)) ∧
        Integrable (κ j) (ν j) ∧
        δ j = ((m j : Measure E4).restrict (ring j)).toSignedMeasure -
          originalNormalizedLogSignedBulk (ν j) (κ j) ∧
        δ j = (ν j).withDensityᵥ (fun x => 2 * plus j x) ∧
        (δ j).variation = (ν j).withDensity (fun x => ENNReal.ofReal (2 * plus j x)) ∧
        (δ j).variation Set.univ < ⊤ ∧
        (∀ B : Set E4, MeasurableSet B →
          δ j B = (((m j : Measure E4).restrict (ring j)) B).toReal -
            (4 * Real.pi ^ 2) * ∫ x in B, κ j x ∂(ν j) ∧
          0 ≤ δ j B ∧ δ j B = ((δ j).variation B).toReal) ∧
        ((δ j).variation Set.univ).toReal = 2 * ∫ x, plus j x ∂(ν j) ∧
        ((δ j).variation Set.univ).toReal ≤ C * Mforce ^ 2 * (R j ^ 4 - r j ^ 4) ∧
        (∑ i, |δ j (Y j i)|) = ((δ j).variation Set.univ).toReal ∧
        ∀ (Z : Fin (K j) → Set E4),
          (∀ i, MeasurableSet (Z i) ∧ Z i ⊆ Y j i) →
          (∑ i, |δ j (Z i)|) = ((δ j).variation (⋃ i, Z i)).toReal ∧
          (∑ i, |δ j (Z i)|) ≤ C * Mforce ^ 2 * (R j ^ 4 - r j ^ 4)) ∧
      Tendsto (fun j => ((δ j).variation Set.univ).toReal) atTop (𝓝 0)

theorem the_same_original_weak_log_family_has_its_actual_signed_defect_variation :
    ExpectedOriginalWeakLogFamilySignedDefectVariation := by
  classical
  intro K₀ O U θ g A J Mforce source m c r R raw cutoff plus κ ring ν δ
    hK hU hUO hOK hθ hθK hθU hgMeas hg hPos hWeak hA hMforce hForce hRadius hR hGrid
  have hUK := hUO.trans hOK
  obtain ⟨K,ρ,hρ,hKinf,hKbounds,hParts,hTraces,hBranch⟩ := hGrid
  let Y := fun j (i : Fin (K j)) =>
    actualClippedUnitLogShell (c j) (Real.log (r j)) (R j) i.val
  have hPartsCover (j : ℕ) : (⋃ i, Y j i) = ring j :=
    (hParts j).2.1.symm
  have hRealCut (j : ℕ) :=
    the_same_weak_selected_cutoff_provides_its_actual_real_ring_measure
      K₀ O U θ g A J source m c r R K ρ hK hUO hOK hθ hθK hθU hg hPos hWeak hA
      (fun k => (hρ k).2) (fun k => (hParts k).2.1)
      (fun k i => ((hParts k).2.2.2 i.val).1) j
  have hN (j : ℕ) : MeasurableSet (ring j) := (hRealCut j).2.1
  have hNU (j : ℕ) : ring j ⊆ U := (hRealCut j).1
  have hSubset (j : ℕ) : ring j ⊆ U ∩ Metric.ball (c j) (R j) :=
    fun x hx => ⟨hNU j hx,hx.1⟩
  have hRaw (j : ℕ) : Integrable (raw j) (ν j) :=
    (hRealCut j).2.2.1
  have hRawPos (j : ℕ) (x : E4) : 0 ≤ raw j x := by
    change 0 ≤ Real.sqrt ((g x).det) * (Real.sqrt _) ^ 2
    positivity
  obtain ⟨B,D,hB,hD,hBD⟩ :=
    the_same_b2150_rows_bound_their_actual_small_physical_plus_mass K₀ U g hK hU hUK hgMeas hg hPos
  obtain ⟨hPoint,hPlusFamily⟩ := hBD A J Mforce hMforce hForce
  have hPlusData :=
    (hPlusFamily source c R ring hR (fun j => ⟨(hRadius j).1.trans (hRadius j).2,hN j,hSubset j⟩)).1
  have hPlus (j : ℕ) : Integrable (plus j) (ν j) := (hPlusData j).1
  let d := fun x => Real.sqrt ((g x).det)
  have hgCont : ContinuousOn g K₀ := continuousOn_pi.2 (fun i => continuousOn_pi.2 (hg i))
  have hdCont : ContinuousOn d K₀ :=
    Real.continuous_sqrt.comp_continuousOn' (continuous_id.matrix_det.comp_continuousOn' hgCont)
  obtain ⟨dMax,hdMax⟩ := hK.exists_bound_of_continuousOn hdCont
  let dTop := max dMax 1
  have hdt : 0 < dTop := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdBound (x : E4) (hx : x ∈ K₀) : d x ≤ dTop :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hdMax x hx).trans (le_max_left dMax 1))
  let V₁ := ((volume : Measure E4) (Metric.ball (0 : E4) 1)).toReal
  have hV₁ : 0 < V₁ := ENNReal.toReal_pos
    (ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self zero_lt_one⟩))
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne
  let C := 2 * B * dTop * V₁
  have hC : 0 < C := by dsimp [C]; positivity
  have hSame (j : ℕ) : (m j : Measure E4).restrict (ring j) =
      (ν j).withDensity (fun x => ENNReal.ofReal (raw j x)) :=
    (hRealCut j).2.2.2.1
  have hCore (j : ℕ) :=
    the_original_weak_log_rows_have_their_actual_signed_measure_core g (A (source j)) (J (source j))
      (c j) (r j) (R j) (fun x hx => hPos x (hUK (hNU j hx))) (hRaw j) (hPlus j)
  have hVolume (j : ℕ) :=
    actual_open_ring_has_sharp_upper_volume (c j) (r j) (R j) (hRadius j).1 (hRadius j).2
  have hVolumeFinite (j : ℕ) : IsFiniteMeasure (ν j) := ⟨by
    change ((volume : Measure E4).restrict (ring j)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact lt_top_iff_ne_top.mpr (hVolume j).1⟩
  have hPlusUpper (j : ℕ) :
      (∫ x, plus j x ∂(ν j)) ≤
        (B * Mforce ^ 2 * dTop) * (V₁ * (R j ^ 4 - r j ^ 4)) := by
    letI : IsFiniteMeasure (ν j) := hVolumeFinite j
    have hνU : ν j ≤ (volume : Measure E4).restrict U :=
      Measure.restrict_mono (hNU j) le_rfl
    have hPt : ∀ᵐ x ∂(ν j), 0 ≤ plus j x ∧ plus j x ≤ B * Mforce ^ 2 * d x :=
      ae_mono hνU (hPoint (source j))
    have hd : ∀ᵐ x ∂(ν j), d x ≤ dTop := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) (hN j)] with x hx
      exact hdBound x (hUK (hNU j hx))
    have hs : plus j ≤ᵐ[ν j] (fun _ => B * Mforce ^ 2 * dTop) := by
      filter_upwards [hPt,hd] with x hx hdx
      exact hx.2.trans (mul_le_mul_of_nonneg_left hdx (by positivity))
    have h1 := integral_mono_ae (hPlus j) (integrable_const (B * Mforce ^ 2 * dTop)) hs
    rw [integral_const,smul_eq_mul] at h1
    have hsM : ((ν j) Set.univ).toReal = ((volume : Measure E4) (ring j)).toReal := by
      change (((volume : Measure E4).restrict (ring j)) Set.univ).toReal =
        ((volume : Measure E4) (ring j)).toReal
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    change (∫ x, plus j x ∂(ν j)) ≤ ((ν j) Set.univ).toReal * (B * Mforce ^ 2 * dTop) at h1
    rw [hsM,mul_comm (((volume : Measure E4) (ring j)).toReal) (B * Mforce ^ 2 * dTop)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hVolume j).2 (by positivity))
  have hDiffVar (j : ℕ) :
      (δ j).variation = (ν j).withDensity (fun x => ENNReal.ofReal (2 * plus j x)) :=
    (hCore j).2.2.2.1
  have hPlusVarFinite (j : ℕ) : IsFiniteMeasure ((δ j).variation) := ⟨by
    rw [hDiffVar j,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hp2 : Integrable (fun x => 2 * plus j x) (ν j) := (hPlus j).const_mul 2
    apply lt_of_le_of_lt (lintegral_mono ?_) hp2.hasFiniteIntegral
    intro x
    change ENNReal.ofReal (2 * plus j x) ≤ ‖2 * plus j x‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩
  have hδEval (j : ℕ) (B : Set E4) (hB : MeasurableSet B) :
      δ j B = ((δ j).variation B).toReal ∧ 0 ≤ δ j B := by
    rw [hDiffVar j]
    exact (hCore j).2.2.2.2 B hB
  have hδUniv (j : ℕ) : ((δ j).variation Set.univ).toReal = 2 * ∫ x, plus j x ∂(ν j) := by
    rw [← (hδEval j Set.univ MeasurableSet.univ).1]
    have hδ2 : δ j = (ν j).withDensityᵥ (fun x => 2 * plus j x) := (hCore j).2.2.1
    rw [hδ2,withDensityᵥ_apply ((hPlus j).const_mul (2 : ℝ)) MeasurableSet.univ,
      Measure.restrict_univ,integral_const_mul]
  have hVarBound (j : ℕ) : ((δ j).variation Set.univ).toReal ≤
      C * Mforce ^ 2 * (R j ^ 4 - r j ^ 4) := by
    rw [hδUniv j]
    exact (mul_le_mul_of_nonneg_left (hPlusUpper j) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq
      (by dsimp [C];ring)
  have hY (j : ℕ) (i : Fin (K j)) : MeasurableSet (Y j i) :=
    -- This is the explicit B2826 clipped cell, including its last partial interval.
    actual_shell_measurable (c j) (Real.log (r j)) (R j) i.val
  have hDis (j : ℕ) : Pairwise (Disjoint on Y j) := by
    intro i k hik
    exact (hParts j).1 (fun he => hik (Fin.ext he))
  have hYMReal (j : ℕ) : (ν j).withDensityᵥ (raw j) = ((m j : Measure E4).restrict (ring j)).toSignedMeasure :=
    (hRealCut j).2.2.2.2
  have hδTrueDiff (j : ℕ) : δ j = ((m j : Measure E4).restrict (ring j)).toSignedMeasure -
      originalNormalizedLogSignedBulk (ν j) (κ j) := by
    change (ν j).withDensityᵥ (raw j) - originalNormalizedLogSignedBulk (ν j) (κ j) = _
    rw [hYMReal j]
  have hδAsDiff (j : ℕ) (B : Set E4) (hMeas : MeasurableSet B) :
      δ j B = (((m j : Measure E4).restrict (ring j)) B).toReal -
        (4 * Real.pi ^ 2) * ∫ x in B, κ j x ∂(ν j) := by
    rw [hδTrueDiff j,VectorMeasure.sub_apply,Measure.toSignedMeasure_apply_measurable hMeas,
      originalNormalizedLogSignedBulk,withDensityᵥ_apply (hCore j).2.1 hMeas,integral_const_mul]
    rfl
  refine ⟨K,C,hC,hKinf,hBranch,(fun j => ⟨(hKbounds j).1,(hKbounds j).2.1,(hKbounds j).2.2.1⟩),?_,?_⟩
  · intro j
    letI : IsFiniteMeasure ((δ j).variation) := hPlusVarFinite j
    refine ⟨hDis j,hPartsCover j,hSame j,(hCore j).1,hδTrueDiff j,(hCore j).2.2.1,hDiffVar j,
      measure_lt_top _ _,fun B hB => ⟨hδAsDiff j B hB,(hδEval j B hB).2,(hδEval j B hB).1⟩,
      hδUniv j,hVarBound j,?_,?_⟩
    · have hh := actual_disjoint_portions_add_as_real_defect ((δ j).variation) (δ j)
        (Y j) (hY j) (hDis j) (fun B hB => (hδEval j B hB).1)
      rw [hh,hPartsCover j]
      -- The variation has no mass outside the very ring that defines its carrier.
      have hSelf : (ν j).restrict (ring j) = ν j := by
        change ((volume : Measure E4).restrict (ring j)).restrict (ring j) =
          (volume : Measure E4).restrict (ring j)
        rw [Measure.restrict_restrict (hN j),Set.inter_self]
      rw [hDiffVar j,withDensity_apply _ (hN j),withDensity_apply _ MeasurableSet.univ,hSelf,Measure.restrict_univ]
    · intro Z hZ
      have hZD : Pairwise (Disjoint on Z) :=
        fun a b hab => (hDis j hab).mono (hZ a).2 (hZ b).2
      have hsum := actual_disjoint_portions_add_as_real_defect ((δ j).variation) (δ j)
        Z (fun i => (hZ i).1) hZD (fun B hB => (hδEval j B hB).1)
      refine ⟨hsum,?_⟩
      rw [hsum]
      have hUniv : (δ j).variation Set.univ ≠ ⊤ := (measure_lt_top _ _).ne
      exact (ENNReal.toReal_mono hUniv (measure_mono (Set.subset_univ _))).trans (hVarBound j)
  · have hUpper (j : ℕ) : ((δ j).variation Set.univ).toReal ≤ C * Mforce ^ 2 * R j ^ 4 := by
      exact (hVarBound j).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
    have hZ : Tendsto (fun j => (C * Mforce ^ 2) * R j ^ 4) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0),mul_zero] using
        (tendsto_const_nhds (x := C * Mforce ^ 2)).mul (hR.pow 4)
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hUpper hZ

end KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation
