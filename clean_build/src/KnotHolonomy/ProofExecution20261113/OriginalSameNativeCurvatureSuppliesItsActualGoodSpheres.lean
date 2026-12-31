import KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres
import KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace

noncomputable section

open Set Function MeasureTheory Matrix
open scoped ENNReal NNReal BigOperators InnerProductSpace ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)

namespace KnotHolonomy.ProofExecution20261113.OriginalSameNativeCurvatureSuppliesItsActualGoodSpheres

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

local instance : MeasurableSpace V := borel V

def ExpectedWholeB2728 : Prop :=
  ∀ (center : E4) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let F := fun (x : E4) i j =>
      curvatureRow (fun k => A k x) (fun k l => J k l x) i j
    let basis := S4StereographicMetric.basis
    let proj := fun (p : S3) (i : Fin 4) =>
      basis i - ⟪basis i, (p : E4)⟫_ℝ • (p : E4)
    let evalF := fun (x u v : E4) =>
      ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • F x i j
    let normalised := fun (r : ℝ) (p : S3) =>
      coordinateTwoSquare (fun i j =>
        evalF (center + r • (p : E4)) (proj p i) (proj p j))
    let trace := fun (r : ℝ) (p : S3) =>
      coordinateTwoSquare (fun i j =>
        evalF (center + r • (p : E4)) (r • proj p i) (r • proj p j))
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ Metric.closedBall center 1, (g x).PosDef) → g center = 1 →
    (∀ i j, Measurable (fun x => F x i j)) →
    let density := fun x => ENNReal.ofReal (nativeObservedEnergyDensity g A J x)
    let annulus := fun a b : ℝ => {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp a) (Real.exp b)}
    let slice := fun s : ℝ => ∫⁻ p : S3, ENNReal.ofReal (trace (Real.exp s) p) ∂sphereSurfaceMeasure
    Measurable density →
    (∀ p i, ⟪proj p i, (p : E4)⟫_ℝ = 0 ∧ ‖proj p i‖ ≤ 1) ∧
    (∀ r p, trace r p = r ^ 4 * normalised r p) ∧
    Measurable (fun z : ℝ × S3 => ENNReal.ofReal (trace z.1 z.2)) ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ p : S3,
        0 ≤ trace r p ∧
        trace r p ≤ 64 * r ^ 4 * nativeObservedEnergyDensity g A J (center + r • (p : E4)) ∧
        ENNReal.ofReal (trace r p) ≤
          (64 : ℝ≥0∞) * ENNReal.ofReal (r ^ 4) *
            ENNReal.ofReal (nativeObservedEnergyDensity g A J (center + r • (p : E4)))) ∧
      Measurable slice ∧
      (∀ a b : ℝ, a < b →
        (∫⁻ x in annulus a b, density x) =
          ∫⁻ s in Ioo a b, ENNReal.ofReal ((Real.exp s) ^ 4) *
            (∫⁻ p : S3, density (center + Real.exp s • (p : E4)) ∂sphereSurfaceMeasure)) ∧
      ∀ (a : ℝ) (N : ℕ) (δ : ℝ≥0), Real.exp (a + (N : ℝ)) ≤ r₀ →
        (∀ j : Fin N, (∫⁻ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), density x) ≤ δ) →
        (∀ j : Fin N, (∫⁻ s in Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), slice s) ≤
          (64 : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
        ∃ t : Fin N → ℝ,
          (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) ∧
          StrictMono t ∧
          (∀ j, 0 < Real.exp (t j) ∧ Real.exp (t j) ≤ r₀ ∧ slice (t j) ≤
            (64 : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
          (∀ i j, j.val = i.val + 1 →
            1 < Real.exp (t j) / Real.exp (t i) ∧
            Real.exp (t j) / Real.exp (t i) < Real.exp 2)



open OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
  (the_same_native_radial_curvature_supplies_its_actual_tangent_trace)
open OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres
  (the_same_native_log_annuli_supply_their_actual_good_spheres)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

private theorem radial_trace_on_active_log_windows
    (center : E4) (density : E4 → ℝ≥0∞) (radialTrace : ℝ → S3 → ℝ≥0∞) (r₀ : ℝ)
    (hDensity : Measurable density)
    (hTrace : Measurable (fun z : ℝ × S3 => radialTrace z.1 z.2))
    (hComparison : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ p : S3,
      radialTrace r p ≤ (64 : ℝ≥0∞) * ENNReal.ofReal (r ^ 4) *
        density (center + r • (p : E4))) :
    let annulus := fun a b : ℝ => {x : E4 | ‖x - center‖ ∈ Ioo (Real.exp a) (Real.exp b)}
    let slice := fun s : ℝ => ∫⁻ p : S3, radialTrace (Real.exp s) p ∂sphereSurfaceMeasure
    Measurable slice ∧
    (∀ a b : ℝ, a < b →
      (∫⁻ x in annulus a b, density x) =
        ∫⁻ s in Ioo a b, ENNReal.ofReal ((Real.exp s) ^ 4) *
          (∫⁻ p : S3, density (center + Real.exp s • (p : E4)) ∂sphereSurfaceMeasure)) ∧
    ∀ (a : ℝ) (N : ℕ) (δ : ℝ≥0), Real.exp (a + (N : ℝ)) ≤ r₀ →
      (∀ j : Fin N, (∫⁻ x in annulus (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), density x) ≤ δ) →
      (∀ j : Fin N, (∫⁻ s in Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), slice s) ≤
        (64 : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
      ∃ t : Fin N → ℝ,
        (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) ∧
        StrictMono t ∧
        (∀ j, 0 < Real.exp (t j) ∧ Real.exp (t j) ≤ r₀ ∧
          slice (t j) ≤ (64 : ℝ≥0∞) * (δ : ℝ≥0∞)) ∧
        (∀ i j, j.val = i.val + 1 →
          1 < Real.exp (t j) / Real.exp (t i) ∧ Real.exp (t j) / Real.exp (t i) < Real.exp 2) := by
  intro annulus slice
  obtain ⟨_, hCoarea, hChoose⟩ :=
    the_same_native_log_annuli_supply_their_actual_good_spheres center density hDensity
  let logTrace (z : ℝ × S3) : ℝ≥0∞ := radialTrace (Real.exp z.1) z.2
  have hExpFst : Measurable (fun z : ℝ × S3 => Real.exp z.1) :=
    Real.continuous_exp.measurable.comp measurable_fst
  have hLogPoint : Measurable (fun z : ℝ × S3 => (Real.exp z.1, z.2)) :=
    hExpFst.prodMk measurable_snd
  have hLogTrace : Measurable logTrace := hTrace.comp hLogPoint
  have hSlice : Measurable slice := hLogTrace.lintegral_prod_right'
  refine ⟨hSlice, hCoarea, ?_⟩
  intro a N δ hUpper hAnnulus
  let active : Set (ℝ × S3) := {z | Real.exp z.1 ≤ r₀}
  let cutTrace : ℝ × S3 → ℝ≥0∞ := active.indicator logTrace
  have hActive : MeasurableSet active := measurableSet_le hExpFst measurable_const
  have hCut : Measurable cutTrace := hLogTrace.indicator hActive
  have hCutAt (s : ℝ) (p : S3) (hs : Real.exp s ≤ r₀) : cutTrace (s,p) = logTrace (s,p) :=
    Set.indicator_of_mem (show (s, p) ∈ active from hs) logTrace
  have hCutBound (s : ℝ) (p : S3) : cutTrace (s,p) ≤
      ((64 : NNReal) : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s) ^ 4) *
        density (center + Real.exp s • (p : E4)) := by
    by_cases hs : Real.exp s ≤ r₀
    · rw [hCutAt s p hs]
      exact hComparison (Real.exp s) (Real.exp_pos s) hs p
    · have hOutside : (s,p) ∉ active := hs
      rw [show cutTrace (s,p) = 0 from Set.indicator_of_notMem hOutside logTrace]
      exact zero_le
  let cutSlice (s : ℝ) := ∫⁻ p : S3, cutTrace (s,p) ∂sphereSurfaceMeasure
  have hSliceRead (s : ℝ) (hs : Real.exp s ≤ r₀) : cutSlice s = slice s := by
    change (∫⁻ p : S3, cutTrace (s,p) ∂sphereSurfaceMeasure) =
      ∫⁻ p : S3, logTrace (s,p) ∂sphereSurfaceMeasure
    exact lintegral_congr (μ := sphereSurfaceMeasure) (fun p => hCutAt s p hs)
  have hCellRadius (j : Fin N) {s : ℝ}
      (hs : s ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1)) : Real.exp s ≤ r₀ := by
    have hStep : j.val + 1 ≤ N := Nat.succ_le_of_lt j.isLt
    have hStepReal : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hStep
    have hsUpper : s ≤ a + (N : ℝ) := by linarith only [hs.2, hStepReal]
    exact (Real.exp_le_exp.mpr hsUpper).trans hUpper
  obtain ⟨_, hCutCells, t, htCell, htMono, htCutSmall, htGap⟩ :=
    hChoose a N δ 64 cutTrace hCut hCutBound hAnnulus
  refine ⟨?_, t, htCell, htMono, ?_, htGap⟩
  · intro j
    calc
      (∫⁻ s in Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), slice s) =
          ∫⁻ s in Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ) + 1), cutSlice s :=
        setLIntegral_congr_fun measurableSet_Ioo
          (fun s hs => (hSliceRead s (hCellRadius j hs)).symm)
      _ ≤ _ := hCutCells j
  · intro j
    have htRadius := hCellRadius j (htCell j)
    refine ⟨Real.exp_pos (t j), htRadius, ?_⟩
    rw [← hSliceRead (t j) htRadius]
    exact htCutSmall j

theorem the_same_native_curvature_supplies_its_actual_good_spheres :
    ExpectedWholeB2728 := by
  delta ExpectedWholeB2728
  intro center g A J F basis proj evalF normalised trace hSmooth hPositive hCenter hCurvature
    density annulus slice hDensity
  obtain ⟨hTangent, hScale, hTrace, r₀, hr₀, hr₀Upper, hComparison⟩ :=
    the_same_native_radial_curvature_supplies_its_actual_tangent_trace
      center g A J hSmooth hPositive hCenter hCurvature
  have hWindows := radial_trace_on_active_log_windows center density
    (fun r p => ENNReal.ofReal (trace r p)) r₀ hDensity hTrace
    (fun r hr hrUpper p => (hComparison r hr hrUpper p).2.2)
  exact ⟨hTangent, hScale, hTrace, r₀, hr₀, hr₀Upper, hComparison, hWindows⟩

end KnotHolonomy.ProofExecution20261113.OriginalSameNativeCurvatureSuppliesItsActualGoodSpheres
