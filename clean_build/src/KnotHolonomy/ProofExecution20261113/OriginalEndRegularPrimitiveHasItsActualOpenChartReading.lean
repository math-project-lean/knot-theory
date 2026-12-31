import KnotHolonomy.ProofExecution20261113.OriginalEndNormalizedRegularChartHasItsActualSmoothInverse
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakRegularKernelHasItsActualPhysicalLocalPrimitive

noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRegularPrimitiveHasItsActualOpenChartReading

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (RegularChartData)

def ExpectedWholeB2447 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let m := (volume : Measure E)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let D := fun (i : Fin 3) (f : E → ℝ) (z : E) => fderiv ℝ f z (basis i)
    let J := fun (p : E → P) (z v : E) =>
      mfderiv 𝓘(ℝ,E) (𝓡 3) p z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    ∀ (q : P) (C : RegularChartData K n hn q) (r : ℝ),
      0 < r → Metric.closedBall (0 : E) r ⊆ Metric.ball 0 (C.r / 2) →
      let O := Metric.ball (0 : E) (C.r / 2)
      let ν := m.restrict O
      let chart := extChartAt (𝓡 3) q
      let z := fun w : E => chart q + C.L w
      let point := fun w : E => chart.symm (z w)
      let B := Metric.ball (0 : E) r
      let U := point '' B
      ∀ (v : Lp E 2 μ) (u : Lp E 2 ν) (prim : P → ℝ),
        ContinuousOn prim U →
        (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
          v (point w) j * g.tensor (point w)
            (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i : Fin 3,
            Integrable (fun w => prim (point w) * D i φ w) ν ∧
            Integrable (fun w => u w i * φ w) ν ∧
            (∫ w, prim (point w) * D i φ w ∂ν) = -(∫ w, u w i * φ w ∂ν)) →
        ∃ F : OpenPartialHomeomorph E P,
          F.target = U ∧ F.source = B ∧
          ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ F F.source ∧
          ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ F.symm F.target ∧
          let ν' := m.restrict F.source
          ∃ uc : Lp E 2 ν',
            (∀ᵐ w ∂ν', ∀ i : Fin 3,
              uc w i = ∑ j : Fin 3, v (F w) j * g.tensor (F w) (J F w (basis i)) (e (F w) j)) ∧
            ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ F.source →
              ∀ i : Fin 3,
                Integrable (fun w => prim (F w) * D i φ w) ν' ∧
                Integrable (fun w => uc w i * φ w) ν' ∧
                (∫ w, prim (F w) * D i φ w ∂ν') = -(∫ w, uc w i * φ w ∂ν')

private abbrev Coordinates := EuclideanSpace ℝ (Fin 3)

private theorem gradient_restrict_readback {ν η : Measure Coordinates}
    (u : Lp Coordinates 2 ν) (S : Set Coordinates) (h : ν.restrict S = η) :
    ∃ uS : Lp Coordinates 2 η, ⇑uS =ᵐ[η] ⇑u := by
  subst η
  exact ⟨LpToLpRestrictCLM Coordinates Coordinates ℝ ν 2 S u, LpToLpRestrictCLM_coeFn ℝ S u⟩

private theorem integral_restrict_of_zero_off {S : Set Coordinates} (hS : MeasurableSet S)
    (ν : Measure Coordinates) (g : Coordinates → ℝ) (hZero : ∀ x ∉ S, g x = 0) :
    (∫ x, g x ∂ν.restrict S) = ∫ x, g x ∂ν := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hZero x hx]

set_option maxHeartbeats 9000000 in
theorem the_original_end_regular_primitive_has_its_actual_open_chart_reading :
    ExpectedWholeB2447 := by
  classical
  intro K n hn P E μ m g e basis D J q C r hr hClosed O ν chart z point B U
    v u prim _hCont hRead hWeak
  obtain ⟨F, hSource, hTarget, _, hSmooth, hSmoothInv, hChart⟩ :=
    OriginalEndNormalizedRegularChartHasItsActualSmoothInverse.the_original_end_normalized_regular_chart_has_its_actual_smooth_inverse
      K n hn q C r hr hClosed
  refine ⟨F, hTarget, hSource, hSmooth, hSmoothInv, ?_⟩
  let νF := m.restrict F.source
  have hFO : F.source ⊆ O := hSource.symm ▸ Metric.ball_subset_closedBall.trans hClosed
  have hMeasure : ν.restrict F.source = νF := Measure.restrict_restrict_of_subset hFO
  have hLe : νF ≤ ν := Measure.restrict_mono hFO le_rfl
  have hMeas : MeasurableSet F.source := F.open_source.measurableSet
  obtain ⟨uc, huc⟩ := gradient_restrict_readback u F.source hMeasure
  have hSourceAE : ∀ᵐ w ∂νF, w ∈ F.source := ae_restrict_mem hMeas
  have hFPoint : (F : E → P) =ᵐ[νF] point :=
    hSourceAE.mono fun w hw => (hChart w (hSource ▸ hw)).1
  refine ⟨uc, ?_, ?_⟩
  · filter_upwards [hSourceAE, huc, hRead.filter_mono (ae_mono hLe)] with w hw hucw hReadw
    intro i
    obtain ⟨hwPoint, hwDerivative⟩ := hChart w (hSource ▸ hw)
    have hJ : @Eq E (J F w (basis i))
        (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (C.L (basis i))) :=
      eq_of_heq (hwDerivative (basis i))
    rw [hwPoint, hJ]
    exact (congrArg (fun x : E => x i) hucw).trans (hReadw i)
  · intro φ hφ hφc hφF i
    have hφB : tsupport φ ⊆ B := by
      rw [← show F.source = B from hSource]
      exact hφF
    obtain ⟨hPrim, hU, hPair⟩ := hWeak φ hφ hφc hφB i
    have hEqPrim : (fun w => prim (F w) * D i φ w) =ᵐ[νF]
        (fun w => prim (point w) * D i φ w) :=
      hFPoint.mono fun w hw => congrArg (fun p : P => prim p * D i φ w) hw
    have hEqU : (fun w => uc w i * φ w) =ᵐ[νF] (fun w => u w i * φ w) :=
      huc.mono fun w hw => congrArg (fun x : E => x i * φ w) hw
    have hZeroPrim (w : E) (hw : w ∉ F.source) : prim (point w) * D i φ w = 0 := by
      have hOff : w ∉ tsupport φ := fun ht => hw (hφF ht)
      change prim (point w) * fderiv ℝ φ w (basis i) = 0
      simp [fderiv_of_notMem_tsupport ℝ hOff]
    have hZeroU (w : E) (hw : w ∉ F.source) : u w i * φ w = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hw (hφF ht)), mul_zero]
    refine ⟨(hPrim.mono_measure hLe).congr hEqPrim.symm, (hU.mono_measure hLe).congr hEqU.symm, ?_⟩
    rw [integral_congr_ae hEqPrim, integral_congr_ae hEqU, ← hMeasure,
      integral_restrict_of_zero_off hMeas ν _ hZeroPrim, integral_restrict_of_zero_off hMeas ν _ hZeroU]
    exact hPair

end KnotHolonomy.ProofExecution20261113.OriginalEndRegularPrimitiveHasItsActualOpenChartReading
