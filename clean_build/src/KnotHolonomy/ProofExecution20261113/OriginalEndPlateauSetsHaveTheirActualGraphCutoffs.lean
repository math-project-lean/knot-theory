import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrthonormalFrame
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Compact smooth graph cutoffs on the actual filled-axis and regular chart domains. -/

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndPlateauSetsHaveTheirActualGraphCutoffs

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev P (K : Representative) := Complement K

/-- The cutoff and its full Euclidean derivative on the actual filled-axis domain. -/
theorem the_same_original_axis_plateau_has_its_actual_graph_cutoff
    (K : Representative) (c : Circle) (R : ℝ) :
    let W := tubeArclengthSpatialRegion K c R
    IsOpen W ∧ MeasurableSet W ∧
    ∀ O : Set E, IsCompact (closure O) → closure O ⊆ W →
      ∃ (χ : E → ℝ) (dMax : ℝ),
        ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ MeasurableSet (tsupport χ) ∧
        tsupport χ ⊆ W ∧ (∀ x ∉ tsupport χ, χ x = 0) ∧
        (∀ x ∈ O, χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        Measurable χ ∧ Measurable (fderiv ℝ χ) ∧ HasCompactSupport (fderiv ℝ χ) ∧
        0 ≤ dMax ∧ (∀ x, |χ x| ≤ 1 ∧ ‖fderiv ℝ χ x‖ ≤ dMax) := by
  let W := tubeArclengthSpatialRegion K c R
  have hW : IsOpen W := tubeArclengthSpatialRegion_isOpen K c R
  refine ⟨hW, hW.measurableSet, ?_⟩
  intro O hCompact hSubset
  obtain ⟨V, hV, hOV, hVW, hCompactV⟩ :=
    exists_open_between_and_isCompact_closure hCompact hW hSubset
  obtain ⟨χ, hSmooth, hRange, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV isClosed_closure hOV
  have hTopSupport : tsupport χ = closure V := by rw [tsupport, hSupport]
  have hχCompact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [hTopSupport]
    exact hCompactV
  have hDCompact := hχCompact.fderiv (𝕜 := ℝ)
  have hDContinuous := hSmooth.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := hDCompact.exists_bound_of_continuous hDContinuous
  have hχRange (x : E) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    hRange (mem_range_self x)
  refine ⟨χ, max D 0, hSmooth, hχCompact, (isClosed_tsupport χ).measurableSet, (by rw [hTopSupport]; exact hVW),
    fun _ hx => image_eq_zero_of_notMem_tsupport hx, fun x hx => (hOne x).mp (subset_closure hx),
    hχRange, hSmooth.continuous.measurable, hDContinuous.measurable, hDCompact, le_max_right _ _, ?_⟩
  intro x
  exact ⟨(abs_of_nonneg (hχRange x).1).trans_le (hχRange x).2, (hD x).trans (le_max_left _ _)⟩

private theorem regular_domain_open {K : Representative} (q : P K)
    (L : E ≃L[ℝ] E) (r : ℝ) :
    let chart := extChartAt (𝓡 3) q
    IsOpen (chart.source ∩ (fun p : P K => L.symm (chart p - chart q)) ⁻¹' Metric.ball (0 : E) r) := by
  let chart := extChartAt (𝓡 3) q
  have h : ContinuousOn (fun p : P K => L.symm (chart p - chart q)) chart.source :=
    L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)
  exact h.isOpen_inter_preimage (isOpen_extChartAt_source q) Metric.isOpen_ball

private abbrev physicalDifferential {K : Representative} (n : ℕ) (χ : P K → ℝ)
    (p : P K) : E :=
  WithLp.toLp 2 (fun i : Fin 3 => NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ p)
    (mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ p (patchedConeFrame K (n : ℝ) 1 p i)))

private theorem physicalDifferential_continuous {K : Representative} (n : ℕ)
    (hn : (n : ℝ) ≠ 0) {χ : P K → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ) :
    Continuous (physicalDifferential n χ) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun p : P K => mvfderiv (𝓡 3) χ p (patchedConeFrame K (n : ℝ) 1 p i))
  exact ((mvfderiv_evaluation_contMDiff (𝓡 3) χ hχ).comp
    (patchedConeFrame_contMDiff K hn 1 i)).continuous

private theorem physicalDifferential_compact {K : Representative} (n : ℕ)
    {χ : P K → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (physicalDifferential n χ) := by
  apply HasCompactSupport.of_support_subset_isCompact hχ
  intro p hp
  by_contra hOutside
  have hLocal : χ =ᶠ[𝓝 p] (fun _ : P K => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hOutside
  have hZero : mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ p = 0 := by
    rw [hLocal.mfderiv_eq, mfderiv_const]
    ext v
    simp
  exact hp (by simp [physicalDifferential, hZero, Pi.zero_def])

/-- The cutoff for the original normalized extended chart and its physical derivative. -/
theorem the_same_original_regular_plateau_has_its_actual_graph_cutoff
    (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (q : Complement K) (L : E ≃L[ℝ] E) (r : ℝ) :
    let chart := extChartAt (𝓡 3) q
    let U := chart.source ∩ (fun p : Complement K => L.symm (chart p - chart q)) ⁻¹' Metric.ball (0 : E) r
    let e := patchedConeFrame K (n : ℝ) 1
    IsOpen U ∧ MeasurableSet U ∧
    ∀ O : Set (Complement K), IsCompact (closure O) → closure O ⊆ U →
      ∃ (χ : Complement K → ℝ) (D : ℝ),
        let dχ := fun p : Complement K => (WithLp.toLp 2
          (fun i : Fin 3 => NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ p)
            (mfderiv (𝓡 3) 𝓘(ℝ,ℝ) χ p (e p i))) : E)
        ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧ MeasurableSet (tsupport χ) ∧
        tsupport χ ⊆ U ∧ (∀ p ∉ tsupport χ, χ p = 0) ∧
        (∀ p ∈ O, χ p = 1) ∧ (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) ∧
        Measurable χ ∧ Measurable dχ ∧ HasCompactSupport dχ ∧
        0 ≤ D ∧ (∀ p, |χ p| ≤ 1 ∧ ‖dχ p‖ ≤ D) := by
  let chart := extChartAt (𝓡 3) q
  let U := chart.source ∩ (fun p : P K => L.symm (chart p - chart q)) ⁻¹' Metric.ball (0 : E) r
  let : LocallyCompactSpace (P K) := (complement_isOpen K).locallyCompactSpace
  let : SigmaCompactSpace (P K) := inferInstance
  have hU : IsOpen U := regular_domain_open q L r
  refine ⟨hU, hU.measurableSet, ?_⟩
  intro O hCompact hSubset
  obtain ⟨V, hV, hOV, hVU, hCompactV⟩ :=
    exists_open_between_and_isCompact_closure hCompact hU hSubset
  obtain ⟨χ, hSmooth, hRange, hSupport, hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡 3) (n := (⊤ : ℕ∞)) hV isClosed_closure hOV
  have hTopSupport : tsupport χ = closure V := by rw [tsupport, hSupport]
  have hχCompact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [hTopSupport]
    exact hCompactV
  have hDCompact := physicalDifferential_compact n hχCompact
  have hDContinuous := physicalDifferential_continuous n hn hSmooth
  obtain ⟨D, hD⟩ := hDCompact.exists_bound_of_continuous hDContinuous
  have hχRange (p : P K) : 0 ≤ χ p ∧ χ p ≤ 1 :=
    hRange (mem_range_self p)
  refine ⟨χ, max D 0, hSmooth, hχCompact, (isClosed_tsupport χ).measurableSet, (by rw [hTopSupport]; exact hVU),
    fun _ hp => image_eq_zero_of_notMem_tsupport hp, fun p hp => (hOne p).mp (subset_closure hp),
    hχRange, hSmooth.continuous.measurable, hDContinuous.measurable, hDCompact, le_max_right _ _, ?_⟩
  intro p
  exact ⟨(abs_of_nonneg (hχRange p).1).trans_le (hχRange p).2, (hD p).trans (le_max_left _ _)⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndPlateauSetsHaveTheirActualGraphCutoffs
