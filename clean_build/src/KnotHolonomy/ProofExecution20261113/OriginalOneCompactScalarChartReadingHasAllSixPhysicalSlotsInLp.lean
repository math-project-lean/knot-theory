import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace
open KnotHolonomy.Dots.Development.GaugeGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactScalarChartReadingHasAllSixPhysicalSlotsInLp

universe u

theorem one_compact_scalar_chart_reading_has_all_six_physical_slots_in_lp :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let H₂ := Lp V₂ 2 μ;
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ γ : Forms,
    CovariantSobolev.SmoothTensor ℝ (fun q => (γ q).toContinuousMultilinearMap) →
    ∀ L : Set P, IsCompact L → (∀ q ∉ L, γ q = 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, ‖readZero γ q‖ ≤ C) ∧
    Measurable (readZero γ) ∧
      MemLp (readZero γ) 2 μ ∧
      ∃ f : H₂, (⇑f =ᵐ[μ] readZero γ) ∧
        (∀ᵐ q ∂μ, q ∉ L → f q = 0) ∧
        ∀ g : H₂, ⇑g =ᵐ[μ] readZero γ → g = f := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hGeom hFrames Forms μ V₂ H₂ readZero γ hγ L hL hZero
  obtain ⟨_hAmbient, _hVol, hoff, hm, _hmOne, ⟨B, hB, hb⟩, hLp, _hLpOne⟩ :=
    OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets.the_original_scalar_regular_compact_forms_have_their_actual_first_l2_jets
      S hGeom hFrames L γ hL hγ hZero
  have hbound (q : P) : ‖readZero γ q‖ ≤ B := by
    refine le_trans ?_ (hb q)
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hread : MemLp (readZero γ) 2 μ := hLp
  let f : H₂ := hread.toLp (readZero γ)
  have hf : ⇑f =ᵐ[μ] readZero γ := hread.coeFn_toLp
  refine ⟨⟨B, hB, hbound⟩, hm, hread, f, hf, ?_, ?_⟩
  · filter_upwards [hf] with q hq
    exact fun h => hq.trans (hoff q h).1
  · intro g' hg'
    exact Lp.ext (hg'.trans hf.symm)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let H₂ := Lp V₂ 2 μ;
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ γ : Forms,
    CovariantSobolev.SmoothTensor ℝ (fun q => (γ q).toContinuousMultilinearMap) →
    ∀ L : Set P, IsCompact L → (∀ q ∉ L, γ q = 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, ‖readZero γ q‖ ≤ C) ∧
    Measurable (readZero γ) ∧
      MemLp (readZero γ) 2 μ ∧
      ∃ f : H₂, (⇑f =ᵐ[μ] readZero γ) ∧
        (∀ᵐ q ∂μ, q ∉ L → f q = 0) ∧
        ∀ g : H₂, ⇑g =ᵐ[μ] readZero γ → g = f := one_compact_scalar_chart_reading_has_all_six_physical_slots_in_lp.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactScalarChartReadingHasAllSixPhysicalSlotsInLp
