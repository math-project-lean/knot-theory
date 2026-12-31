import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalNullSetsInEveryRegularChart

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalAnyTwoSmoothChartReadingsAgreeOnTheActualPhysicalFrame

universe u

/- Keep the chosen frame in the single function A. Only the base point of A
   changes when the inverse chart is cancelled. -/
private theorem read_on_source
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (hs : MeasurableSet c.source)
    (transfer : ∀ J : Model 4 → Prop,
      (∀ᵐ w ∂volume.restrict c.target, J w) ↔
        ∀ᵐ q ∂μ.restrict c.source, J (c q))
    (A : P → Fin 4 → Model 4) (y : P → Model 4)
    (T : Model 4 → Model 4 →L[ℝ] ℝ)
    (h : ∀ᵐ w ∂volume.restrict c.target, ∀ i,
      T w (A (c.symm w) i) = y (c.symm w) i) :
    ∀ᵐ q ∂μ.restrict c.source, ∀ i, T (c q) (A q i) = y q i := by
  have ht := (transfer (fun w => ∀ i, T w (A (c.symm w) i) = y (c.symm w) i)).mp h
  filter_upwards [ht, ae_restrict_mem (μ := μ) hs] with q hq hqs
  change ∀ i, T (c q) (A (c.symm (c q)) i) = y (c.symm (c q)) i at hq
  rwa [c.left_inv hqs] at hq

theorem any_two_smooth_chart_readings_agree_on_the_actual_physical_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let c := fun p : P => extChartAt (𝓡 4) p;
  let j : ∀ (_p q : P), TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
    fun p q => mfderiv (𝓡 4) (𝓡 4) (c p) q;
  let F := fun (p : P) (w : Model 4) (i : Fin 4) =>
    j p ((c p).symm w) (e ((c p).symm w) i);
  ∀ (y : P → Model 4) (p p' : P) (T T' : Model 4 → Model 4 →L[ℝ] ℝ),
    (∀ᵐ w ∂volume.restrict (c p).target, ∀ i,
      T w (F p w i) = y ((c p).symm w) i) →
    (∀ᵐ w ∂volume.restrict (c p').target, ∀ i,
      T' w (F p' w i) = y ((c p').symm w) i) →
    (∀ᵐ q ∂μ.restrict (c p).source, ∀ i,
      T (c p q) (j p q (e q i)) = y q i) ∧
    (∀ᵐ w ∂volume.restrict (c p).target,
      let q := (c p).symm w;
      q ∈ (c p').source → ∀ i,
        T w (j p q (e q i)) = T' (c p' q) (j p' q (e q i))) := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ e hS hFrames c j F y p p' T T' h h'
  have hs : MeasurableSet (c p).source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p).measurableSet
  have hs' : MeasurableSet (c p').source :=
    (isOpen_extChartAt_source (I := 𝓡 4) p').measurableSet
  obtain ⟨_, hback, hf⟩ :=
    OriginalTheSamePhysicalNullSetsInEveryRegularChart.the_same_physical_null_sets_in_every_regular_chart
      S hS hFrames p
  obtain ⟨_, _, hf'⟩ :=
    OriginalTheSamePhysicalNullSetsInEveryRegularChart.the_same_physical_null_sets_in_every_regular_chart
      S hS hFrames p'
  refine ⟨read_on_source μ (c p) hs hf (fun q i => j p q (e q i)) y T h, ?_⟩
  have hr := read_on_source μ (c p') hs' hf' (fun q i => j p' q (e q i)) y T' h'
  let J := fun q : P => q ∈ (c p').source → ∀ i,
    T' (c p' q) (j p' q (e q i)) = y q i
  have hμ : ∀ᵐ q ∂μ, J q := (ae_restrict_iff' hs').mp hr
  have hres : ∀ᵐ q ∂μ.restrict (c p).source, J q :=
    ae_mono Measure.restrict_le_self hμ
  have hchart : ∀ᵐ w ∂volume.restrict (c p).target, J ((c p).symm w) :=
    (hback J).mp hres
  filter_upwards [h, hchart] with w hw hw'
  exact fun hq i => (hw i).trans (hw' hq i).symm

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
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let c := fun p : P => extChartAt (𝓡 4) p;
  let j : ∀ (_p q : P), TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
    fun p q => mfderiv (𝓡 4) (𝓡 4) (c p) q;
  let F := fun (p : P) (w : Model 4) (i : Fin 4) =>
    j p ((c p).symm w) (e ((c p).symm w) i);
  ∀ (y : P → Model 4) (p p' : P) (T T' : Model 4 → Model 4 →L[ℝ] ℝ),
    (∀ᵐ w ∂volume.restrict (c p).target, ∀ i,
      T w (F p w i) = y ((c p).symm w) i) →
    (∀ᵐ w ∂volume.restrict (c p').target, ∀ i,
      T' w (F p' w i) = y ((c p').symm w) i) →
    (∀ᵐ q ∂μ.restrict (c p).source, ∀ i,
      T (c p q) (j p q (e q i)) = y q i) ∧
    (∀ᵐ w ∂volume.restrict (c p).target,
      let q := (c p).symm w;
      q ∈ (c p').source → ∀ i,
        T w (j p q (e q i)) = T' (c p' q) (j p' q (e q i))) := any_two_smooth_chart_readings_agree_on_the_actual_physical_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAnyTwoSmoothChartReadingsAgreeOnTheActualPhysicalFrame
