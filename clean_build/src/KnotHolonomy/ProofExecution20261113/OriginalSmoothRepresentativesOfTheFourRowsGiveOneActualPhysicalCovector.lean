import KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartRecoversItsTrueSmoothLinearCovector
import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalPhysicalReadingAndEveryLocalPullbackAreUnique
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
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 350000

open private covector_of_column_values from
  KnotHolonomy.ProofExecution20261113.OriginalOneRegularChartRecoversItsTrueSmoothLinearCovector
open private pulled pulled_eval backward_eq from
  KnotHolonomy.ProofExecution20261113.OriginalOneGlobalPhysicalReadingAndEveryLocalPullbackAreUnique

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothRepresentativesOfTheFourRowsGiveOneActualPhysicalCovector

universe u

/- Surjectivity of the column evaluations identifies the *given* functional
   with the inverse-matrix realization, even when the given field is rough. -/
private theorem identify_rows
    (D : Fin 4 → Model 4) (A : Fin 4 → Model 4 → ℝ)
    (hreal : ∀ v : Model 4, ∃ L : Model 4 →L[ℝ] ℝ,
      (∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = A i v) ∧
      (∀ i, L (D i) = v i))
    (R : Model 4 →L[ℝ] ℝ) (v : Model 4) (hr : ∀ i, R (D i) = v i) :
    ∀ i, R (EuclideanSpace.basisFun (Fin 4) ℝ i) = A i v := by
  have hfull : ∀ x : Model 4, ∃ L : Model 4 →L[ℝ] ℝ, ∀ i, L (D i) = x i := by
    intro x
    obtain ⟨L, _, hL⟩ := hreal x
    exact ⟨L, hL⟩
  obtain ⟨L, hbase, hcol⟩ := hreal v
  have heq := covector_of_column_values D hfull R L
    (fun i => (hr i).trans (hcol i).symm)
  rw [heq]
  exact hbase

section Chart

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]

private theorem full_pullback (p : P) (β : P → Model 4 →L[ℝ] ℝ)
    (w : Model 4) (hw : w ∈ (extChartAt (𝓡 4) p).target) :
    pulled p β w = (β ((extChartAt (𝓡 4) p).symm w)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) p).symm w) := by
  unfold pulled
  rw [backward_eq p w hw]

private theorem row_eval (p : P) (β : P → Model 4 →L[ℝ] ℝ)
    (w : Model 4) (hw : w ∈ (extChartAt (𝓡 4) p).target) (i : Fin 4) :
    β ((extChartAt (𝓡 4) p).symm w)
      (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i) =
    pulled p β w (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  exact congrArg (fun L : Model 4 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (full_pullback p β w hw).symm

end Chart

theorem smooth_representatives_of_the_four_rows_give_one_actual_physical_covector :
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
  let _F := fun (p : P) (w : Model 4) (i : Fin 4) =>
    j p ((c p).symm w) (e ((c p).symm w) i);
  ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
  (∀ p : P, ∃ H : Model 4 → Fin 4 → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (c p).target) ∧
    (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, H w i = β ((c p).symm w)
      (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
  ∃ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ᵐ q ∂μ, ∀ v, α q v = β q v) ∧
    ∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ e hS hFrames c j F β hrows
  let y : P → Model 4 := fun q => WithLp.toLp 2 (fun i => β q (e q i))
  let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun V i k => (V k).ofLp i
  let A := fun (p : P) (w : Model 4) (i : Fin 4) (v : Model 4) =>
    ∑ k : Fin 4, (mat (F p w))⁻¹ k i * v k
  have hpoint (p : P) (w : Model 4) (hw : w ∈ (c p).target) (v : Model 4) :
      ∃ L : Model 4 →L[ℝ] ℝ,
        (∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = A p w i v) ∧
        (∀ i, L (F p w i) = v i) := by
    obtain ⟨r, hr, _, _, _, hball⟩ :=
      OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
        S hS hFrames p w hw
    have hcenter : w ∈ Metric.closedBall w r := Metric.mem_closedBall_self hr.le
    obtain ⟨L, hb, hf, _⟩ := (hball w hcenter).2.2.2 v
    exact ⟨L, hb, hf⟩
  have hlocal : ∀ p : P, ∃ T : Model 4 → Model 4 →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ T (c p).target ∧
      (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, T w (F p w i) = y ((c p).symm w) i) ∧
      ∀ U : Set (Model 4), IsOpen U → U ⊆ (c p).target →
        ∀ R : Model 4 → Model 4 →L[ℝ] ℝ, ContinuousOn R U →
          (∀ᵐ w ∂volume.restrict U, ∀ i, R w (F p w i) = y ((c p).symm w) i) →
          EqOn T R U := by
    intro p
    obtain ⟨H, hH, hagree⟩ := hrows p
    let Y := fun w i => A p w i (y ((c p).symm w))
    have hopen : IsOpen (c p).target := isOpen_extChartAt_target p
    have hHY : H =ᵐ[volume.restrict (c p).target] Y := by
      filter_upwards [ae_restrict_mem hopen.measurableSet, hagree] with w hw h
      have hr : ∀ i, pulled p β w (F p w i) = y ((c p).symm w) i :=
        fun i => pulled_eval p β w hw (e ((c p).symm w) i)
      have hb := identify_rows (F p w) (A p w) (hpoint p w hw)
        (pulled p β w) (y ((c p).symm w)) hr
      funext i
      exact (h i).trans ((row_eval p β w hw i).trans (hb i))
    obtain ⟨T, hT, _, hread, hu⟩ :=
      OriginalOneRegularChartRecoversItsTrueSmoothLinearCovector.one_regular_chart_recovers_its_true_smooth_linear_covector
        S hS hFrames p y H hH hHY
    exact ⟨T, hT, hread, hu⟩
  obtain ⟨α, hsmooth, hglobal, _, _, _⟩ :=
    OriginalOneGlobalPhysicalReadingAndEveryLocalPullbackAreUnique.one_global_physical_reading_and_every_local_pullback_are_unique
      S hS hFrames y hlocal
  refine ⟨α, ?_, ?_⟩
  · -- At a good physical point use its own chart, with no new exceptional set.
    filter_upwards [hglobal] with q hq
    let w := c q q
    have hsrc : q ∈ (c q).source := mem_extChartAt_source (I := 𝓡 4) q
    have hw : w ∈ (c q).target := (c q).map_source hsrc
    have hleft : (c q).symm w = q := (c q).left_inv hsrc
    have hread : ∀ i, α ((c q).symm w) (e ((c q).symm w) i) =
        β ((c q).symm w) (e ((c q).symm w) i) := by
      rw [hleft]
      exact hq
    have hfull : ∀ x : Model 4, ∃ L : Model 4 →L[ℝ] ℝ, ∀ i, L (F q w i) = x i := by
      intro x
      obtain ⟨L, _, hL⟩ := hpoint q w hw x
      exact ⟨L, hL⟩
    have heq : pulled q α w = pulled q β w := by
      apply covector_of_column_values (F q w) hfull
      intro i
      exact (pulled_eval q α w hw (e ((c q).symm w) i)).trans
        ((hread i).trans (pulled_eval q β w hw (e ((c q).symm w) i)).symm)
    have hall : ∀ v : Model 4, α ((c q).symm w) v = β ((c q).symm w) v := by
      intro v
      exact (pulled_eval q α w hw v).symm.trans
        ((congrArg (fun L : Model 4 →L[ℝ] ℝ => L (j q ((c q).symm w) v)) heq).trans
          (pulled_eval q β w hw v))
    rw [hleft] at hall
    exact hall
  · intro p
    apply (hsmooth p).congr
    intro w hw
    exact (full_pullback p α w hw).symm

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
  let _F := fun (p : P) (w : Model 4) (i : Fin 4) =>
    j p ((c p).symm w) (e ((c p).symm w) i);
  ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
  (∀ p : P, ∃ H : Model 4 → Fin 4 → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (c p).target) ∧
    (∀ᵐ w ∂volume.restrict (c p).target, ∀ i, H w i = β ((c p).symm w)
      (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
  ∃ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ᵐ q ∂μ, ∀ v, α q v = β q v) ∧
    ∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((c p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (c p).symm z)) (c p).target := smooth_representatives_of_the_four_rows_give_one_actual_physical_covector.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothRepresentativesOfTheFourRowsGiveOneActualPhysicalCovector
