import KnotHolonomy.ProofExecution20261113.OriginalOneConstantChangeAtTheCenterReadsAllSixRegularProbes
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow
import KnotHolonomy.ProofExecution20261113.OriginalEveryConstantTwoFormHasTheSameCoreProjectionOnOneChartBall
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.Elementwise

open KnotHolonomy.Dots.Development.GaugeGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameThreePhysicalCoreFormsAreNormalizedAtTheChartCenter

universe u

open private doubled_test from
  KnotHolonomy.ProofExecution20261113.OriginalEveryConstantTwoFormHasTheSameCoreProjectionOnOneChartBall

theorem the_same_three_physical_core_forms_are_normalized_at_the_chart_center :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let frame := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![frame q (ASDGeometry.pairFirst i),
      frame q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![frame q i.1,frame q i.2.1,frame q i.2.2]) : V₃);
  let Core := {β : Forms //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (frame (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ x ∈ c.target, ∃ L : Model 4 ≃L[ℝ] Model 4,
      (∀ i, L (b i) = F x i) ∧
      (∀ i j, (L.symm (b j)).ofLp i = (mat (F x))⁻¹ i j) ∧
      ∀ r : Fin 6 → ℝ, ∃ β : Core,
        let B := ((β.val (c.symm x)).compContinuousLinearMap (E x)).compContinuousLinearMap
          L.toContinuousLinearMap;
        ∀ l : Fin 6, B ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
          r l + ε (c.symm x) * r (ASDGeometry.complementaryPair l) := by
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ Forms ε frame Dref tensor hodge readZero readOne Core
    hFrames p c j F mat b E x hx
  obtain ⟨R, hR, htarget, _, _, hball⟩ :=
    OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
      S hS hFrames p x hx
  have hGram : (mat (F x))ᵀ * ASDGeometry.chartMetricGram G g p x * mat (F x) = 1 :=
    (hball x (Metric.mem_closedBall_self hR.le)).2.2.1
  obtain ⟨L, hL, hi, htest, _⟩ :=
    OriginalOneConstantChangeAtTheCenterReadsAllSixRegularProbes.one_constant_change_at_the_center_reads_all_six_regular_probes
      (F x) (ASDGeometry.chartMetricGram G g p x) hGram
  refine ⟨L, hL, hi, ?_⟩
  let q := c.symm x
  have hframe (i : Fin 4) : E x (L (b i)) = frame q i := by
    rw [hL]
    have h := congrArg (fun f => f (frame q i))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 4) (x := p) hx)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    have hopen : IsOpen c.target := isOpen_extChartAt_target p
    dsimp only [E]
    rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds hx)]
    exact h
  intro r
  obtain ⟨T, hT⟩ := htest r
  obtain ⟨a, ha, hc, hs, hdouble⟩ := doubled_test x hR T
  obtain ⟨_, _, _, _, _, hprobe⟩ :=
    OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection.every_actual_regular_chart_probe_tests_the_self_dual_correction
      S hS hFrames
  obtain ⟨γ, β, _, _, hsm, hloc, _, hproj, _⟩ := hprobe p a ha hc (hs.trans htarget)
  have hγ : γ q = ((2 : ℝ) • T).compContinuousLinearMap (j q) := by
    have h : γ q = (a (c q)).compContinuousLinearMap (j q) := hloc q (c.map_target hx)
    have heq : c q = x := c.right_inv hx
    rw [heq, hdouble x (Metric.mem_closedBall_self (half_pos hR).le)] at h
    exact h
  let v := fun k : Fin 6 =>
    ![frame q (ASDGeometry.pairFirst k), frame q (ASDGeometry.pairSecond k)]
  have hread (k : Fin 6) : γ q (v k) = 2 * r k := by
    rw [hγ, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← hT k]
    apply congrArg (fun z : ℝ => 2 * z)
    apply congrArg T
    funext i
    fin_cases i <;> rfl
  refine ⟨β, ?_⟩
  intro B l
  have hpull : B ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
      β.val q (v l) := by
    dsimp only [B]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply congrArg (β.val q)
    funext i
    fin_cases i
    · exact hframe (ASDGeometry.pairFirst l)
    · exact hframe (ASDGeometry.pairSecond l)
  have hrow := (OriginalScalarPhysicalHodgePreservesTheSameRegularSmoothTests.the_same_original_scalar_physical_hodge_preserves_the_same_regular_smooth_tests
    S γ hsm).2.2.2.2.2 q l
  change ((1 / 2 : ℝ) • (γ q + hodge γ q)) (v l) =
    (γ q (v l) + ε q * γ q (v (ASDGeometry.complementaryPair l))) / 2 at hrow
  rw [hpull, hproj q, hrow, hread, hread]
  change (2 * r l + ε q * (2 * r (ASDGeometry.complementaryPair l))) / 2 =
    r l + ε q * r (ASDGeometry.complementaryPair l)
  ring

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let frame := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![frame q (ASDGeometry.pairFirst i),
      frame q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![frame q i.1,frame q i.2.1,frame q i.2.2]) : V₃);
  let Core := {β : Forms //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (frame (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ x ∈ c.target, ∃ L : Model 4 ≃L[ℝ] Model 4,
      (∀ i, L (b i) = F x i) ∧
      (∀ i j, (L.symm (b j)).ofLp i = (mat (F x))⁻¹ i j) ∧
      ∀ r : Fin 6 → ℝ, ∃ β : Core,
        let B := ((β.val (c.symm x)).compContinuousLinearMap (E x)).compContinuousLinearMap
          L.toContinuousLinearMap;
        ∀ l : Fin 6, B ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] =
          r l + ε (c.symm x) * r (ASDGeometry.complementaryPair l) := the_same_three_physical_core_forms_are_normalized_at_the_chart_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameThreePhysicalCoreFormsAreNormalizedAtTheChartCenter
