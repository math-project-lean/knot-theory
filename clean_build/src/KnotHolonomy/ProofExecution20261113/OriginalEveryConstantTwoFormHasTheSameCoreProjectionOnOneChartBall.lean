import KnotHolonomy.ProofExecution20261113.OriginalTheSameChartSignReadsEveryPhysicalHodgeProjection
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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryConstantTwoFormHasTheSameCoreProjectionOnOneChartBall

universe u

private theorem doubled_test (x : Model 4) {R : ℝ} (hR : 0 < R)
    (T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ Metric.closedBall x R ∧
      ∀ w ∈ Metric.closedBall x (R / 2), a w = (2 : ℝ) • T := by
  let χ : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let a := fun w => (2 * χ w) • T
  have hχ : ContDiff ℝ ∞ (χ : Model 4 → ℝ) := χ.contDiff
  have ha : ContDiff ℝ ∞ a := (contDiff_const.mul hχ).smul contDiff_const
  have hs : tsupport a ⊆ tsupport (χ : Model 4 → ℝ) := by
    apply closure_mono
    intro w hw
    change χ w ≠ 0
    intro hz
    apply hw
    change (2 * χ w) • T = 0
    rw [hz, mul_zero, zero_smul]
  have hc : HasCompactSupport a := (show IsCompact (tsupport (χ : Model 4 → ℝ)) from χ.hasCompactSupport).of_isClosed_subset (isClosed_tsupport a) hs
  refine ⟨a, ha, hc, ?_, ?_⟩
  · rw [χ.tsupport_eq] at hs
    exact hs
  · intro w hw
    change (2 * χ w) • T = _
    rw [χ.one_of_mem_closedBall hw, mul_one]

private theorem cancel_projection_factor (h t : Fin 6 → ℝ) (s : ℝ) (l : Fin 6) :
    (1 / 2 : ℝ) * (2 * t l + s * ∑ k, h k * (2 * t k)) =
      t l + s * ∑ k, h k * t k := by
  have hsum : (∑ k, h k * (2 * t k)) = 2 * ∑ k, h k * t k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  ring

theorem every_constant_two_form_has_the_same_core_projection_on_one_chart_ball :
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
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let A := ASDGeometry.chartMetricGram G g p;
    let σ := fun w => (ε (c.symm w) * ρ w) * Matrix.det (mat (F w));
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let u := ASDGeometry.pairFirst;
    let v := ASDGeometry.pairSecond;
    let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧
      (∀ w ∈ Metric.closedBall x r, σ w = σ x) ∧
      ∀ T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ∃ β : Core,
        let B := fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
        ∀ w ∈ Metric.closedBall x r, ∀ l : Fin 6,
          B w ![b (u l), b (v l)] =
            T ![b (u l), b (v l)] + σ x * ∑ k, H (A w) l k * T ![b (u k), b (v k)] := by
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ Forms ε frame Dref tensor hodge readZero readOne Core
    hFrames p c j F mat ρ b A σ E u v H x hx
  obtain ⟨hread, _, hlocal⟩ :=
    OriginalTheSameChartSignReadsEveryPhysicalHodgeProjection.the_same_chart_sign_reads_every_physical_hodge_projection
      S hFrames p
  obtain ⟨R, hR, htarget, hsign⟩ := hlocal x hx
  have hsmall : Metric.closedBall x (R / 2) ⊆ Metric.closedBall x R :=
    Metric.closedBall_subset_closedBall (half_lt_self hR).le
  refine ⟨R / 2, half_pos hR, hsmall.trans htarget, fun w hw => hsign w (hsmall hw), ?_⟩
  intro T
  obtain ⟨a, ha, hc, hs, hdouble⟩ := doubled_test x hR T
  obtain ⟨_, _, _, _, _, hprobe⟩ :=
    OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection.every_actual_regular_chart_probe_tests_the_self_dual_correction
      S hS hFrames
  obtain ⟨γ, β, _, _, _, _, hγ, hproj, _⟩ := hprobe p a ha hc (hs.trans htarget)
  refine ⟨β, ?_⟩
  intro B w hw l
  have hwc : w ∈ c.target := htarget (hsmall hw)
  obtain ⟨_, hE, hstar⟩ := hread w hwc
  let e := chartFrame p w
  let t := fun k => T ![b (u k), b (v k)]
  have hcoord (k : Fin 6) :
      γ (c.symm w) ![e (u k), e (v k)] = 2 * t k := by
    have h := hγ w hwc (u k) (v k)
    rw [hdouble w hw, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
    exact h
  have hpull :
      B w ![b (u l), b (v l)] = β.val (c.symm w) ![e (u l), e (v l)] := by
    change (β.val (c.symm w)).compContinuousLinearMap (E w) ![b (u l), b (v l)] = _
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply congrArg (β.val (c.symm w))
    funext i
    fin_cases i
    · exact hE (u l)
    · exact hE (v l)
  have hh : hodge γ (c.symm w) ![e (u l), e (v l)] =
      σ x * ∑ k, H (A w) l k * (2 * t k) := by
    have h : hodge γ (c.symm w) ![e (u l), e (v l)] =
        σ w * ∑ k, H (A w) l k * γ (c.symm w) ![e (u k), e (v k)] :=
      hstar (γ (c.symm w)) l
    have hσ : σ w = σ x := hsign w (hsmall hw)
    rw [h, hσ]
    apply congrArg (fun z : ℝ => σ x * z)
    apply Finset.sum_congr rfl
    intro k _
    rw [hcoord k]
  rw [hpull, hproj (c.symm w), ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, hcoord l, hh]
  exact cancel_projection_factor (H (A w) l) t (σ x) l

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
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let A := ASDGeometry.chartMetricGram G g p;
    let σ := fun w => (ε (c.symm w) * ρ w) * Matrix.det (mat (F w));
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    let u := ASDGeometry.pairFirst;
    let v := ASDGeometry.pairSecond;
    let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧
      (∀ w ∈ Metric.closedBall x r, σ w = σ x) ∧
      ∀ T : Model 4 [⋀^Fin 2]→L[ℝ] ℝ, ∃ β : Core,
        let B := fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
        ∀ w ∈ Metric.closedBall x r, ∀ l : Fin 6,
          B w ![b (u l), b (v l)] =
            T ![b (u l), b (v l)] + σ x * ∑ k, H (A w) l k * T ![b (u k), b (v k)] := every_constant_two_form_has_the_same_core_projection_on_one_chart_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryConstantTwoFormHasTheSameCoreProjectionOnOneChartBall
