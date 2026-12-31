import KnotHolonomy.ProofExecution20261113.OriginalOneFixedCenterTransportsTheTwoWeakScalarMomentsWithTheirSigns
import KnotHolonomy.ProofExecution20261113.OriginalTheSameWeakPhysicalTestsUseOnlySmoothLocalColumns
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalASelectedPhysicalProbeHasItsTwoFrozenIntegralEquations

universe u

theorem a_selected_physical_probe_has_its_two_frozen_integral_equations :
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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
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
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let _b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let u : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (u i)];
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall x r;
        K ⊆ c.target ∧ ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          ∀ (β : Core) (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
            let f' := fun w : Model 4 => f (c.symm w);
            let y' := fun w : Model 4 => y (c.symm w);
            let Gm := ASDGeometry.chartMetricGram G g p;
            let ν := volume.restrict K;
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let H := fun (w : Model 4) (i j : Fin 4) =>
              |D.det| * ρ w * (D⁻¹ * (Gm w)⁻¹ * (D⁻¹)ᵀ) j i;
            let Q := fun (v : Fin 4 → Model 4) (w : Model 4) (i : Fin 4) =>
              ψ w * W (extDeriv B w) v i +
                ∑ j : Fin 4, fderiv ℝ ψ w (v j) *
                  ((if j = a i then B w ![v (d i),v (u i)] else 0) -
                   (if j = d i then B w ![v (a i),v (u i)] else 0) +
                   (if j = u i then B w ![v (a i),v (d i)] else 0));
            let J' := fun w => ∑ i : Fin 4, Z w i *
              (∑ j : Fin 4, H w i j * fderiv ℝ ψ w (F x j));
            let T' := fun w => s₀ * (∑ i : Fin 4, Z w i * Q (F x) w i);
            let m := fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ;
            MemLp f' 2 ν ∧ MemLp y' 2 ν ∧ ContDiffOn ℝ ∞ B c.target ∧
            Integrable m ν ∧ Integrable J' ν ∧ (∫ w, J' w ∂ν) = 0 ∧ Integrable T' ν ∧
            (∫ w, T' w ∂ν) = -(s₀ * s₁ * D.det) * (∫ w, m w ∂ν) := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A _Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hwindows⟩ :=
    OriginalTheSameWeakPhysicalTestsUseOnlySmoothLocalColumns.the_same_weak_physical_tests_use_only_smooth_local_columns
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j F mat ρ _b a d u W E x hx
  obtain ⟨r, hr, hK, s₁, hs₁, hmoment⟩ := hwindows p x hx
  refine ⟨r, hr, ?_⟩
  intro K
  refine ⟨hK, s₁, hs₁, ?_⟩
  intro ψ hd hc hsupp β f y hy htest s₀ D B f' y' Gm νK Y Z H Q J' T' m
  obtain ⟨hf, hy', hB, _, _, hiJ, hiT, him, hz, he⟩ :=
    hmoment ψ hd hc hsupp β f y hy htest
  have hopen : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) p
  have hmeas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  -- Each auxiliary ball is used at its own center only.
  have hmetric (w : Model 4) (hw : w ∈ c.target) :
      (mat (F w))ᵀ * Gm w * mat (F w) = 1 ∧
        |(mat (F w)).det| * ρ w = 1 := by
    obtain ⟨t, ht, _, s, hs, hlocal⟩ :=
      OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
        S hS hFrames p w hw
    have hcenter : w ∈ Metric.closedBall w t := Metric.mem_closedBall_self ht.le
    obtain ⟨hρ, hsign, hGram, _⟩ := hlocal w hcenter
    refine ⟨hGram, ?_⟩
    have hε : |ε (c.symm w)| = 1 := by
      dsimp only [ε]
      split <;> simp
    have hsabs : |s| = 1 := by
      rcases hs with hs | hs <;> simp [hs]
    calc
      |(mat (F w)).det| * ρ w =
          |ε (c.symm w) * ρ w * (mat (F w)).det| := by
        rw [abs_mul, abs_mul, hε, abs_of_pos hρ, one_mul, mul_comm]
      _ = 1 := (congrArg (fun t : ℝ => |t|) hsign).trans hsabs
  obtain ⟨hGram, hvol⟩ := hmetric x hx
  have hframe (w : Model 4) (hw : w ∈ K) :
      (mat (F w))ᵀ * Gm w * mat (F w) = 1 :=
    (hmetric w (hK hw)).1
  obtain ⟨_, hiJ', hz', hiT', he'⟩ :=
    OriginalOneFixedCenterTransportsTheTwoWeakScalarMomentsWithTheirSigns.one_fixed_center_transports_the_two_weak_scalar_moments_with_their_signs
      (F x) (Gm x) (ρ x) hGram hvol c.target hopen K hK B ψ hB hd
      ρ Gm F y' hframe s₀ s₁ m hs₁ hmeas hiJ hz hiT him he
  exact ⟨hf, hy', hB, him, hiJ', hz', hiT', he'⟩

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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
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
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let _b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let u : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (u i)];
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall x r;
        K ⊆ c.target ∧ ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          ∀ (β : Core) (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
            let f' := fun w : Model 4 => f (c.symm w);
            let y' := fun w : Model 4 => y (c.symm w);
            let Gm := ASDGeometry.chartMetricGram G g p;
            let ν := volume.restrict K;
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let H := fun (w : Model 4) (i j : Fin 4) =>
              |D.det| * ρ w * (D⁻¹ * (Gm w)⁻¹ * (D⁻¹)ᵀ) j i;
            let Q := fun (v : Fin 4 → Model 4) (w : Model 4) (i : Fin 4) =>
              ψ w * W (extDeriv B w) v i +
                ∑ j : Fin 4, fderiv ℝ ψ w (v j) *
                  ((if j = a i then B w ![v (d i),v (u i)] else 0) -
                   (if j = d i then B w ![v (a i),v (u i)] else 0) +
                   (if j = u i then B w ![v (a i),v (d i)] else 0));
            let J' := fun w => ∑ i : Fin 4, Z w i *
              (∑ j : Fin 4, H w i j * fderiv ℝ ψ w (F x j));
            let T' := fun w => s₀ * (∑ i : Fin 4, Z w i * Q (F x) w i);
            let m := fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ;
            MemLp f' 2 ν ∧ MemLp y' 2 ν ∧ ContDiffOn ℝ ∞ B c.target ∧
            Integrable m ν ∧ Integrable J' ν ∧ (∫ w, J' w ∂ν) = 0 ∧ Integrable T' ν ∧
            (∫ w, T' w ∂ν) = -(s₀ * s₁ * D.det) * (∫ w, m w ∂ν) := a_selected_physical_probe_has_its_two_frozen_integral_equations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASelectedPhysicalProbeHasItsTwoFrozenIntegralEquations
