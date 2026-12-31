import KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRegularPairSatisfiesOneSignedExteriorMoment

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameWeakPhysicalTestsUseOnlySmoothLocalColumns

universe u

theorem the_same_weak_physical_tests_use_only_smooth_local_columns :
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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let u : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (u i)];
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        K ⊆ c.target ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
            let dψ := fun w : Model 4 =>
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
            ∀ β : Core,
              let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
                fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
              let C := fun (w : Model 4) (i j : Fin 4) =>
                (if j = a i then B w ![b (d i),b (u i)] else 0) -
                (if j = d i then B w ![b (a i),b (u i)] else 0) +
                (if j = u i then B w ![b (a i),b (d i)] else 0);
              let L := fun (w : Model 4) (i : Fin 4) => W (extDeriv B w) b i;
              let Q := fun (w : Model 4) (i : Fin 4) =>
                ψ w * L w i + ∑ j : Fin 4, fderiv ℝ ψ w (b j) * C w i j;
              ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
                let f' := fun w : Model 4 => f (c.symm w);
                let y' := fun w : Model 4 => y (c.symm w);
                let Y := fun (w : Model 4) (i : Fin 4) =>
                  ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
                MemLp f' 2 (volume.restrict K) ∧ MemLp y' 2 (volume.restrict K) ∧
                ContDiffOn ℝ ∞ B c.target ∧
                (∀ i j, ContDiffOn ℝ ∞ (fun w => C w i j) c.target) ∧
                (∀ i, ContDiffOn ℝ ∞ (fun w => L w i) c.target) ∧
                Integrable (fun w => ρ w * ⟪y' w, dψ w⟫_ℝ) (volume.restrict K) ∧
                Integrable (fun w => s * (∑ i : Fin 4, Y w i * Q w i))
                  (volume.restrict K) ∧
                Integrable (fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ)
                  (volume.restrict K) ∧
                (∫ w in K, ρ w * ⟪y' w, dψ w⟫_ℝ) = 0 ∧
                (∫ w in K, s * (∑ i : Fin 4, Y w i * Q w i)) =
                  -(∫ w in K, ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hwindows⟩ :=
    OriginalTheActualRegularPairSatisfiesOneSignedExteriorMoment.the_actual_regular_pair_satisfies_one_signed_exterior_moment
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j F mat ρ b a d u W E z hz
  obtain ⟨r, hr, hK, s, hs, hmoment⟩ := hwindows p z hz
  refine ⟨r, hr, ?_⟩
  intro K
  refine ⟨hK, s, hs, ?_⟩
  intro ψ hd hc hsupp dψ β B C L Q f y hy htest f' y' Y
  obtain ⟨hf, hY, hB, hiD, hiR, hiT, heD, heR⟩ :=
    hmoment ψ hd hc hsupp β f y hy htest
  have hopen : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) p
  obtain ⟨hC, hL, hsplit⟩ :=
    OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns.the_cyclic_chart_test_separates_its_principal_and_zeroth_columns
      c.target hopen B hB
  let R := fun w => extDeriv (fun t => ψ t • B t) w
  have hmeas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have heq : (fun w => s * (∑ i : Fin 4, Y w i * W (R w) b i)) =ᵐ[volume.restrict K]
      (fun w => s * (∑ i : Fin 4, Y w i * Q w i)) := by
    filter_upwards [ae_restrict_mem (μ := volume) hmeas] with w hw
    apply congrArg (s * ·)
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (Y w i * ·) (hsplit ψ hd w (hK hw) i)
  exact ⟨hf, hY, hB, hC, hL, hiD, hiR.congr heq, hiT, heD,
    (integral_congr_ae heq.symm).trans heR⟩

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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let u : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (u i)];
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        K ⊆ c.target ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
            let dψ := fun w : Model 4 =>
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
            ∀ β : Core,
              let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
                fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
              let C := fun (w : Model 4) (i j : Fin 4) =>
                (if j = a i then B w ![b (d i),b (u i)] else 0) -
                (if j = d i then B w ![b (a i),b (u i)] else 0) +
                (if j = u i then B w ![b (a i),b (d i)] else 0);
              let L := fun (w : Model 4) (i : Fin 4) => W (extDeriv B w) b i;
              let Q := fun (w : Model 4) (i : Fin 4) =>
                ψ w * L w i + ∑ j : Fin 4, fderiv ℝ ψ w (b j) * C w i j;
              ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
                let f' := fun w : Model 4 => f (c.symm w);
                let y' := fun w : Model 4 => y (c.symm w);
                let Y := fun (w : Model 4) (i : Fin 4) =>
                  ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
                MemLp f' 2 (volume.restrict K) ∧ MemLp y' 2 (volume.restrict K) ∧
                ContDiffOn ℝ ∞ B c.target ∧
                (∀ i j, ContDiffOn ℝ ∞ (fun w => C w i j) c.target) ∧
                (∀ i, ContDiffOn ℝ ∞ (fun w => L w i) c.target) ∧
                Integrable (fun w => ρ w * ⟪y' w, dψ w⟫_ℝ) (volume.restrict K) ∧
                Integrable (fun w => s * (∑ i : Fin 4, Y w i * Q w i))
                  (volume.restrict K) ∧
                Integrable (fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ)
                  (volume.restrict K) ∧
                (∫ w in K, ρ w * ⟪y' w, dψ w⟫_ℝ) = 0 ∧
                (∫ w in K, s * (∑ i : Fin 4, Y w i * Q w i)) =
                  -(∫ w in K, ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ) := the_same_weak_physical_tests_use_only_smooth_local_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameWeakPhysicalTestsUseOnlySmoothLocalColumns
