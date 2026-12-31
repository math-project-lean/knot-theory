import KnotHolonomy.ProofExecution20261113.OriginalFourActualGradientTestsKillTheChosenChartResidual
import KnotHolonomy.ProofExecution20261113.OriginalTheSameProjectedCoreDetectsTheExactPhysicalResidualAtEveryPoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 48000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace Matrix

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenCorrectionSolvesThePhysicalSecondRowPointwise

universe u

theorem the_same_chosen_correction_solves_the_physical_second_row_pointwise :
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
  let _H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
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
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (γ : F),
    let Y := fun w : Model 4 => (α (c.symm w)).comp (E w);
    let g' := fun w : Model 4 => (γ (c.symm w)).compContinuousLinearMap (E w);
    ∀ (f : H₂) (y : H₁),
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ((fun q => f q) =ᵐ[μ] readZero γ) →
    (∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i) →
    (∀ β : Core,
      (∫ q, ⟪(WithLp.toLp 2 (fun i : Fin 4 => α q (e q i)) : V₁), traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪readZero γ q, readZero β.val q⟫_ℝ ∂μ)) →
    ∃ a : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ u v : TangentSpace (𝓡 4) p,
        a ![u,v] = fderiv ℝ Y (c p) (j p u) (j p v) -
          fderiv ℝ Y (c p) (j p v) (j p u) + γ p ![u,v]) ∧
      a + ASDGeometry.hodgeAt G g p a = 0 := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ _H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core
    hFrames traceRead p c j E α γ Y g' f y hY hg hf hy htest
  obtain ⟨A, β, hA, hproject, hzero⟩ :=
    OriginalFourActualGradientTestsKillTheChosenChartResidual.four_actual_gradient_tests_kill_the_chosen_chart_residual
      S hS hFrames p α γ f y hY hg hf hy htest
  refine ⟨A p, hA, ?_⟩
  exact OriginalTheSameProjectedCoreDetectsTheExactPhysicalResidualAtEveryPoint.the_same_projected_core_detects_the_exact_physical_residual_at_every_point
    S hS β A hproject hzero p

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
  let _H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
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
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (γ : F),
    let Y := fun w : Model 4 => (α (c.symm w)).comp (E w);
    let g' := fun w : Model 4 => (γ (c.symm w)).compContinuousLinearMap (E w);
    ∀ (f : H₂) (y : H₁),
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ((fun q => f q) =ᵐ[μ] readZero γ) →
    (∀ᵐ q ∂μ, ∀ i, α q (e q i) = y q i) →
    (∀ β : Core,
      (∫ q, ⟪(WithLp.toLp 2 (fun i : Fin 4 => α q (e q i)) : V₁), traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪readZero γ q, readZero β.val q⟫_ℝ ∂μ)) →
    ∃ a : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ u v : TangentSpace (𝓡 4) p,
        a ![u,v] = fderiv ℝ Y (c p) (j p u) (j p v) -
          fderiv ℝ Y (c p) (j p v) (j p u) + γ p ![u,v]) ∧
      a + ASDGeometry.hodgeAt G g p a = 0 := the_same_chosen_correction_solves_the_physical_second_row_pointwise.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenCorrectionSolvesThePhysicalSecondRowPointwise
