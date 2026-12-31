import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsHaveTheirActualGlobalForms
import KnotHolonomy.ProofExecution20261113.OriginalScalarPhysicalHodgePreservesTheSameRegularSmoothTests
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactTestsHaveTheirActualFullAxisLifts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsEnterItsActualSelfDualGraph

universe u

def ExpectedWholeB2298 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  S.GeometryConditions → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
      (∀ x, star (star x) = x) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
      (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
        star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
      CompleteSpace X ∧ CompleteSpace Self ∧
      ∃ (CTrace : V₃ →L[ℝ] V₁) (J : X →L[ℝ] Self) (δ : X →L[ℝ] H₁),
        (∀ v i, CTrace v i = -(∑ j : Fin 4, v (j,j,i))) ∧ ‖CTrace‖ ≤ 2 ∧
        (∀ x, (J x).val = (WithLp.ofLp x.val).1) ∧
        (∀ x, (fun q : P => δ x q) =ᵐ[μ] fun q => CTrace ((WithLp.ofLp x.val).2 q)) ∧
        (∀ x : X, ‖(J x).val‖ ≤ ‖x‖) ∧ ‖δ‖ ≤ 2 ∧
        (∀ x, ‖x‖ ^ 2 = ‖(J x).val‖ ^ 2 + ‖(WithLp.ofLp x.val).2‖ ^ 2) ∧
        (∀ β : Core, ∃ x : X, x.val = graph β ∧
          (J x).val = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] fun q => CTrace (readOne β.val q) ) ∧
        ∀ (p : P) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
          let chart := extChartAt (𝓡 4) p;
          ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
          let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : P => chart x) q;
          let C := chart.symm '' tsupport a;
          ∃ (γ : F) (β : Core) (x : X),
            (∀ q : P, q ∉ C → γ q = 0) ∧
            CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
            (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
            (∀ (z : Model 4), z ∈ chart.target → ∀ (i k : Fin 4),
              γ (chart.symm z)
                ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i,
                  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
                a z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
            (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
            (∀ q : P, q ∉ C → β.val q = 0) ∧ x.val = graph β ∧
            (J x).val = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
            (fun q : P => δ x q) =ᵐ[μ] fun q => CTrace (readOne β.val q)


open KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
  (the_original_scalar_self_dual_native_graph_has_its_actual_codifferential)
open KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsHaveTheirActualGlobalForms
  (the_original_scalar_regular_chart_tests_have_their_actual_global_forms)
open KnotHolonomy.ProofExecution20261113.OriginalScalarPhysicalHodgePreservesTheSameRegularSmoothTests
  (the_same_original_scalar_physical_hodge_preserves_the_same_regular_smooth_tests)

set_option linter.style.haveILetI false in
theorem the_original_scalar_regular_chart_tests_enter_its_actual_self_dual_graph :
    ExpectedWholeB2298.{u} := by
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X hGeo hFrames
  obtain ⟨star, hInvolution, hStarRead, hPhysicalRead, hOld⟩ :=
    the_original_scalar_self_dual_native_graph_has_its_actual_codifferential S hFrames
  refine ⟨star, hInvolution, hStarRead, hPhysicalRead, ?_⟩
  intro Self
  obtain ⟨hClosedSelf, hClosedX, hCompleteX, hCompleteSelf, CTrace, J, δ, hTrace, hTraceBound,
    hJ, hδ, hJBound, hδBound, hNorm, hOldCore⟩ := hOld
  refine ⟨hClosedSelf, hClosedX, hCompleteX, hCompleteSelf, CTrace, J, δ, hTrace, hTraceBound,
    hJ, hδ, hJBound, hδBound, hNorm, hOldCore, ?_⟩
  intro p a chart ha hCompactSupport hTarget j C
  obtain ⟨γ, hC, hQ, hγOutside, hγSmooth, hγChart, hγReads⟩ :=
    the_original_scalar_regular_chart_tests_have_their_actual_global_forms S p a
      ha hCompactSupport hTarget
  let Q : Set M := Subtype.val '' C
  have hγZero (q : P) (hq : q ∉ C) : γ q = 0 := by
    apply hγOutside q
    rintro ⟨r, hr, heq⟩
    have hrq : r = q := Subtype.ext heq
    exact hq (hrq ▸ hr)
  let projected : F := fun q => (1 / 2 : ℝ) • (γ q + hodge γ q)
  obtain ⟨_, hSmooth, hFixed, keepZero, _, _⟩ :=
    the_same_original_scalar_physical_hodge_preserves_the_same_regular_smooth_tests S γ hγSmooth
  have hZero (q : P) (hq : q ∉ C) : projected q = 0 := keepZero q (hγZero q hq)
  have hOutsideQ (q : P) (hq : q.val ∉ Q) : projected q = 0 :=
    hZero q (fun h => hq ⟨q, h, rfl⟩)
  obtain ⟨_, _, _, _, _, _, hMemZero, hMemOne⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets.the_original_scalar_regular_compact_forms_have_their_actual_first_l2_jets S hGeo hFrames C projected hC hSmooth hZero
  have hLifts :
      ∀ s : Completion.Surface disk,
        let c := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν c
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν c, ∀ v : Fin 2 → Model 4,
            lift z.val v = projected (ASDAdjoint.coverPoint ν c z)
              (fun i => ASDAdjoint.coverTangent ν c z (v i))) ∧
          ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν a z)
              (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v := by
    intro s
    obtain ⟨lift, hLift, hRead, hDeck, _⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactTestsHaveTheirActualFullAxisLifts.the_original_scalar_regular_compact_tests_have_their_actual_full_axis_lifts S C projected hC hSmooth hZero s
    exact ⟨lift, hLift, hRead, hDeck⟩
  let β : Core := ⟨projected, hFixed, hSmooth, ⟨Q, hQ, hOutsideQ⟩,
    hLifts, hMemZero, hMemOne⟩
  obtain ⟨x, hx, hJx, hδx⟩ := hOldCore β
  exact ⟨γ, β, x, hγZero, hγSmooth, hγChart, hγReads, (fun _ => rfl),
    hZero, hx, hJx, hδx⟩


end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsEnterItsActualSelfDualGraph
