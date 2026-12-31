import KnotHolonomy.ProofExecution20261113.OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTestsGiveTheExactSelfDualDistributionalCorrection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations

universe u

-- Keep a common conjunction prefix intact when only the final assertion
-- changes. The six fields are propositions, not dependent witnesses.
private theorem keep_six {A B C D E F P Q : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ P)
    (finishProof : A → B → C → D → E → F → P → Q) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ Q := by
  obtain ⟨a, b, c, d, e, f, p⟩ := h
  exact ⟨a, b, c, d, e, f, finishProof a b c d e f p⟩

-- Identify only the two L² values needed at a given argument. In particular,
-- no substitution through the whole graph or the chart predicate is needed.
set_option maxHeartbeats 500000 in
private theorem same_coordinates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (v w : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) (r : Ω → Fin n → ℝ)
    (hv : ∀ᵐ q ∂μ, ∀ i, v q i = r q i)
    (hw : ∀ᵐ q ∂μ, ∀ i, w q i = r q i) :
    v = w := by
  apply Lp.ext
  filter_upwards [hv, hw] with q hq hq'
  apply PiLp.ext
  intro i
  exact (hq i).trans (hq' i).symm

-- The second coordinate in the graph is the negative of the projection.
-- Pair it first inside the fixed space, then in the ambient Hilbert space.
set_option maxHeartbeats 500000 in
private theorem signed_graph_pairing
    {H W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f z v : H) (p w : W) (r : ℝ)
    (hgraph : r = ⟪-p, w⟫_ℝ)
    (hpair : ⟪p, w⟫_ℝ = ⟪f, v⟫_ℝ) (hval : v = z) :
    r = -⟪f, z⟫_ℝ := by
  rw [hgraph, inner_neg_left, hpair, hval]

private theorem difference_estimate
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : H →L[ℝ] V) (c : ℝ)
    (h : ∀ f, ‖T f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) (f g : H) :
    ‖T f - T g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / c := by
  rw [← map_sub]
  exact h (f - g)

-- No topology on the test index D is required for passage to the limit.
set_option maxHeartbeats 800000 in
private theorem compatible_limit
    {D H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Submodule ℝ H) (Compatible : H → Prop)
    (hmem : ∀ f, f ∈ Kᗮ ↔ Compatible f) (correct : H →L[ℝ] V)
    (δ : D → V) (Z : D → H)
    (heqn : ∀ f, Compatible f → ∀ a, ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ)
    (s : ℕ → H) (f : H) (hs : ∀ n, Compatible (s n)) (ht : Tendsto s atTop (𝓝 f)) :
    Compatible f ∧ Tendsto (fun n => correct (s n)) atTop (𝓝 (correct f)) ∧
      ∀ a, Tendsto (fun n => ⟪correct (s n), δ a⟫_ℝ) atTop (𝓝 (-⟪f, Z a⟫_ℝ)) := by
  have he : ∀ᶠ n in atTop, s n ∈ (Kᗮ : Set H) :=
    Eventually.of_forall fun n => (hmem _).mpr (hs n)
  have hf := (hmem f).mp (K.isClosed_orthogonal.mem_of_tendsto ht he)
  have hc : Tendsto (fun n => correct (s n)) atTop (𝓝 (correct f)) :=
    (correct.continuous.tendsto f).comp ht
  refine ⟨hf, hc, ?_⟩
  intro a
  rw [← heqn f hf a]
  exact hc.inner (𝕜 := ℝ) tendsto_const_nhds

/-- One bounded minimum correction works on the entire compatible subspace.
Each physical probe is common to all compatible sources, including strong
limits. Only the signed self-dual readings allow the projection to be dropped. -/
theorem one_minimum_correction_satisfies_all_the_physical_chart_equations :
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  let ZeroTrace := fun a : X => ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A a q (j,j,i)) = 0;
  let Compatible := fun f : H₂ => ∀ a : X, ZeroTrace a → ⟪f, Z a⟫_ℝ = 0;
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
      star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
    CompleteSpace X ∧ CompleteSpace Self ∧
    ∃ (Jplus : X →L[ℝ] Self) (δ : X →L[ℝ] H₁) (Pplus : H₂ →L[ℝ] Self)
        (Gplus : Submodule ℝ (WithLp 2 (H₁ × Self)))
        (J : X →L[ℝ] H₂) (proj : X →L[ℝ] X) (c : ℝ)
        (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
      (∀ a : X, (Jplus a).val = Z a) ∧ DenseRange Jplus ∧
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f : H₂, f ∈ Self ↔ star f = f) ∧
      (∀ f : H₂, (1 / 2 : ℝ) • (f + star f) ∈ Self) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧
      (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) ∧
      (∀ (y : H₁) (w : Self), WithLp.toLp 2 (y, w) ∈ Gplus ↔
        ∀ a : X, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ) ∧
      IsClosed (Gplus : Set (WithLp 2 (H₁ × Self))) ∧
      Function.Injective (fun z : Gplus => z.val.fst) ∧
      CompleteSpace Gplus ∧
      (∀ a : X, J a = Z a) ∧ (∀ a, J a = (Jplus a).val) ∧
      (∀ a : X, δ a = 0 ↔ ZeroTrace a) ∧
      FiniteDimensional ℝ δ.ker ∧ IsClosed (δ.range : Set H₁) ∧
      FiniteDimensional ℝ (δ.ker.map J.toLinearMap) ∧
      (∀ f, f ∈ (δ.ker.map J.toLinearMap)ᗮ ↔ Compatible f) ∧
      (∀ a, δ (proj a) = 0) ∧ (∀ a, proj a = a ↔ δ a = 0) ∧
      (∀ a k, δ k = 0 → ⟪a - proj a, k⟫_ℝ = 0) ∧
      0 < c ∧ (∀ a, c * ‖a - proj a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
      (∀ f, proj (solve f) = 0) ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J (a - proj a)⟫_ℝ) ∧
      correct = -(δ.comp solve) ∧ (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) ∧
      (∀ (f : H₂) (y : H₁) (β : Core),
        Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
        Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
      (∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ∧
      (∀ f, (∃ y, Tests f y) ↔ Compatible f) ∧
      (∀ f, (∃ y : H₁, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ↔ Compatible f) ∧
      (∀ f : Self, ∀ y, Tests f.val y ↔ WithLp.toLp 2 (y, -f) ∈ Gplus) ∧
      (∀ f : Self, Compatible f.val →
        WithLp.toLp 2 (correct f.val, -f) ∈ Gplus) ∧
      let pair := fun f => (WithLp.toLp 2 (correct f, -Pplus f) : WithLp 2 (H₁ × Self));
      (∀ f, pair f ∈ Gplus ↔ Compatible f) ∧
      (∀ f, ‖pair f‖ ^ 2 = ‖correct f‖ ^ 2 + ‖Pplus f‖ ^ 2) ∧
      (∀ f, ‖pair f‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f‖ ^ 2) ∧
      (∀ f g, pair f - pair g = pair (f - g)) ∧
      (∀ f g, ‖pair f - pair g‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f - g‖ ^ 2) ∧
      (∀ f g, Compatible f → Compatible g → pair f - pair g ∈ Gplus) ∧
      (∀ f g, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / c) ∧
      (∀ f, Compatible f →
        (∀ a : X, ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ) ∧
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ y, Tests f y →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
        (∀ y, (WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
        ∃! y, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ∧
      (∀ (s : ℕ → H₂) (f : H₂), (∀ n, Compatible (s n)) →
        Tendsto s atTop (𝓝 f) →
        Compatible f ∧ Tendsto (fun n => correct (s n)) atTop (𝓝 (correct f)) ∧
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ a : X, Tendsto (fun n => ⟪correct (s n), δ a⟫_ℝ) atTop (𝓝 (-⟪f, Z a⟫_ℝ)))) ∧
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
          Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
          IsCompact C ∧ C ⊆ chart.source ∧
          MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
          ∀ f : H₂, Compatible f →
            Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪(Pplus f).val q, readZero γ q⟫_ℝ) μ ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(Pplus f).val q, readZero γ q⟫_ℝ ∂μ) ∧
            ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
              (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ)) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests ZeroTrace Compatible
  obtain ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, proj, c, solve, correct, data⟩ :=
    OriginalPhysicalTestsGiveTheExactSelfDualDistributionalCorrection.physical_tests_give_the_exact_self_dual_distributional_correction
      S hS hFrames
  refine ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, proj, c, solve, correct, ?_⟩
  -- Preserve the parent fields in order, exposing only the readings and
  -- estimates used below. The projection and solution maps remain fixed.
  refine keep_six data ?_
  intro hJplus _ htrace hval _ _ h₁
  refine keep_six h₁ ?_
  intro _ _ _ hpair hmem _ h₂
  refine keep_six h₂ ?_
  intro _ _ _ _ _ _ h₃
  refine keep_six h₃ ?_
  intro _ _ hCompat _ _ _ h₄
  refine keep_six h₄ ?_
  intro _ _ _ _ _ _ h₅
  refine keep_six h₅ ?_
  intro hCbound _ _ _ _ _ h₆
  refine ⟨h₆.1, ?_⟩
  refine keep_six h₆.2 ?_
  intro _ _ _ _ _ _ hFinal
  let Self : Submodule ℝ H₂ :=
    LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id)
  have heqn (f : H₂) (hf : Compatible f) (a : X) :
      ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ :=
    signed_graph_pairing (H := H₂) (W := Self)
      f (Z a) (Jplus a).val (Pplus f) (Jplus a) ⟪correct f, δ a⟫_ℝ
      ((hmem (correct f) (-Pplus f)).mp (hFinal f hf).2.1 a)
      (hpair f (Jplus a)) (hJplus a)
  refine ⟨difference_estimate (H := H₂) (V := H₁) correct c hCbound,
    fun f hf => ⟨heqn f hf, hFinal f hf⟩, ?_, ?_⟩
  · intro s f hs ht
    obtain ⟨hf, hlim, hlimPair⟩ :=
      compatible_limit (D := X) (H := H₂) (V := H₁)
        (δ.ker.map J.toLinearMap) Compatible hCompat correct (fun a => δ a) Z heqn s f hs ht
    exact ⟨hf, hlim, (hFinal f hf).1, (hFinal f hf).2.1, hlimPair⟩
  · obtain ⟨star₀, _, hstar₀, δ₀, htrace₀, hprobes⟩ :=
      OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection.every_actual_regular_chart_probe_tests_the_self_dual_correction
        S hS hFrames
    intro p a chart ha hs ht j C
    obtain ⟨γ, β, x, hγzero, hγsmooth, hγpull, hγchart, hproject, hβzero, hx,
      hZ, hread, hcpt, hsub, hγ, hγone, htests⟩ := hprobes p a ha hs ht
    have hδx : δ x = δ₀ x :=
      same_coordinates (μ := μ) (n := 4) (δ x) (δ₀ x)
        (fun q i => -(∑ j : Fin 4, A x q (j,j,i))) (htrace x) (htrace₀ x)
    have hread' : (fun q : P => δ x q) =ᵐ[μ] traceRead β := by
      rw [hδx]
      exact hread
    refine ⟨γ, β, x, hγzero, hγsmooth, hγpull, hγchart, hproject, hβzero, hx,
      hZ, hread', hcpt, hsub, hγ, hγone, ?_⟩
    intro f hf
    have hsigned : star f = star₀ f :=
      same_coordinates (μ := μ) (n := 6) (star f) (star₀ f)
        (fun q i => ε q * f q (ASDGeometry.complementaryPair i)) (hstar f) (hstar₀ f)
    have havg : (Pplus f).val = (1 / 2 : ℝ) • (f + star₀ f) :=
      (hval f).trans (congrArg (fun z : H₂ => (1 / 2 : ℝ) • (f + z)) hsigned)
    rw [havg]
    exact htests f (correct f) (hFinal f hf).1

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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  let ZeroTrace := fun a : X => ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A a q (j,j,i)) = 0;
  let Compatible := fun f : H₂ => ∀ a : X, ZeroTrace a → ⟪f, Z a⟫_ℝ = 0;
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
      star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
    CompleteSpace X ∧ CompleteSpace Self ∧
    ∃ (Jplus : X →L[ℝ] Self) (δ : X →L[ℝ] H₁) (Pplus : H₂ →L[ℝ] Self)
        (Gplus : Submodule ℝ (WithLp 2 (H₁ × Self)))
        (J : X →L[ℝ] H₂) (proj : X →L[ℝ] X) (c : ℝ)
        (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
      (∀ a : X, (Jplus a).val = Z a) ∧ DenseRange Jplus ∧
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f : H₂, f ∈ Self ↔ star f = f) ∧
      (∀ f : H₂, (1 / 2 : ℝ) • (f + star f) ∈ Self) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧
      (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) ∧
      (∀ (y : H₁) (w : Self), WithLp.toLp 2 (y, w) ∈ Gplus ↔
        ∀ a : X, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ) ∧
      IsClosed (Gplus : Set (WithLp 2 (H₁ × Self))) ∧
      Function.Injective (fun z : Gplus => z.val.fst) ∧
      CompleteSpace Gplus ∧
      (∀ a : X, J a = Z a) ∧ (∀ a, J a = (Jplus a).val) ∧
      (∀ a : X, δ a = 0 ↔ ZeroTrace a) ∧
      FiniteDimensional ℝ δ.ker ∧ IsClosed (δ.range : Set H₁) ∧
      FiniteDimensional ℝ (δ.ker.map J.toLinearMap) ∧
      (∀ f, f ∈ (δ.ker.map J.toLinearMap)ᗮ ↔ Compatible f) ∧
      (∀ a, δ (proj a) = 0) ∧ (∀ a, proj a = a ↔ δ a = 0) ∧
      (∀ a k, δ k = 0 → ⟪a - proj a, k⟫_ℝ = 0) ∧
      0 < c ∧ (∀ a, c * ‖a - proj a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
      (∀ f, proj (solve f) = 0) ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J (a - proj a)⟫_ℝ) ∧
      correct = -(δ.comp solve) ∧ (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) ∧
      (∀ (f : H₂) (y : H₁) (β : Core),
        Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
        Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
      (∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ∧
      (∀ f, (∃ y, Tests f y) ↔ Compatible f) ∧
      (∀ f, (∃ y : H₁, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ↔ Compatible f) ∧
      (∀ f : Self, ∀ y, Tests f.val y ↔ WithLp.toLp 2 (y, -f) ∈ Gplus) ∧
      (∀ f : Self, Compatible f.val →
        WithLp.toLp 2 (correct f.val, -f) ∈ Gplus) ∧
      let pair := fun f => (WithLp.toLp 2 (correct f, -Pplus f) : WithLp 2 (H₁ × Self));
      (∀ f, pair f ∈ Gplus ↔ Compatible f) ∧
      (∀ f, ‖pair f‖ ^ 2 = ‖correct f‖ ^ 2 + ‖Pplus f‖ ^ 2) ∧
      (∀ f, ‖pair f‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f‖ ^ 2) ∧
      (∀ f g, pair f - pair g = pair (f - g)) ∧
      (∀ f g, ‖pair f - pair g‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f - g‖ ^ 2) ∧
      (∀ f g, Compatible f → Compatible g → pair f - pair g ∈ Gplus) ∧
      (∀ f g, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / c) ∧
      (∀ f, Compatible f →
        (∀ a : X, ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ) ∧
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ y, Tests f y →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
        (∀ y, (WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
        ∃! y, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ∧
      (∀ (s : ℕ → H₂) (f : H₂), (∀ n, Compatible (s n)) →
        Tendsto s atTop (𝓝 f) →
        Compatible f ∧ Tendsto (fun n => correct (s n)) atTop (𝓝 (correct f)) ∧
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ a : X, Tendsto (fun n => ⟪correct (s n), δ a⟫_ℝ) atTop (𝓝 (-⟪f, Z a⟫_ℝ)))) ∧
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
          Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
          IsCompact C ∧ C ⊆ chart.source ∧
          MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
          ∀ f : H₂, Compatible f →
            Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪(Pplus f).val q, readZero γ q⟫_ℝ) μ ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(Pplus f).val q, readZero γ q⟫_ℝ ∂μ) ∧
            ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
              (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ)) := one_minimum_correction_satisfies_all_the_physical_chart_equations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations
