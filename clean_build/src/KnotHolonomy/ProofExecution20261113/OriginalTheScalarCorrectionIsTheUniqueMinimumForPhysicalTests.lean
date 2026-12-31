import KnotHolonomy.ProofExecution20261113.OriginalBothNativeEndsGiveTheUnconditionalScalarCorrection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarCorrectionIsTheUniqueMinimumForPhysicalTests

universe u

private theorem pair_with_ae_test
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (y v : Lp V 2 μ) (test : P → V)
    (heq : (fun q => v q) =ᵐ[μ] test) :
    Integrable (fun q => ⟪y q, test q⟫_ℝ) μ ∧
    (∫ q, ⟪y q, test q⟫_ℝ ∂μ) = ⟪y, v⟫_ℝ := by
  have hp : (fun q => ⟪y q, v q⟫_ℝ) =ᵐ[μ] fun q => ⟪y q, test q⟫_ℝ := by
    filter_upwards [heq] with q h
    exact congrArg (fun z => ⟪y q, z⟫_ℝ) h
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) y v).congr hp, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hp.symm

private theorem affine_space_of_tests
    {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (δ : X → V) (c : V) (rhs : X → ℝ)
    (hc : ∀ a, ⟪c, δ a⟫_ℝ = rhs a) (y : V) :
    (∀ a, ⟪y, δ a⟫_ℝ = rhs a) ↔
      ∃ y₀ : V, y = c + y₀ ∧ ∀ a, ⟪y₀, δ a⟫_ℝ = 0 := by
  constructor
  · intro hy
    refine ⟨y - c, ?_, ?_⟩
    · rw [add_comm, sub_add_cancel]
    · intro a
      rw [inner_sub_left, hy a, hc a, sub_self]
  · rintro ⟨y₀, rfl, h⟩ a
    rw [inner_add_left, hc a, h a, add_zero]

private theorem square_minimizer_of_decomposition
    {V : Type*} [NormedAddCommGroup V]
    (test : V → Prop) (c : V) (hc : test c)
    (hmin : ∀ y, test y →
      ‖y‖ ^ 2 = ‖c‖ ^ 2 + ‖y - c‖ ^ 2 ∧
      ‖c‖ ≤ ‖y‖ ∧ (‖y‖ = ‖c‖ ↔ y = c)) :
    (∀ y, test y →
      ‖y‖ ^ 2 = ‖c‖ ^ 2 + ‖y - c‖ ^ 2 ∧
      ‖c‖ ^ 2 ≤ ‖y‖ ^ 2 ∧ (‖y‖ ^ 2 = ‖c‖ ^ 2 ↔ y = c) ∧
      ‖c‖ ≤ ‖y‖ ∧ (‖y‖ = ‖c‖ ↔ y = c)) ∧
    (∀ y, (test y ∧ ∀ z, test z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = c) ∧
    ∃! y, test y ∧ ∀ z, test z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have bound (y : V) (hy : test y) : ‖c‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin y hy).2.1 2
  have eq (y : V) (hy : test y) : ‖y‖ ^ 2 = ‖c‖ ^ 2 ↔ y = c := by
    constructor
    · intro he
      have hzero : ‖y - c‖ ^ 2 = 0 := by
        exact add_left_cancel ((hmin y hy).1.symm.trans (he.trans (add_zero _).symm))
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    · rintro rfl
      rfl
  have unique (y : V) :
      (test y ∧ ∀ z, test z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = c := by
    constructor
    · rintro ⟨hy, hb⟩
      exact (eq y hy).mp (le_antisymm (hb c hc) (bound y hy))
    · rintro rfl
      exact ⟨hc, bound⟩
  exact ⟨fun y hy => ⟨(hmin y hy).1, bound y hy, eq y hy, (hmin y hy).2⟩,
    unique, c, ⟨hc, bound⟩, fun y hy => (unique y).mp hy⟩

theorem the_scalar_correction_is_the_unique_minimum_for_physical_tests :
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
  ((∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) →
    Z a = 0) ↔
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁) (κ : ℝ)
      (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, J a = Z a) ∧ ‖J‖ ≤ 1 ∧
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
    Injective δ ∧ IsClosed (Set.range δ) ∧
    0 < κ ∧ (∀ a : X, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    (∀ a : X, κ * ‖A a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    ‖solve‖ ≤ ‖J‖ / κ ∧ correct = -(δ.comp solve) ∧
    ‖correct‖ ≤ ‖δ‖ * (‖J‖ / κ) ∧
    (∀ f g : H₂, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) ∧
    (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
    (∀ f a, ⟪correct f, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ β : Core, ∃ a : X, a.val = graph β ∧
      ((fun q : P => Z a q) =ᵐ[μ] readZero β.val) ∧
      ((fun q : P => δ a q) =ᵐ[μ] traceRead β)) ∧
    (∀ β : Core, MemLp (traceRead β) 2 μ) ∧
    (∀ (f : H₂) (y : H₁) (β : Core),
      Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
    (∀ (f : H₂) (β : Core),
      Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
      (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ)) ∧
    (∀ f, correct f ∈ Set.range δ ∧ Tests f (correct f) ∧
      ‖correct f‖ ^ 2 = ⟪f, Z (solve f)⟫_ℝ ∧ ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
    (∀ f y, Tests f y ↔ ∀ a : X, ⟪y, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ f y, Tests f y ↔
      ∃ y₀ : H₁, y = correct f + y₀ ∧ ∀ a : X, ⟪y₀, δ a⟫_ℝ = 0) ∧
    (∀ f y, y ∈ Set.range δ → (Tests f y ↔ y = correct f)) ∧
    (∀ f y, Tests f y →
      ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
      ‖correct f‖ ^ 2 ≤ ‖y‖ ^ 2 ∧
      (‖y‖ ^ 2 = ‖correct f‖ ^ 2 ↔ y = correct f) ∧
      ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
    ∀ f, ∃! y, Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames
  refine Iff.intro ?_ ?_
  swap
  · intro hResult a ha
    obtain ⟨J, δ, _, _, correct, hJ, _, hTrace, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hValid, hFull, _⟩ := hResult
    have hd : δ a = 0 := by
      apply Lp.ext
      filter_upwards [hTrace a, ha, Lp.coeFn_zero V₁ 2 μ] with q hq hz hzero
      change (0 : H₁) q = 0 at hzero
      apply PiLp.ext
      intro i
      rw [hq i, hz i, neg_zero, hzero, PiLp.zero_apply]
    have htest := (hValid (Z a)).2.1
    have he := (hFull (Z a) (correct (Z a))).mp htest a
    rw [hd, inner_zero_right, hJ a, real_inner_self_eq_norm_sq] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp he.symm))
  intro ht traceRead Tests
  obtain ⟨_, _, J, _, _, _, _, _, δ, hJ, hJbound, _,
    _, _, _, _, _, _, _, _, _, _, _, hTrace, _, _, _, _, _,
    hInj, _, _, _, _, _, _, _, _, hComplete,
    _, _, _, _, _, _, _, _, κ, solve, correct, hk, hCoercive, _, _, hJet,
    hEnergy, hBound, hStable, hClosed, _, hSolve, hCorrect, hNorm, hNormal, _,
    hWeak, hUnique, hImage, _, _, _, hMin⟩ :=
    OriginalBothNativeEndsGiveTheUnconditionalScalarCorrection.both_native_ends_give_the_unconditional_scalar_correction
      S hS hFrames ht
  have corePoint (β : Core) : ∃ a : X, a.val = graph β := by
    refine ⟨⟨graph β, ?_⟩, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨β, rfl⟩)
  have reads (β : Core) (a : X) (ha : a.val = graph β) :
      ((fun q : P => Z a q) =ᵐ[μ] readZero β.val) ∧
      ((fun q : P => δ a q) =ᵐ[μ] traceRead β) := by
    have hz : Z a = β.property.2.2.2.2.1.toLp (readZero β.val) := by
      exact congrArg (fun z : WithLp 2 (H₂ × H₃) => (WithLp.ofLp z).1) ha
    have hone : A a = β.property.2.2.2.2.2.toLp (readOne β.val) := by
      exact congrArg (fun z : WithLp 2 (H₂ × H₃) => (WithLp.ofLp z).2) ha
    have hA : (fun q : P => A a q) =ᵐ[μ] readOne β.val := by
      rw [hone]
      exact β.property.2.2.2.2.2.coeFn_toLp
    constructor
    · rw [hz]
      exact β.property.2.2.2.2.1.coeFn_toLp
    · filter_upwards [hTrace a, hA] with q hq hAq
      apply PiLp.ext
      intro i
      change δ a q i = -(∑ j : Fin 4, readOne β.val q (j,j,i))
      rw [hq i, hAq]
  have physical (β : Core) : ∃ a : X, a.val = graph β ∧
      ((fun q : P => Z a q) =ᵐ[μ] readZero β.val) ∧
      ((fun q : P => δ a q) =ᵐ[μ] traceRead β) := by
    obtain ⟨a, ha⟩ := corePoint β
    exact ⟨a, ha, reads β a ha⟩
  have integrals (f : H₂) (y : H₁) (β : Core) :
      Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ := by
    obtain ⟨a, _, hz, hd⟩ := physical β
    exact ⟨(pair_with_ae_test y (δ a) _ hd).1, (pair_with_ae_test f (Z a) _ hz).1⟩
  have pairTest (f : H₂) (y : H₁) (β : Core) (a : X) (ha : a.val = graph β) :
      ((∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ)) ↔
        ⟪y, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ := by
    obtain ⟨hz, hd⟩ := reads β a ha
    rw [(pair_with_ae_test y (δ a) _ hd).2, (pair_with_ae_test f (Z a) _ hz).2]
  have toCore (f : H₂) (y : H₁) :
      Tests f y ↔ ∀ (β : Core) (a : X), a.val = graph β →
        ⟪y, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ := by
    constructor
    · intro h β a ha
      exact (pairTest f y β a ha).mp (h β)
    · intro h β
      obtain ⟨a, ha⟩ := corePoint β
      exact (pairTest f y β a ha).mpr (h β a ha)
  have full (f : H₂) (y : H₁) :
      Tests f y ↔ ∀ a : X, ⟪y, δ a⟫_ℝ = -⟪f, J a⟫_ℝ :=
    (toCore f y).trans (hComplete f y)
  have valid (f : H₂) : Tests f (correct f) :=
    (full f _).mpr (hWeak f)
  have minimum := fun f : H₂ =>
    square_minimizer_of_decomposition (Tests f) (correct f) (valid f)
      (fun y hy => hMin f y ((toCore f y).mp hy))
  refine ⟨J, δ, κ, solve, correct, hJ, hJbound, hTrace, hInj, hClosed, hk,
    hCoercive, hJet, hSolve, hCorrect, hNorm, hStable, hNormal, hWeak,
    physical, ?_, integrals, ?_, ?_, full, ?_, ?_, fun f => (minimum f).1,
    fun f => (minimum f).2.1, fun f => (minimum f).2.2⟩
  · intro β
    obtain ⟨a, _, _, hd⟩ := physical β
    exact (Lp.memLp (δ a)).ae_eq hd
  · intro f β
    obtain ⟨hl, hr⟩ := integrals f (correct f) β
    exact ⟨hl, hr, valid f β⟩
  · intro f
    exact ⟨hImage f, valid f, hEnergy f, hBound f⟩
  · intro f y
    exact (full f y).trans
      (affine_space_of_tests δ (correct f) (fun a => -⟪f, J a⟫_ℝ) (hWeak f) y)
  · intro f y hy
    exact (full f y).trans (hUnique f y hy)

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
  ((∀ a : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A a q (k,k,i)) = 0) →
    Z a = 0) ↔
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁) (κ : ℝ)
      (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, J a = Z a) ∧ ‖J‖ ≤ 1 ∧
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
    Injective δ ∧ IsClosed (Set.range δ) ∧
    0 < κ ∧ (∀ a : X, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    (∀ a : X, κ * ‖A a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    ‖solve‖ ≤ ‖J‖ / κ ∧ correct = -(δ.comp solve) ∧
    ‖correct‖ ≤ ‖δ‖ * (‖J‖ / κ) ∧
    (∀ f g : H₂, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) ∧
    (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
    (∀ f a, ⟪correct f, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ β : Core, ∃ a : X, a.val = graph β ∧
      ((fun q : P => Z a q) =ᵐ[μ] readZero β.val) ∧
      ((fun q : P => δ a q) =ᵐ[μ] traceRead β)) ∧
    (∀ β : Core, MemLp (traceRead β) 2 μ) ∧
    (∀ (f : H₂) (y : H₁) (β : Core),
      Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
    (∀ (f : H₂) (β : Core),
      Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
      (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ)) ∧
    (∀ f, correct f ∈ Set.range δ ∧ Tests f (correct f) ∧
      ‖correct f‖ ^ 2 = ⟪f, Z (solve f)⟫_ℝ ∧ ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
    (∀ f y, Tests f y ↔ ∀ a : X, ⟪y, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ f y, Tests f y ↔
      ∃ y₀ : H₁, y = correct f + y₀ ∧ ∀ a : X, ⟪y₀, δ a⟫_ℝ = 0) ∧
    (∀ f y, y ∈ Set.range δ → (Tests f y ↔ y = correct f)) ∧
    (∀ f y, Tests f y →
      ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
      ‖correct f‖ ^ 2 ≤ ‖y‖ ^ 2 ∧
      (‖y‖ ^ 2 = ‖correct f‖ ^ 2 ↔ y = correct f) ∧
      ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
    ∀ f, ∃! y, Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) := the_scalar_correction_is_the_unique_minimum_for_physical_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarCorrectionIsTheUniqueMinimumForPhysicalTests
