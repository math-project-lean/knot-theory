import KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualDistributionGraphIsClosedAndSingleValued
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGraphHasExactlyItsKernelCompatibleScalarCorrections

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalTestsGiveTheExactSelfDualDistributionalCorrection

universe u

private theorem signed_pairing_test
    {X : Type*} {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : X → H) (Jplus : X → W) (δ : X → V) (Pplus : H → W) (ι : W → H)
    (Tests : H → V → Prop) (D : Submodule ℝ (WithLp 2 (V × W)))
    (hJ : ∀ a, J a = ι (Jplus a))
    (hpair : ∀ f w, ⟪Pplus f, w⟫_ℝ = ⟪f, ι w⟫_ℝ)
    (hmem : ∀ y w, WithLp.toLp 2 (y, w) ∈ D ↔
      ∀ a, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ)
    (htest : ∀ f y, Tests f y ↔ ∀ a, ⟪y, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) :
    ∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ D := by
  intro f y
  rw [htest, hmem]
  apply forall_congr'
  intro a
  rw [inner_neg_left, hpair, hJ]

private theorem squared_pair_estimates
    {H V W : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : H →L[ℝ] V) (P : H →L[ℝ] W) (c : ℝ)
    (hC : ∀ f, ‖C f‖ ^ 2 ≤ ‖f‖ ^ 2 / c)
    (hP : ∀ f, ‖P f‖ ≤ ‖f‖) :
    let pair := fun f => (WithLp.toLp 2 (C f, -P f) : WithLp 2 (V × W))
    (∀ f, ‖pair f‖ ^ 2 = ‖C f‖ ^ 2 + ‖P f‖ ^ 2) ∧
    (∀ f, ‖pair f‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f‖ ^ 2) ∧
    (∀ f g, pair f - pair g = pair (f - g)) ∧
    ∀ f g, ‖pair f - pair g‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f - g‖ ^ 2 := by
  intro pair
  have hnorm (f : H) : ‖pair f‖ ^ 2 = ‖C f‖ ^ 2 + ‖P f‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖C f‖ ^ 2 + ‖-P f‖ ^ 2 = _
    rw [norm_neg]
  have hbound (f : H) : ‖pair f‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f‖ ^ 2 := by
    rw [hnorm]
    calc
      _ ≤ ‖f‖ ^ 2 / c + ‖f‖ ^ 2 :=
        add_le_add (hC f) (pow_le_pow_left₀ (norm_nonneg _) (hP f) 2)
      _ = _ := by rw [div_eq_mul_inv, add_mul, one_mul, mul_comm (‖f‖ ^ 2)]
  have hsub (f g : H) : pair f - pair g = pair (f - g) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (map_sub C f g).symm
    · change -P f - -P g = -P (f - g)
      rw [map_sub, neg_sub_neg, neg_sub]
  refine ⟨hnorm, hbound, hsub, ?_⟩
  intro f g
  rw [hsub]
  exact hbound (f - g)

private theorem least_norm_in_graph_fiber
    {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : Submodule ℝ (WithLp 2 (V × W))) (b : W)
    (T : V → Prop) (x : V) (hx : T x)
    (hmem : ∀ y, T y ↔ WithLp.toLp 2 (y, b) ∈ D)
    (hmin : ∀ y, T y → ‖x‖ ≤ ‖y‖ ∧ (‖y‖ = ‖x‖ ↔ y = x)) :
    (∀ y, (WithLp.toLp 2 (y, b) ∈ D ∧
      ∀ z, WithLp.toLp 2 (z, b) ∈ D → ‖y‖ ≤ ‖z‖) ↔ y = x) ∧
    ∃! y, WithLp.toLp 2 (y, b) ∈ D ∧
      ∀ z, WithLp.toLp 2 (z, b) ∈ D → ‖y‖ ≤ ‖z‖ := by
  have hsol : WithLp.toLp 2 (x, b) ∈ D := (hmem x).mp hx
  have hlower (z : V) (hz : WithLp.toLp 2 (z, b) ∈ D) : ‖x‖ ≤ ‖z‖ :=
    (hmin z ((hmem z).mpr hz)).1
  have heq (y : V) : (WithLp.toLp 2 (y, b) ∈ D ∧
      ∀ z, WithLp.toLp 2 (z, b) ∈ D → ‖y‖ ≤ ‖z‖) ↔ y = x := by
    constructor
    · rintro ⟨hy, hle⟩
      exact (hmin y ((hmem y).mpr hy)).2.mp (le_antisymm (hle x hsol) (hlower y hy))
    · rintro rfl
      exact ⟨hsol, hlower⟩
  exact ⟨heq, x, ⟨hsol, hlower⟩, fun y hy => (heq y).mp hy⟩

theorem physical_tests_give_the_exact_self_dual_distributional_correction :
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
      ∀ f, Compatible f →
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ y, Tests f y →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
        (∀ y, (WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
        ∃! y, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖ := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests ZeroTrace Compatible
  obtain ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete,
    hSelfComplete, Jplus, δ₀, Pplus, Gplus, hJplus, hdense, htrace₀,
    hval, hself, hmemAvg, hcontract, hbound, hfix, hpair, hmem,
    hGclosed, hGinj, hGcomplete⟩ :=
    OriginalTheActualSelfDualDistributionGraphIsClosedAndSingleValued.the_actual_self_dual_distribution_graph_is_closed_and_single_valued
      S hS hFrames
  let Self : Submodule ℝ H₂ :=
    LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id)
  obtain ⟨J, δ, proj, c, solve, correct, hJ, _, htrace, hZero, hFinite, hClosed,
    hDim, hKer, hFixProj, hOrth, hc, hGap, _, hNull, hSolve, hCorr, _, hRange,
    _, _, hCbound, _, _, hCompat, _, _, _, _, hInt, hTest, hEx, hCorrect, _, hFinal⟩ :=
    OriginalThePhysicalGraphHasExactlyItsKernelCompatibleScalarCorrections.the_physical_graph_has_exactly_its_kernel_compatible_scalar_corrections
      S hS hFrames
  -- The completed graph is definitionally shared. Its two maps to H₁ must
  -- still be compared using the actual a.e. trace formulas.
  have hsameJ (a : X) : J a = (Jplus a).val :=
    (hJ a).trans (hJplus a).symm
  have hsameδ : δ₀ = δ := by
    apply ContinuousLinearMap.ext
    intro a
    apply Lp.ext
    filter_upwards [htrace₀ a, htrace a] with q h₀ h
    apply PiLp.ext
    intro i
    exact (h₀ i).trans (h i).symm
  subst δ₀
  have hTestGraph : ∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus :=
    signed_pairing_test (X := X) (H := H₂) (V := H₁) (W := Self)
      J Jplus δ Pplus (fun w : Self => w.val) Tests Gplus hsameJ hpair hmem hTest
  have hExistsGraph (f : H₂) :
      (∃ y : H₁, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ↔ Compatible f :=
    (exists_congr (fun y => (hTestGraph f y).symm)).trans (hEx f)
  have hSelfTest (f : Self) (y : H₁) :
      Tests f.val y ↔ WithLp.toLp 2 (y, -f) ∈ Gplus := by
    rw [hTestGraph, hfix]
  have hSelfGraph (f : Self) (hf : Compatible f.val) :
      WithLp.toLp 2 (correct f.val, -f) ∈ Gplus :=
    (hSelfTest f (correct f.val)).mp ((hCorrect f.val).mpr hf)
  -- The bound applies in the ambient Hilbert product on every input.
  -- Compatibility singles out the pairs belonging to the closed graph.
  let pair (f : H₂) : WithLp 2 (H₁ × Self) := WithLp.toLp 2 (correct f, -Pplus f)
  have hPairMem (f : H₂) : pair f ∈ Gplus ↔ Compatible f :=
    (hTestGraph f (correct f)).symm.trans (hCorrect f)
  obtain ⟨hPairNorm, hPairBound, hPairSub, hPairDiff⟩ :=
    squared_pair_estimates (H := H₂) (V := H₁) (W := Self) correct Pplus c hCbound hbound
  have hSubMem (f g : H₂) (hf : Compatible f) (hg : Compatible g) :
      pair f - pair g ∈ Gplus :=
    Gplus.sub_mem ((hPairMem f).mpr hf) ((hPairMem g).mpr hg)
  refine ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, proj, c, solve, correct, hJplus, hdense, htrace,
    hval, hself, hmemAvg, hcontract, hbound, hfix, hpair, hmem, hGclosed, hGinj, hGcomplete,
    hJ, hsameJ, hZero, hFinite, hClosed, hDim, hCompat, hKer, hFixProj, hOrth, hc,
    hGap, hNull, hSolve, hCorr, hRange, hCbound, hInt, hTestGraph, hEx, hExistsGraph,
    hSelfTest, hSelfGraph, hPairMem, hPairNorm, hPairBound, hPairSub, hPairDiff,
    hSubMem, ?_⟩
  intro f hf
  obtain ⟨_, _, hsol, _, _, hnorm, hTestMin, _⟩ := hFinal f hf
  have hmin (y : H₁) (hy : Tests f y) :
      ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f) :=
    (hnorm y hy).2.2.2
  refine ⟨hsol, (hPairMem f).mpr hf, fun y hy => ⟨(hnorm y hy).1, hmin y hy⟩,
    hTestMin, ?_⟩
  exact least_norm_in_graph_fiber (V := H₁) (W := Self) Gplus (-Pplus f)
    (Tests f) (correct f) hsol (hTestGraph f) hmin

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
      ∀ f, Compatible f →
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ y, Tests f y →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
        (∀ y, (WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
        ∃! y, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖ := physical_tests_give_the_exact_self_dual_distributional_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalTestsGiveTheExactSelfDualDistributionalCorrection
