import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualFiniteLocalCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphCutoffsHaveTheirActualCompactReadouts
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularGraphCutoffsHaveTheirActualCompactReadouts
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyRestriction

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2332 : Prop :=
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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (T : ℝ) (Bbody : Set M), IsCompact Bbody →
    Bbody ⊆ interior (originalCompletionCompactBody disk T) →
    let B := {q : P | q.val ∈ Bbody};
    let μB := μ.restrict B;
    ∃ R : X →L[ℝ] Lp V₂ 2 μB,
      ‖R‖ ≤ 1 ∧
      (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
      (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
      IsCompactOperator (R : X → Lp V₂ 2 μB)


open private integral_norm_sq_eq_lp_norm_sq lp_norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

private theorem actual_lp_restriction
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure P) (B : Set P) :
    ∃ R : Lp E 2 μ →L[ℝ] Lp E 2 (μ.restrict B),
      ‖R‖ ≤ 1 ∧ ∀ f, (fun q => R f q) =ᵐ[μ.restrict B] fun q => f q := by
  let mem (f : Lp E 2 μ) := (Lp.memLp f).mono_measure (Measure.restrict_le_self (s := B))
  let r (f : Lp E 2 μ) := (mem f).toLp (fun q => f q)
  have hread (f : Lp E 2 μ) : (fun q => r f q) =ᵐ[μ.restrict B] fun q => f q :=
    (mem f).coeFn_toLp
  let linear : Lp E 2 μ →ₗ[ℝ] Lp E 2 (μ.restrict B) :=
    { toFun := r
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hread (f + g), hread f, hread g, Lp.coeFn_add (r f) (r g),
          ae_mono Measure.restrict_le_self (Lp.coeFn_add f g)] with q hfg hf hg hAdd hSrc
        change r (f + g) q = (r f + r g) q
        exact hfg.trans (hSrc.trans (by rw [hAdd]; simp only [Pi.add_apply, hf, hg]))
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hread (c • f), hread f, Lp.coeFn_smul c (r f),
          ae_mono Measure.restrict_le_self (Lp.coeFn_smul c f)] with q hcf hf hSmul hSrc
        change r (c • f) q = (c • r f) q
        exact hcf.trans (hSrc.trans (by rw [hSmul]; simp only [Pi.smul_apply, hf])) }
  have hBound (f : Lp E 2 μ) : ‖linear f‖ ≤ 1 * ‖f‖ := by
    change ‖r f‖ ≤ 1 * ‖f‖
    rw [one_mul, show ‖r f‖ = _ from Lp.norm_toLp _ (mem f), Lp.norm_def f]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure (fun q => f q) Measure.restrict_le_self)
  exact ⟨linear.mkContinuous 1 hBound, linear.mkContinuous_norm_le zero_le_one hBound, hread⟩

private theorem le_sum_of_le_sum_squares {I : Type*} [Fintype I]
    (a : ℝ) (v : I → ℝ) (ha : 0 ≤ a) (hv : ∀ i, 0 ≤ v i)
    (h : a ^ 2 ≤ ∑ i : I, (v i)^2) : a ≤ ∑ i, v i := by
  classical
  have hn : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
  apply (sq_le_sq₀ ha hn).mp
  exact h.trans (calc
    _ ≤ ∑ i, v i * (∑ j, v j) := Finset.sum_le_sum fun i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hv j) hi) (hv i)
    _ = _ := by rw [← Finset.sum_mul, pow_two])

set_option linter.style.haveILetI false in
/-- Compact readouts on the actual unit ball give a relative finite net for
any linear image controlled by their finite product norm. -/
private theorem compact_of_finite_readouts
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {I : Type*} [Fintype I] (Y : I → Type*)
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (R : X →L[ℝ] H) (J : ∀ i, X →L[ℝ] Y i) (C : ℝ) (hC : 0 < C)
    (hJ : ∀ i, IsCompactOperator (J i : X → Y i))
    (h : ∀ x : X, ‖R x‖ ≤ C * ‖fun i => J i x‖) :
    IsCompactOperator (R : X → H) := by
  classical
  let K := Metric.closedBall (0 : X) 1
  let v := fun x : X => fun i => J i x
  let S : Set (∀ i, Y i) := v '' K
  let A (i : I) := closure ((J i : X → Y i) '' K)
  have hc (i : I) : IsCompact (A i) :=
    (hJ i).isCompact_closure_image_closedBall 1
  have ht : TotallyBounded S := (isCompact_pi_infinite hc).totallyBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩ i
    exact subset_closure ⟨x, hx, rfl⟩)
  have hDist (x y : X) : dist (R x) (R y) ≤ C * dist (v x) (v y) := by
    rw [dist_eq_norm, dist_eq_norm, ← R.map_sub]
    have he : v (x - y) = v x - v y := funext fun i => (J i).map_sub x y
    rw [← he]
    exact h (x - y)
  have hImage : TotallyBounded ((R : X → H) '' K) := by
    refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
    obtain ⟨N, hNS, hNfinite, hCover⟩ := Metric.finite_approx_of_totallyBounded ht (ε / C)
      (div_pos hε hC)
    have hChoose (n : N) : ∃ x : K, v x.val = n.val := by
      obtain ⟨x, hx, he⟩ := hNS n.property
      exact ⟨⟨x,hx⟩, he⟩
    choose t ht' using hChoose
    letI : Finite N := hNfinite.to_subtype
    refine ⟨Set.range (fun n : N => R (t n).val), Set.finite_range _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, hxclose⟩ := Set.mem_iUnion₂.mp (hCover ⟨x,hx,rfl⟩)
    let n' : N := ⟨n,hn⟩
    refine Set.mem_iUnion₂.mpr ⟨R (t n').val, ⟨n',rfl⟩, Metric.mem_ball.mpr ?_⟩
    have hnear := Metric.mem_ball.mp hxclose
    have heq : v (t n').val = n := ht' n'
    rw [← heq] at hnear
    exact (hDist x (t n').val).trans_lt
      ((mul_lt_mul_of_pos_left hnear hC).trans_eq (by field_simp))
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    (R : X →ₗ[ℝ] H) zero_lt_one).mpr (hImage.closure.isCompact_of_isClosed isClosed_closure)

set_option linter.style.haveILetI false in
/-- Restriction of the actual scalar graph's value row to the original compact
body is a compact contraction for the same physical restricted measure. -/
theorem the_same_original_scalar_native_graph_has_its_actual_compact_body_restriction :
    ExpectedWholeB2332.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
    hGeom hFrames T Bbody hBody hBodyIn B μB
  let H := Lp V₂ 2 μB
  let unpack := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃
  let ZL : X →L[ℝ] H₂ :=
    (ContinuousLinearMap.fst ℝ H₂ H₃).comp (unpack.toContinuousLinearMap.comp X.subtypeL)
  obtain ⟨R₀, hR₀, hR₀read⟩ := actual_lp_restriction (E := V₂) μ B
  let R : X →L[ℝ] H := R₀.comp ZL
  have hRBound : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖R₀ (Z x)‖ ≤ 1 * ‖x‖
    calc
      _ ≤ ‖R₀‖ * ‖Z x‖ := R₀.le_opNorm _
      _ ≤ 1 * ‖Z x‖ := mul_le_mul_of_nonneg_right hR₀ (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le H₂ x.val) zero_le_one
  have hRRead (x : X) : (fun q : P => R x q) =ᵐ[μB] fun q => Z x q := hR₀read (Z x)
  have hRNorm (x : X) : ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ := by
    rw [← integral_norm_sq_eq_lp_norm_sq (R x)]
    exact integral_congr_ae ((hRRead x).mono fun _ hq => congrArg (fun z : V₂ => ‖z‖ ^ 2) hq)
  have hBMeas : MeasurableSet B := by
    apply IsClosed.measurableSet
    change IsClosed ((Subtype.val : P → M) ⁻¹' Bbody)
    exact hBody.isClosed.preimage continuous_subtype_val
  have hNeighbour (p : M) : ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
      ∀ Q : Set M, IsCompact Q → Q ⊆ O →
        ∀ (χ : M → ℝ) (Cut : X →L[ℝ] X), (∀ q : M, q ∉ Q → χ q = 0) →
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart
          ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) →
        (∀ x : X, ∀ᵐ q ∂μ, q.val ∉ Q → Z (Cut x) q = 0) →
        (∀ β : Core, ∀ x : X, x.val = graph β →
          ∃ γ : Core, (∀ q : P, γ.val q = χ q.val • β.val q) ∧ (Cut x).val = graph γ) →
        ∃ (μloc : Measure (Model 4)) (c : ℝ) (J : Fin 6 → X →L[ℝ] Lp ℝ 2 μloc),
          0 < c ∧ (∀ k : Fin 6, IsCompactOperator (J k : X → Lp ℝ 2 μloc)) ∧
          ∀ x : X, ‖Z (Cut x)‖ ≤ c * ∑ k : Fin 6, ‖J k x‖ := by
    by_cases hp : p ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := hp
      obtain ⟨O, hO, hs, _, hLocal⟩ :=
        OriginalScalarAxisGraphCutoffsHaveTheirActualCompactReadouts.the_same_original_scalar_axis_graph_cutoffs_have_their_actual_compact_readouts
          S hGeom s
      refine ⟨O, hO, hs, ?_⟩
      intro Q hQ hQO χ Cut hχ hPull hZero hCore
      obtain ⟨_, _, hReadouts⟩ := hLocal Q hQ hQO
      obtain ⟨J, c, hc, hComp, _, hBound⟩ := hReadouts χ Cut hχ (hPull s) hZero hCore
      exact ⟨_, c, J, hc, fun k => (hComp k).2, hBound⟩
    · let q : P := ⟨p, hp⟩
      obtain ⟨_, _, O, _, _, _, _, _, _, hO, hq, _, _, _, _, hLocal⟩ :=
        OriginalScalarRegularGraphCutoffsHaveTheirActualCompactReadouts.the_same_original_scalar_regular_graph_cutoffs_have_their_actual_compact_readouts
          S hGeom q
      refine ⟨O, hO, hq, ?_⟩
      intro Q hQ hQO χ Cut hχ _ _ hCore
      obtain ⟨_, _, hReadouts⟩ := hLocal Q hQ hQO
      obtain ⟨J, hComp, _, hNorm⟩ := hReadouts χ Cut hχ hCore
      refine ⟨_, 1, J, zero_lt_one, fun k => (hComp k).2, ?_⟩
      intro x
      rw [one_mul]
      exact le_sum_of_le_sum_squares _ (fun k => ‖J k x‖) (norm_nonneg _)
        (fun _ => norm_nonneg _) (hNorm x).le
  choose O₀ hO₀ hCenter hLocal using hNeighbour
  let W : Bbody → Set M := fun y => O₀ y.val ∩ interior (originalCompletionCompactBody disk T)
  have hWindows (y : Bbody) : IsOpen (W y) ∧ y.val ∈ W y ∧ W y ⊆ originalCompletionCompactBody disk T :=
    ⟨(hO₀ y.val).inter isOpen_interior, ⟨hCenter y.val, hBodyIn y.property⟩,
      inter_subset_right.trans interior_subset⟩
  obtain ⟨I, O, Q, χ, c, Cut, hCover, hFamily⟩ :=
    OriginalScalarNativeGraphHasItsActualFiniteLocalCutoffs.the_same_original_scalar_native_graph_has_its_actual_finite_local_cutoffs
      S hGeom hFrames T Bbody W hBody hWindows
  have hEach (i : I) :
      ∃ (μloc : Measure (Model 4)) (c : ℝ) (J : Fin 6 → X →L[ℝ] Lp ℝ 2 μloc),
        0 < c ∧ (∀ k : Fin 6, IsCompactOperator (J k : X → Lp ℝ 2 μloc)) ∧
        ∀ x : X, ‖Z (Cut i x)‖ ≤ c * ∑ k : Fin 6, ‖J k x‖ := by
    obtain ⟨_, _, _, hQ, hQW, _, _, hχ, hLift, _, _, _, _, _, _, hCore, hZero, _⟩ := hFamily i
    have hVan (x : X) : ∀ᵐ q ∂μ, q.val ∉ Q i → Z (Cut i x) q = 0 :=
      (hZero x).mono fun q hq hn => (hq hn).1
    exact hLocal i.val.val (Q i) hQ (hQW.trans inter_subset_left) (χ i) (Cut i)
      hχ hLift hVan hCore
  choose μloc cLoc J hPos hComp hLoc using hEach
  have hPlateau (x : X) : ∀ᵐ q ∂μB, ∀ i : I, q.val ∈ O i → Z (Cut i x) q = Z x q := by
    apply ae_mono Measure.restrict_le_self
    apply ae_all_iff.mpr
    intro i
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOne⟩ := hFamily i
    exact (hOne x).mono fun q hq hmem => (hq hmem).1
  have hSq (x : X) : ‖R x‖ ^ 2 ≤ ∑ i : I, ‖Z (Cut i x)‖ ^ 2 := by
    let f (i : I) (q : P) := ‖Z (Cut i x) q‖ ^ 2
    have hInt (i : I) : Integrable (f i) μ := lp_norm_sq_integrable (Z (Cut i x))
    have hSum : Integrable (fun q => ∑ i, f i q) μ :=
      integrable_finsetSum _ (fun i _ => hInt i)
    rw [hRNorm]
    calc
      _ ≤ ∫ q, (∑ i, f i q) ∂μB := by
        apply integral_mono_ae ((lp_norm_sq_integrable (Z x)).mono_measure Measure.restrict_le_self)
          (hSum.mono_measure Measure.restrict_le_self)
        filter_upwards [ae_restrict_mem hBMeas, hPlateau x] with q hq hrow
        obtain ⟨i, hi⟩ := hCover q.val hq
        have hControl := Finset.single_le_sum (fun j _ => sq_nonneg (‖Z (Cut j x) q‖))
          (Finset.mem_univ i)
        simpa only [f, hrow i hi] using hControl
      _ ≤ ∫ q, ∑ i, f i q ∂μ := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _) hSum
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => hInt i)]
        exact Finset.sum_congr rfl fun i _ => integral_norm_sq_eq_lp_norm_sq (Z (Cut i x))
  let Y : I × Fin 6 → Type := fun k => Lp ℝ 2 (μloc k.1)
  let Jall (k : I × Fin 6) : X →L[ℝ] Y k := J k.1 k.2
  let C : ℝ := 1 + ∑ i : I, (6 * cLoc i)
  have hScaleNonneg : 0 ≤ ∑ i : I, (6 * cLoc i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hPos i).le
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one hScaleNonneg
  have hCompare (x : X) : ‖R x‖ ≤ C * ‖fun k => Jall k x‖ := by
    have hLocalBound (i : I) : ‖Z (Cut i x)‖ ≤ (6 * cLoc i) * ‖fun k => Jall k x‖ := by
      have hSum : (∑ k : Fin 6, ‖J i k x‖) ≤ 6 * ‖fun k => Jall k x‖ := by
        calc
          _ ≤ ∑ _k : Fin 6, ‖fun k => Jall k x‖ :=
            Finset.sum_le_sum fun k _ => norm_le_pi_norm (fun j => Jall j x) (i,k)
          _ = _ := by simp
      exact (hLoc i x).trans ((mul_le_mul_of_nonneg_left hSum (hPos i).le).trans_eq (by ring))
    calc
      _ ≤ ∑ i : I, ‖Z (Cut i x)‖ :=
        le_sum_of_le_sum_squares _ (fun i => ‖Z (Cut i x)‖) (norm_nonneg _)
          (fun _ => norm_nonneg _) (hSq x)
      _ ≤ ∑ i : I, (6 * cLoc i) * ‖fun k => Jall k x‖ :=
        Finset.sum_le_sum fun i _ => hLocalBound i
      _ ≤ C * ‖fun k => Jall k x‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  exact ⟨R, hRBound, hRRead, hRNorm,
    compact_of_finite_readouts Y R Jall C hC (fun k => hComp k.1 k.2) hCompare⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyRestriction
