import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 24000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRecipientHasTheSameWeightedEndCutoffSequence
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI := Classical.propDecidable;
  let Z := Model 4;
  let Chart := (M × (Z ≃L[ℝ] Z)) ⊕ Completion.Surface disk;
  let origin := fun s : Completion.Surface disk =>
    (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s);
  let regular := fun a : M × (Z ≃L[ℝ] Z) => extChartAt (𝓡 4) a.1;
  let ordCoord := fun (a : M × (Z ≃L[ℝ] Z)) (z : Z) => regular a a.1 + a.2 z;
  let domain : Chart → Set Z := fun w =>
    match w with
    | Sum.inl a => ordCoord a ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a.1
    | Sum.inr s => (fun z : Z => origin s + z) ⁻¹'
        ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
  let base : Chart → Z → Completion.Ambient disk := fun w =>
    match w with
    | Sum.inl a => fun z => ((regular a).symm (ordCoord a z)).val
    | Sum.inr s => fun z => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart (origin s + z);
  let endFrame := fun a : M => trivializationAt X Y a;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let read : ∀ (w : Chart) (z : Z) (q : M), q.val = base w z → Y q → X :=
    fun w => match w with
    | Sum.inl a => fun _ q _ T =>
        if hq : q ∈ (endFrame a.1).baseSet then
          (endFrame a.1).continuousLinearEquivAt ℝ q hq T
        else 0
    | Sum.inr s => fun z q hq T =>
        let C := S.atlas.charts s;
        if hz : origin s + z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
          let off : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + z, hz⟩;
          let q' := ASDAdjoint.coverPoint ν C.chart off;
          let h : q = q' := Subtype.ext hq;
          let T' : Y q' := Eq.mp (congrArg (fun p : M => Y p) h) T;
          let F := C.unitaryFrame off;
          ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q') T').comp
              F.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        else 0;
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (f : Z → X) (y : Z) => fderiv ℝ f y (dir i);
  let D := fun (word : List (Fin 4)) (f : Z → X) => word.foldr δ f;
  let m := S.order;
  4 ≤ m → ν ≠ 0 → S.GeometryConditions →
  let p := fun word : List (Fin 4) =>
    (if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
      if word.length + 1 ≤ m then 4 else 2 : ℝ≥0∞);
  ∀ (i j : Chart) (U Q K₀ : Set Z), IsOpen U → IsOpen Q → U ⊆ domain i → Q ⊆ domain j →
    IsCompact K₀ → K₀ ⊆ Q →
  ∀ (F : Set (Completion.Ambient disk)), IsClosed F →
    (∀ y ∈ K₀, base j y ∈ F → base j y ∈ base i '' U) →
  ∀ (ρs ρt : Z → ℝ), Measurable ρs → Measurable ρt →
    ContinuousOn ρs U → ContinuousOn ρt Q →
    (∀ x ∈ U, 0 < ρs x) → (∀ y ∈ Q, 0 < ρt y) →
  let μs := ((volume : Measure Z).restrict U).withDensity (fun x => ENNReal.ofReal (ρs x));
  let μt := ((volume : Measure Z).restrict Q).withDensity (fun x => ENNReal.ofReal (ρt x));
  ∀ (T : ℕ → ∀ q : M, Y q) (Tu : ∀ q : M, Y q) (v : ℕ → Z → X) (u t : Z → X)
    (lim : List (Fin 4) → Z → X),
    (∀ n q, q.val ∉ F → T n q = 0) → (∀ q, q.val ∉ F → Tu q = 0) →
    (∀ n, ContDiff ℝ ∞ (v n)) → ContinuousOn t Q →
    (∀ n x, x ∈ U → base i x ∉ F → v n x = 0) →
    (∀ n x, x ∈ U → ∀ (q : M) (h : q.val = base i x), v n x = read i x q h (T n q)) →
    (∀ x ∈ U, ∀ (q : M) (h : q.val = base i x), u x = read i x q h (Tu q)) →
    (∀ y ∈ Q, ∀ (q : M) (h : q.val = base j y), t y = read j y q h (Tu q)) →
    TendstoUniformlyOn v u atTop U → (lim [] =ᵐ[μs] u) →
    (∀ word, word.length ≤ m →
      MemLp (lim word) (p word) μs ∧
      (∀ n, MemLp (D word (v n)) (p word) μs) ∧
      Tendsto (fun n => eLpNorm (fun x => D word (v n) x - lim word x) (p word) μs) atTop (nhds 0)) →
    ∃ (out : ℕ → Z → X) (target : List (Fin 4) → Z → X) (C : ℝ),
      1 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (out n) ∧ HasCompactSupport (out n) ∧ tsupport (out n) ⊆ Q) ∧
      (∀ n y, y ∈ Q → base j y ∉ F → out n y = 0) ∧
      (∀ n y, y ∈ K₀ → ∀ (q : M) (h : q.val = base j y), out n y = read j y q h (T n q)) ∧
      (∀ y ∈ K₀, ‖t y‖ ≤ C ∧ ∀ n, ‖out n y‖ ≤ C) ∧
      TendstoUniformlyOn out t atTop K₀ ∧ (target [] =ᵐ[μt.restrict K₀] t) ∧
      (∀ word, word.length ≤ m →
        MemLp (target word) (p word) μt ∧ eLpNorm (target word) (p word) μt ≤ ENNReal.ofReal C ∧
        (∀ n, MemLp (D word (out n)) (p word) μt ∧ eLpNorm (D word (out n)) (p word) μt ≤ ENNReal.ofReal C) ∧
        Tendsto (fun n => eLpNorm (fun y => D word (out n) y - target word y) (p word) μt) atTop (nhds 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
        (∀ y ∈ K₀, ‖out n y - t y‖ ≤ ε) ∧
        ∀ word, word.length ≤ m →
          eLpNorm (fun y => D word (out n) y - target word y) (p word) μt ≤ ENNReal.ofReal ε


private abbrev Z := Model 4
private abbrev Word := List (Fin 4)
private abbrev d (i : Fin 4) : Z := EuclideanSpace.single i (1 : ℝ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def step (i : Fin 4) (f : Z → X) (z : Z) : X := fderiv ℝ f z (d i)

private def ordered (word : Word) (f : Z → X) : Z → X := word.foldr step f

private def canonExponent (m : ℕ) (w : Word) : ℝ≥0∞ :=
  if w.length + 4 ≤ m then ∞ else if w.length + 2 ≤ m then 8 else
    if w.length + 1 ≤ m then 4 else 2

private theorem canonExponent_ge_one (m : ℕ) (w : Word) : 1 ≤ canonExponent m w := by
  unfold canonExponent
  split_ifs <;> norm_num

private theorem ordered_smooth {f : Z → X} (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (ordered w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ordered_sum {J : Type*} [Fintype J] (f : J → Z → X)
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (w : Word) :
    ordered w (fun z => ∑ a, f a z) = fun z => ∑ a, ordered w (f a) z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext z
    change step i (ordered w (fun z => ∑ a, f a z)) z = ∑ a, step i (ordered w (f a)) z
    rw [ih]
    simp only [step]
    rw [fderiv_fun_sum (fun a _ => ((ordered_smooth (hf a) w).differentiable (by simp)).differentiableAt)]
    simp

omit [NormedSpace ℝ X] in
private theorem zero_outside {f : Z → X} {K : Set Z}
    (h : tsupport f ⊆ K) {y : Z} (hy : y ∉ K) : f y = 0 :=
  by_contra fun hne => hy (h (subset_tsupport f hne))

omit [NormedSpace ℝ X] in
private theorem support_in_closed {f : Z → X} {K : Set Z} (hK : IsClosed K)
    (h : ∀ y ∉ K, f y = 0) : tsupport f ⊆ K :=
  closure_minimal (fun y hy => by_contra fun hn => hy (h y hn)) hK

private theorem ordered_support {f : Z → X} {K : Set Z} (hK : IsClosed K)
    (h : tsupport f ⊆ K) (w : Word) : tsupport (ordered w f) ⊆ K := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    apply support_in_closed hK
    intro z hz
    have hzero : ordered w f =ᶠ[𝓝 z] (fun _ => 0) :=
      Filter.Eventually.mono (hK.isOpen_compl.mem_nhds hz) fun _ hy => zero_outside ih hy
    change step i (ordered w f) z = 0
    simp [step, hzero.fderiv_eq (𝕜 := ℝ)]

private def chartMeasure (W : Set Z) (ρ : Z → ℝ) : Measure Z :=
  ((volume : Measure Z).restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))

private theorem chart_restrict {K W : Set Z} (hK : MeasurableSet K) (hKW : K ⊆ W)
    (ρ : Z → ℝ) : (chartMeasure W ρ).restrict K = chartMeasure K ρ := by
  rw [chartMeasure, restrict_withDensity hK, Measure.restrict_restrict hK,
    Set.inter_eq_left.mpr hKW]
  rfl

omit [NormedSpace ℝ X] in
private theorem indicator_of_zero_outside {g : Z → X} {W : Set Z}
    (hzero : ∀ y ∉ W, g y = 0) : W.indicator g = g := by
  funext y
  by_cases hy : y ∈ W
  · simp [hy]
  · simp [hy, hzero y hy]

omit [NormedSpace ℝ X] in
private theorem memLp_extend {g : Z → X} {W : Set Z} {p : ℝ≥0∞} {μ : Measure Z}
    (hW : MeasurableSet W) (hzero : ∀ y ∉ W, g y = 0) (hg : MemLp g p (μ.restrict W)) :
    MemLp g p μ := by
  have hm := (memLp_indicator_iff_restrict hW).2 hg
  rwa [indicator_of_zero_outside hzero] at hm

omit [NormedSpace ℝ X] in
private theorem norm_extend {g : Z → X} {W : Set Z} (hW : MeasurableSet W)
    (hzero : ∀ y ∉ W, g y = 0) (p : ℝ≥0∞) (μ : Measure Z) :
    eLpNorm g p μ = eLpNorm g p (μ.restrict W) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW, indicator_of_zero_outside hzero]

omit [NormedSpace ℝ X] in
private theorem uniform_sum {J : Type*} (A : Finset J) (f : J → ℕ → Z → X)
    (g : J → Z → X) (h : ∀ a ∈ A, TendstoUniformly (f a) (g a) atTop) :
    TendstoUniformly (fun n z => ∑ a ∈ A, f a n z) (fun z => ∑ a ∈ A, g a z) atTop := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact Filter.Eventually.of_forall (by simpa using hε)
  | @insert a A ha ih =>
    have ha' := h a (Finset.mem_insert_self a A)
    have hA := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp ha') (ε / 2) (by positivity),
      (Metric.tendstoUniformly_iff.mp hA) (ε / 2) (by positivity)] with n hn hn' z
    simp only [Finset.sum_insert ha, dist_eq_norm] at hn hn' ⊢
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [hn z, hn' z])

omit [NormedSpace ℝ X] in
private theorem densely_equal {Q A : Set Z} {f g : Z → X} (hQ : IsOpen Q)
    (hA : Q ⊆ closure A) (hf : ContinuousOn f Q) (hg : ContinuousOn g Q)
    (heq : EqOn f g (Q ∩ A)) : EqOn f g Q := by
  refine heq.of_subset_closure hf hg Set.inter_subset_left ?_
  intro z hz
  refine mem_closure_iff.mpr fun U hU hUz => ?_
  obtain ⟨y, hy, hya⟩ := mem_closure_iff.mp (hA hz) (U ∩ Q) (hU.inter hQ) ⟨hUz, hz⟩
  exact ⟨y, hy.1, ⟨hy.2, hya⟩⟩

private theorem common_bound {I : Type*} {A : Set I} (hA : A.Finite) (P : I → ℝ → Prop)
    (up : ∀ i a b, a ≤ b → P i a → P i b)
    (bound : ∀ i ∈ A, ∃ a, P i a) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ A, P i C := by
  classical
  have hex (i : I) : ∃ a : ℝ, i ∈ A → P i a := by
    by_cases h : i ∈ A
    · obtain ⟨a, ha⟩ := bound i h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose c hc using hex
  let B : ℝ := ∑ i ∈ hA.toFinset, max 0 (c i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨1 + B, by linarith, fun i hi => up i (c i) (1 + B) ?_ (hc i hi)⟩
  have h : max 0 (c i) ≤ B :=
    Finset.single_le_sum (f := fun j => max 0 (c j)) (fun _ _ => le_max_left _ _)
      (hA.mem_toFinset.mpr hi)
  linarith [le_max_right 0 (c i)]

omit [NormedSpace ℝ X] in
private theorem compact_uniform_bound {K : Set Z} {f : ℕ → Z → X} {g : Z → X}
    (hK : IsCompact K) (hf : ∀ n, ContinuousOn (f n) K) (hg : ContinuousOn g K)
    (h : TendstoUniformlyOn f g atTop K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ K, ‖g y‖ ≤ C ∧ ∀ n, ‖f n y‖ ≤ C := by
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hg
  obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨B, hB, hPrefix⟩ := common_bound (Finset.range N).finite_toSet
    (fun n r => ∀ y ∈ K, ‖f n y‖ ≤ r)
    (fun _ _ _ hab ha y hy => (ha y hy).trans hab)
    (fun n _ => hK.exists_bound_of_continuousOn (hf n))
  refine ⟨max B (L + 1), hB.trans (le_max_left _ _), ?_⟩
  intro y hy
  refine ⟨(hL y hy).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)), fun n => ?_⟩
  by_cases hn : n < N
  · exact (hPrefix n (Finset.mem_range.mpr hn) y hy).trans (le_max_left _ _)
  · have hd := hN n (Nat.le_of_not_gt hn) y hy
    rw [dist_comm, dist_eq_norm] at hd
    calc
      ‖f n y‖ = ‖(f n y - g y) + g y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f n y - g y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ L + 1 := by linarith [hL y hy]
      _ ≤ max B (L + 1) := le_max_right _ _

omit [NormedSpace ℝ X] in
private theorem lp_uniform_bound {p : ℝ≥0∞} {μ : Measure Z} {f : ℕ → Z → X} {g : Z → X}
    (hp : 1 ≤ p) (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ)
    (h : Tendsto (fun n => eLpNorm (fun y => f n y - g y) p μ) atTop (𝓝 0)) :
    ∃ B : ℝ, eLpNorm g p μ ≤ ENNReal.ofReal B ∧ ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal B := by
  obtain ⟨N, hN⟩ := ((tendsto_order.mp h).2 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨C, hC, hPrefix⟩ := common_bound (Finset.range N).finite_toSet
    (fun n r => eLpNorm (f n) p μ ≤ ENNReal.ofReal r)
    (fun _ _ _ hab ha => ha.trans (ENNReal.ofReal_le_ofReal hab))
    (fun n _ => ⟨(eLpNorm (f n) p μ).toReal, (ENNReal.ofReal_toReal (hf n).eLpNorm_lt_top.ne).ge⟩)
  let B : ℝ≥0∞ := ENNReal.ofReal C + (1 + eLpNorm g p μ)
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hg.eLpNorm_lt_top.ne⟩⟩
  refine ⟨B.toReal, ?_, fun n => ?_⟩
  · rw [ENNReal.ofReal_toReal hB]
    exact le_add_self.trans (show 1 + eLpNorm g p μ ≤ B from le_add_self)
  · rw [ENNReal.ofReal_toReal hB]
    by_cases hn : n < N
    · exact (hPrefix n (Finset.mem_range.mpr hn)).trans (show ENNReal.ofReal C ≤ B from le_self_add)
    · have he := (hN n (Nat.le_of_not_gt hn)).le
      have hfun : f n = (fun y => f n y - g y) + g := by ext y; simp
      calc
        eLpNorm (f n) p μ ≤ eLpNorm (fun y => f n y - g y) p μ + eLpNorm g p μ := by
          conv_lhs => rw [hfun]
          exact eLpNorm_add_le hp
        _ ≤ 1 + eLpNorm g p μ := add_le_add_left he _
        _ ≤ B := le_add_self
omit [NormedSpace ℝ X] in
private theorem norm_sum_converges {J : Type*} [Fintype J] {p : ℝ≥0∞} {μ : Measure Z}
    (hp : 1 ≤ p) (f : J → ℕ → Z → X) (g : J → Z → X)
    (h : ∀ a, Tendsto (fun n => eLpNorm (fun z => f a n z - g a z) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => (∑ a, f a n z) - ∑ a, g a z) p μ) atTop (𝓝 0) := by
  have hSum : Tendsto (fun n => ∑ a, eLpNorm (fun z => f a n z - g a z) p μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun a _ => h a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
  intro n
  change eLpNorm (fun z => (∑ a, f a n z) - ∑ a, g a z) p μ ≤
    ∑ a, eLpNorm (fun z => f a n z - g a z) p μ
  rw [show (fun z => (∑ a, f a n z) - ∑ a, g a z) =
      (∑ a, fun z => f a n z - g a z) from by ext z; simp [Finset.sum_sub_distrib]]
  exact eLpNorm_sum_le hp

private def wordsUpTo : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun j : Fin 4 =>
      (wordsUpTo n).image (List.cons j))

private theorem mem_wordsUpTo (n : ℕ) (w : Word) :
    w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsUpTo]
  | succ n ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons j w => simp [wordsUpTo, Finset.mem_biUnion, Finset.mem_image, ih]

private theorem finite_words (n : ℕ) : {w : Word | w.length ≤ n}.Finite := by
  convert (wordsUpTo n).finite_toSet using 1
  ext w
  exact (mem_wordsUpTo n w).symm

private theorem finite_jet_bounds {m : ℕ} {p : Word → ℝ≥0∞} {μ : Measure Z}
    {f : ℕ → Z → X} {g : Word → Z → X} (hp : ∀ w, 1 ≤ p w)
    (hJets : ∀ w, w.length ≤ m →
      MemLp (g w) (p w) μ ∧ (∀ n, MemLp (ordered w (f n)) (p w) μ) ∧
      Tendsto (fun n => eLpNorm (fun z => ordered w (f n) z - g w z) (p w) μ) atTop (𝓝 0)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w, w.length ≤ m → eLpNorm (g w) (p w) μ ≤ ENNReal.ofReal C ∧
      ∀ n, eLpNorm (ordered w (f n)) (p w) μ ≤ ENNReal.ofReal C := by
  exact common_bound (finite_words m)
    (fun w r => eLpNorm (g w) (p w) μ ≤ ENNReal.ofReal r ∧
      ∀ n, eLpNorm (ordered w (f n)) (p w) μ ≤ ENNReal.ofReal r)
    (fun _ _ _ hab ha =>
      ⟨ha.1.trans (ENNReal.ofReal_le_ofReal hab), fun n => (ha.2 n).trans (ENNReal.ofReal_le_ofReal hab)⟩)
    (fun w hw => let h := hJets w hw; lp_uniform_bound (hp w) h.2.1 h.1 h.2.2)

private theorem common_threshold {m : ℕ} {K : Set Z} {p : Word → ℝ≥0∞} {μ : Measure Z}
    {f : ℕ → Z → X} {g : Word → Z → X} {t : Z → X} (hu : TendstoUniformlyOn f t atTop K)
    (hJets : ∀ w, w.length ≤ m →
      Tendsto (fun n => eLpNorm (fun z => ordered w (f n) z - g w z) (p w) μ) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n, N ≤ n →
      (∀ y ∈ K, ‖f n y - t y‖ ≤ ε) ∧
      ∀ w, w.length ≤ m →
        eLpNorm (fun z => ordered w (f n) z - g w z) (p w) μ ≤ ENNReal.ofReal ε := by
  have hu' := (Metric.tendstoUniformlyOn_iff.mp hu) ε hε
  have hJets' := (finite_words m).eventually_all.mpr
      (fun w hw => (tendsto_order.mp (hJets w hw)).2 (ENNReal.ofReal ε)
        (ENNReal.ofReal_pos.mpr hε))
  apply Filter.Eventually.exists_forall_of_atTop
  filter_upwards [hu', hJets'] with n hn hqn
  exact ⟨fun y hy => by
    have h := hn y hy
    rw [dist_comm, dist_eq_norm] at h
    exact h.le, fun w hw => (hqn w hw).le⟩

omit [NormedSpace ℝ X] in
private theorem sum_ae_eq {J : Type*} [Fintype J] {μ : Measure Z}
    {f g : J → Z → X} (hfg : ∀ a, f a =ᵐ[μ] g a) :
    (fun z => ∑ a, f a z) =ᵐ[μ] fun z => ∑ a, g a z := by
  have h := (Finset.univ : Finset J).eventually_all.mpr (fun a _ => hfg a)
  filter_upwards [h] with z hz
  exact Finset.sum_congr rfl hz

private theorem sum_smooth {J : Type*} [Fintype J] {f : J → Z → X}
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) : ContDiff ℝ ∞ (fun z => ∑ a, f a z) := by
  simpa only [Finset.sum_apply] using (ContDiff.sum (s := Finset.univ) (fun a _ => hf a))

omit [NormedSpace ℝ X] in
private theorem sum_support {J : Type*} [Fintype J] {f : J → Z → X} {K : J → Set Z}
    (hK : ∀ a, IsCompact (K a)) (hf : ∀ a, tsupport (f a) ⊆ K a) :
    HasCompactSupport (fun z => ∑ a, f a z) ∧ tsupport (fun z => ∑ a, f a z) ⊆ ⋃ a, K a := by
  have hcomp := isCompact_iUnion hK
  have hs : tsupport (fun z => ∑ a, f a z) ⊆ ⋃ a, K a := by
    apply support_in_closed hcomp.isClosed
    intro z hz
    exact Finset.sum_eq_zero fun a _ => zero_outside (hf a) (fun ha => hz (Set.mem_iUnion_of_mem a ha))
  exact ⟨hcomp.of_isClosed_subset isClosed_closure hs, hs⟩

private theorem restrict_source_jets {m : ℕ} {V : Set Z} {μ : Measure Z}
    {p : Word → ℝ≥0∞} {v : ℕ → Z → X} {g : Word → Z → X}
    (h : ∀ w, w.length ≤ m →
      MemLp (g w) (p w) μ ∧ (∀ n, MemLp (ordered w (v n)) (p w) μ) ∧
      Tendsto (fun n => eLpNorm (fun y => ordered w (v n) y - g w y) (p w) μ) atTop (𝓝 0)) :
    ∀ w, w.length ≤ m →
      MemLp (g w) (p w) (μ.restrict V) ∧
      (∀ n, MemLp (ordered w (v n)) (p w) (μ.restrict V)) ∧
      Tendsto (fun n => eLpNorm (fun y => ordered w (v n) y - g w y) (p w) (μ.restrict V))
        atTop (𝓝 0) := by
  intro w hw
  obtain ⟨hg, hn, hconv⟩ := h w hw
  refine ⟨hg.mono_measure Measure.restrict_le_self,
    fun n => (hn n).mono_measure Measure.restrict_le_self, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem extend_branch_data {W K : Set Z} {m : ℕ} {μ : Measure Z}
    {p : Word → ℝ≥0∞} {f : ℕ → Z → X} {g : Word → Z → X} {u : Z → X}
    (hW : MeasurableSet W) (hKclosed : IsClosed K) (hKW : K ⊆ W)
    (hSampleSupport : ∀ n, tsupport (f n) ⊆ K) (hu : ∀ y ∉ W, u y = 0)
    (h0 : g [] =ᵐ[μ.restrict W] u)
    (h : ∀ w, w.length ≤ m →
      (∀ y ∉ K, g w y = 0) ∧ MemLp (g w) (p w) (μ.restrict W) ∧
      (∀ n, MemLp (ordered w (f n)) (p w) (μ.restrict W)) ∧
      Tendsto (fun n => eLpNorm (fun y => ordered w (f n) y - g w y) (p w)
        (μ.restrict W)) atTop (𝓝 0)) :
    (g [] =ᵐ[μ] u) ∧
      ∀ w, w.length ≤ m →
        MemLp (g w) (p w) μ ∧ (∀ n, MemLp (ordered w (f n)) (p w) μ) ∧
        Tendsto (fun n => eLpNorm (fun y => ordered w (f n) y - g w y) (p w) μ) atTop (𝓝 0) := by
  have hZero (w : Word) (hw : w.length ≤ m) (y : Z) (hy : y ∉ W) :
      g w y = 0 := (h w hw).1 y (fun hz => hy (hKW hz))
  refine ⟨?_, ?_⟩
  · have h0' := (ae_restrict_iff' hW).mp (show ∀ᵐ y ∂μ.restrict W, g [] y = u y from h0)
    filter_upwards [h0'] with y hy
    by_cases hyw : y ∈ W
    · exact hy hyw
    · rw [hZero [] (Nat.zero_le m) y hyw, hu y hyw]
  · intro w hw
    obtain ⟨_, hg, hn, he⟩ := h w hw
    have hSampleZero (n : ℕ) (y : Z) (hy : y ∉ W) :
        ordered w (f n) y = 0 :=
      zero_outside (ordered_support hKclosed (hSampleSupport n) w) (fun hz => hy (hKW hz))
    refine ⟨memLp_extend hW (hZero w hw) hg,
      fun n => memLp_extend hW (hSampleZero n) (hn n), ?_⟩
    have hNorm (n : ℕ) :
        eLpNorm (fun y => ordered w (f n) y - g w y) (p w) μ =
        eLpNorm (fun y => ordered w (f n) y - g w y) (p w) (μ.restrict W) :=
      norm_extend hW (fun y hy => by rw [hSampleZero n y hy, hZero w hw y hy, sub_self]) (p w) μ
    simpa only [hNorm] using he

set_option maxHeartbeats 4000000 in
theorem the_actual_recipient_reads_the_same_source_cutoff_and_mixed_jet_limits :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z Chart origin regular ordCoord domain base endFrame ofOp read dir δ D m hm hν hGeom p
    i j U Q K₀ hU hQ hi hj hK hKQ F hF hOverlap ρs ρt hρs hρt hcs hct hps hpt μs μt
    T Tu v u t lim hTzero hTuzero hv ht hvzero hvRead huRead htRead hu hlim hJets
  have hDir (i : Fin 4) : dir i = d i := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [dir, d]
    · simp [dir, d, hk]
  have hD (w : Word) (f : Z → X) : D w f = ordered w f := by
    change w.foldr δ f = w.foldr step f
    have hStep : δ = (fun i (g : Z → X) => step i g) := by
      funext i g y
      change (fderiv ℝ g y) (dir i) = (fderiv ℝ g y) (d i)
      rw [hDir i]
    rw [hStep]
  have hP (w : Word) : p w = canonExponent m w := by
    by_cases h4 : w.length + 4 ≤ m
    · simp only [p, canonExponent, ite_eq_left h4]
    · by_cases h2 : w.length + 2 ≤ m
      · simp only [p, canonExponent, ite_eq_right h4, ite_eq_left h2]
      · by_cases h1 : w.length + 1 ≤ m
        · simp only [p, canonExponent, ite_eq_right h4, ite_eq_right h2, ite_eq_left h1]
        · simp only [p, canonExponent, ite_eq_right h4, ite_eq_right h2, ite_eq_right h1]
  have hSourceJets (w : Word) (hw : w.length ≤ m) :
      MemLp (lim w) (canonExponent m w) μs ∧ (∀ n, MemLp (ordered w (v n)) (canonExponent m w) μs) ∧
      Tendsto (fun n => eLpNorm (fun y => ordered w (v n) y - lim w y) (canonExponent m w) μs)
        atTop (𝓝 0) := by
    simpa only [hD, hP] using hJets w hw
  have hAtlas :=
    OriginalASDPhysicalAtlasOverlapsHaveActualCompactEndBranches.each_actual_compact_atlas_overlap_has_finitely_many_end_transport_branches
      S hν
  have hBaseQ : ContinuousOn (base j) Q := (hAtlas.1 j).2.mono hj
  let Kphys := K₀ ∩ base j ⁻¹' F
  have hKphys : IsCompact Kphys :=
    hK.of_isClosed_subset ((hBaseQ.mono hKQ).preimage_isClosed_of_isClosed hK.isClosed hF)
      Set.inter_subset_left
  obtain ⟨N, φ, A, χ, O, hO, hKO, hOQ, hBranches, _, _, hLiteral⟩ :=
    (hAtlas.2 i j U Q hU hQ hi hj).2 Kphys hKphys
      (Set.inter_subset_left.trans hKQ) (fun y hy => hOverlap y hy.1 hy.2)
  let take : Fin N → (Z → X) → Z → X := fun a f =>
    (φ a).source.indicator (fun y => χ a y • A a y (f (φ a y)))
  have hAGY :=
    (OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets.the_actual_overlap_transfers_the_same_compact_mixed_ordered_gauge_profiles S).1
  have hLocal (a : Fin N) :
      ∃ g : Word → Z → X,
        (∀ n, ContDiff ℝ ∞ (take a (v n)) ∧ tsupport (take a (v n)) ⊆ tsupport (χ a)) ∧
        (g [] =ᵐ[μt] take a u) ∧ TendstoUniformly (fun n => take a (v n)) (take a u) atTop ∧
        ∀ w, w.length ≤ m →
          MemLp (g w) (p w) μt ∧ (∀ n, MemLp (D w (take a (v n))) (p w) μt) ∧
          Tendsto (fun n => eLpNorm (fun y => D w (take a (v n)) y - g w y) (p w) μt)
            atTop (𝓝 0) := by
    obtain ⟨⟨hsource, htarget, hφ, hψ, hA, _⟩, hχ, hcχ, hχsource, _⟩ := hBranches a
    have hS : μs.restrict (φ a).target = chartMeasure (φ a).target ρs :=
      chart_restrict (φ a).open_target.measurableSet htarget ρs
    have hB : μt.restrict (φ a).source = chartMeasure (φ a).source ρt :=
      chart_restrict (φ a).open_source.measurableSet hsource ρt
    have hlim' : lim [] =ᵐ[chartMeasure (φ a).target ρs] u := by
      rw [← hS]
      exact hlim.filter_mono ae_restrict_le
    have hJets' (w : Word) (hw : w.length ≤ m) :
        MemLp (lim w) (canonExponent m w) (chartMeasure (φ a).target ρs) ∧
        (∀ n, MemLp (ordered w (v n)) (canonExponent m w) (chartMeasure (φ a).target ρs)) ∧
        Tendsto (fun n => eLpNorm (fun y => ordered w (v n) y - lim w y) (canonExponent m w)
          (chartMeasure (φ a).target ρs)) atTop (𝓝 0) := by
      rw [← hS]
      exact restrict_source_jets (m := m) (V := (φ a).target) (μ := μs)
        (p := canonExponent m) (v := v) (g := lim) hSourceJets w hw
    obtain ⟨words, coeff, B, _, _, hApply⟩ :=
      hAGY (φ a) (A a) hφ hψ hA ρs ρt hρs hρt (hcs.mono htarget) (hct.mono hsource)
        (fun x hx => hps x (htarget hx)) (fun y hy => hpt y (hsource hy))
        (χ a) hχ hcχ hχsource m hm
    let g : Word → Z → X := fun w y => ∑ b ∈ words w, coeff w b y (lim b (φ a y))
    obtain ⟨hsmooth, h0, hconv, hJet⟩ := hApply v lim u hv (hu.mono htarget) hlim' hJets'
    have h0' : g [] =ᵐ[μt.restrict (φ a).source] take a u := by
      rw [hB]
      exact h0
    have hSmall (w : Word) (hw : w.length ≤ m) :
        (∀ y ∉ tsupport (χ a), g w y = 0) ∧
        MemLp (g w) (canonExponent m w) (μt.restrict (φ a).source) ∧
        (∀ n, MemLp (ordered w (take a (v n))) (canonExponent m w) (μt.restrict (φ a).source)) ∧
        Tendsto (fun n => eLpNorm (fun y => ordered w (take a (v n)) y - g w y) (canonExponent m w)
          (μt.restrict (φ a).source)) atTop (𝓝 0) := by
      rw [hB]
      obtain ⟨hz, hg, hn, hc⟩ := hJet w hw
      exact ⟨hz, hg, fun n => (hn n).1, hc⟩
    obtain ⟨h0Full, hFull⟩ := extend_branch_data (m := m) (p := canonExponent m)
      (f := fun n => take a (v n)) ((φ a).open_source.measurableSet) isClosed_closure hχsource
      (fun n => (hsmooth n).2) (fun y hy => by simp [take, hy]) h0' hSmall
    refine ⟨g, hsmooth, h0Full, hconv, ?_⟩
    simpa only [hD, hP] using hFull
  choose g hSmooth hGZero hUniform hBranchJets using hLocal
  let out : ℕ → Z → X := fun n y => ∑ a, take a (v n) y
  let target : Word → Z → X := fun w y => ∑ a, g a w y
  let limit₀ : Z → X := fun y => ∑ a, take a u y
  have hOutSmooth (n : ℕ) : ContDiff ℝ ∞ (out n) := sum_smooth (fun a => (hSmooth a n).1)
  have hOutSupport (n : ℕ) : HasCompactSupport (out n) ∧ tsupport (out n) ⊆ Q := by
    obtain ⟨hc, hs⟩ := sum_support (fun a => (hBranches a).2.2.1)
      (fun a => (hSmooth a n).2)
    refine ⟨hc, hs.trans ?_⟩
    exact Set.iUnion_subset fun a => (hBranches a).2.2.2.1.trans (hBranches a).1.1
  have hGlobal : TendstoUniformly out limit₀ atTop :=
    uniform_sum Finset.univ (fun a n => take a (v n)) (fun a => take a u) (fun a _ => hUniform a)
  have hLimitCont : Continuous limit₀ :=
    hGlobal.continuous (Filter.Eventually.of_forall fun n => (hOutSmooth n).continuous).frequently
  have hOutZero (n : ℕ) (y : Z) (_hy : y ∈ Q) (hyF : base j y ∉ F) : out n y = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases hy : y ∈ (φ a).source
    · obtain ⟨hBase, _⟩ := (hBranches a).1.2.2.2.2.2 y hy
      have hx := (hBranches a).1.2.1 ((φ a).map_source hy)
      change base i (φ a y) = base j y at hBase
      have hF' : base i (φ a y) ∉ F := by rw [hBase]; exact hyF
      have hval := hvzero n (φ a y) hx hF'
      simp [take, hy, hval]
    · simp [take, hy]
  have hLimitZero (y : Z) (hy : y ∈ Q) (hyF : base j y ∉ F) : limit₀ y = 0 := by
    have hConv := hGlobal.tendsto_at y
    have hConst : Tendsto (fun n => out n y) atTop (𝓝 (0 : X)) := by
      simpa only [hOutZero _ y hy hyF] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : X)) atTop (𝓝 (0 : X)))
    exact tendsto_nhds_unique hConv hConst
  have hCastZero {q q' : M} (h : q = q') :
      Eq.mp (congrArg (fun r : M => Y r) h) (0 : Y q) = 0 := by
    cases h
    rfl
  have hReadZero (w : Chart) (y : Z) (q : M) (h : q.val = base w y) :
      read w y q h (0 : Y q) = 0 := by
    cases w with
    | inl a =>
      dsimp only [read]
      split
      · rename_i hq
        exact map_zero ((endFrame a.1).continuousLinearEquivAt ℝ q hq)
      · rfl
    | inr s =>
      dsimp only [read]
      split
      · rename_i hz
        let C := S.atlas.charts s
        let off : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨origin s + y, hz⟩
        let q' := ASDAdjoint.coverPoint ν C.chart off
        have heq : q = q' := Subtype.ext h
        let frame := C.unitaryFrame off
        change ofOp (frame.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q')
            (Eq.mp (congrArg (fun r : M => Y r) heq) (0 : Y q))).comp
              frame.symm.toContinuousLinearEquiv.toContinuousLinearMap)) = 0
        have hzero : ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q') (0 : Y q') = 0 := rfl
        rw [hCastZero heq, hzero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, map_zero]
      · rfl
  let present : Set Z := {y | ∃ q : M, q.val = base j y}
  have hDense (w : Chart) : domain w ⊆ closure {y | ∃ q : M, q.val = base w y} := by
    cases w with
    | inl a =>
      intro y _
      apply subset_closure
      exact ⟨(regular a).symm (ordCoord a y), rfl⟩
    | inr s =>
      let C := S.atlas.charts s
      let W := ASDGeometry.uniformizingSource G ν C.chart
      let W₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let e : Z ≃ₜ Z := Homeomorph.addLeft (origin s)
      have hClose : closure W₀ = closure W :=
        (OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
          S hGeom s).2.1
      have hPre : e ⁻¹' W₀ ⊆ {y | ∃ q : M, q.val = base (Sum.inr s) y} := by
        intro y hy
        exact ⟨ASDAdjoint.coverPoint ν C.chart ⟨origin s + y, hy⟩, rfl⟩
      intro y hy
      apply closure_mono hPre
      rw [← e.preimage_closure, hClose]
      exact subset_closure hy
  have hjDense : domain j ⊆ closure present := hDense j
  have hOnO : EqOn limit₀ t O := by
    refine densely_equal hO ((hOQ.trans hj).trans hjDense) hLimitCont.continuousOn (ht.mono hOQ) ?_
    intro y hy
    obtain ⟨q, hq⟩ := hy.2
    exact (hLiteral Tu u huRead y hy.1 q hq).trans (htRead y (hOQ hy.1) q hq).symm
  let Qoutside := Q ∩ base j ⁻¹' Fᶜ
  have hQoutside : IsOpen Qoutside := hBaseQ.isOpen_inter_preimage hQ hF.isOpen_compl
  have hOutside : EqOn t (fun _ => 0) Qoutside := by
    have hs : Qoutside ⊆ Q := Set.inter_subset_left
    refine densely_equal hQoutside ((hs.trans hj).trans hjDense) (ht.mono hs) continuousOn_const ?_
    intro y hy
    obtain ⟨q, hq⟩ := hy.2
    have hz : q.val ∉ F := by rw [hq]; exact hy.1.2
    rw [htRead y hy.1.1 q hq, hTuzero q hz]
    exact hReadZero j y q hq
  have hOnK : EqOn limit₀ t K₀ := by
    intro y hy
    by_cases hyF : base j y ∈ F
    · exact hOnO (hKO ⟨hy, hyF⟩)
    · exact (hLimitZero y (hKQ hy) hyF).trans (hOutside ⟨hKQ hy, hyF⟩).symm
  have hOutRead (n : ℕ) (y : Z) (hy : y ∈ K₀) (q : M) (hq : q.val = base j y) :
      out n y = read j y q hq (T n q) := by
    by_cases hyF : base j y ∈ F
    · exact hLiteral (T n) (v n) (hvRead n) y (hKO ⟨hy, hyF⟩) q hq
    · have hqF : q.val ∉ F := fun h => hyF (hq ▸ h)
      rw [hOutZero n y (hKQ hy) hyF, hTzero n q hqF, hReadZero j y q hq]
  have huK : TendstoUniformlyOn out t atTop K₀ :=
    hGlobal.tendstoUniformlyOn.congr_right hOnK
  have hZeroTarget : target [] =ᵐ[μt.restrict K₀] t := by
    have hSum : target [] =ᵐ[μt] limit₀ := sum_ae_eq hGZero
    exact (hSum.filter_mono ae_restrict_le).trans
      ((ae_restrict_mem hK.measurableSet).mono fun _ hy => hOnK hy)
  have hp (w : Word) : 1 ≤ p w := by
    rw [hP]
    exact canonExponent_ge_one m w
  have hOutJets (w : Word) (hw : w.length ≤ m) :
      MemLp (target w) (p w) μt ∧ (∀ n, MemLp (D w (out n)) (p w) μt) ∧
      Tendsto (fun n => eLpNorm (fun y => D w (out n) y - target w y) (p w) μt) atTop (𝓝 0) := by
    have hDeriv (n : ℕ) : D w (out n) = fun y => ∑ a, D w (take a (v n)) y := by
      simpa only [hD] using (ordered_sum (fun a => take a (v n)) (fun a => (hSmooth a n).1) w)
    refine ⟨memLp_finsetSum Finset.univ (fun a _ => (hBranchJets a w hw).1), ?_, ?_⟩
    · intro n
      rw [hDeriv n]
      exact memLp_finsetSum Finset.univ (fun a _ => (hBranchJets a w hw).2.1 n)
    · simpa only [hDeriv] using
        (norm_sum_converges (hp w) (fun a n => D w (take a (v n))) (fun a => g a w)
          (fun a => (hBranchJets a w hw).2.2))
  obtain ⟨C₀, hC₀, hZeroBound⟩ := compact_uniform_bound hK
    (fun n => (hOutSmooth n).continuous.continuousOn) (ht.mono hKQ) huK
  have hOutJets' (w : Word) (hw : w.length ≤ m) :
      MemLp (target w) (p w) μt ∧ (∀ n, MemLp (ordered w (out n)) (p w) μt) ∧
      Tendsto (fun n => eLpNorm (fun y => ordered w (out n) y - target w y) (p w) μt)
        atTop (𝓝 0) := by
    simpa only [hD] using hOutJets w hw
  obtain ⟨C₁, _, hJetBound⟩ := finite_jet_bounds (m := m) (p := p) (f := out)
    (g := target) hp hOutJets'
  let C := max C₀ C₁
  have hBound : ENNReal.ofReal C₁ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨out, target, C, hC₀.trans (le_max_left _ _),
    fun n => ⟨hOutSmooth n, hOutSupport n⟩, hOutZero, hOutRead, ?_,
    huK, hZeroTarget, ?_, ?_⟩
  · intro y hy
    exact ⟨(hZeroBound y hy).1.trans (le_max_left _ _),
      fun n => ((hZeroBound y hy).2 n).trans (le_max_left _ _)⟩
  · intro w hw
    obtain ⟨hg, hn, hconv⟩ := hOutJets w hw
    obtain ⟨hgb, hnb⟩ := hJetBound w hw
    refine ⟨hg, hgb.trans hBound, fun n => ⟨hn n, ?_⟩, hconv⟩
    rw [hD]
    exact (hnb n).trans hBound
  · intro ε hε
    obtain ⟨ℓ, hℓ⟩ := common_threshold (m := m) (p := p) (μ := μt) (f := out)
      (g := target) huK (fun w hw => (hOutJets' w hw).2.2) ε hε
    exact ⟨ℓ, fun n hn => by simpa only [hD] using hℓ n hn⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRecipientHasTheSameWeightedEndCutoffSequence
