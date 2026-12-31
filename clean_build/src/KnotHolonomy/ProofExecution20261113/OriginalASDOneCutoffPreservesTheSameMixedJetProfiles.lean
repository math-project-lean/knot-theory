import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldPartitionHasItsActualDiagonalJetBudgets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantGaugeJetsGiveTheirActualMixedOrderedProfiles

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOneCutoffPreservesTheSameMixedJetProfiles
universe u

private abbrev Coord := Model 4
private abbrev EndX := ASDWeightedGauge.EndModel
private abbrev Word := List (Fin 4)
private abbrev dir (i : Fin 4) : Coord := EuclideanSpace.single i (1 : ℝ)

open private StrongAt strongAt_difference strongAt_lower_exponent add_zero_strong
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndOrderedMultilinearTermsHaveStrongLimits
open private smooth_ordered_jets
  from KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits
open private BoundedWord
  from KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantGaugeJetsGiveTheirActualMixedOrderedProfiles

private abbrev delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Coord → F) (x : Coord) := fderiv ℝ f x (dir i)

private abbrev orderedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) (f : Coord → F) := w.foldr delta f

private abbrev splitWord (w : Word) : List (Word × Word) :=
  w.foldr (fun i L => L.map (fun q => (i::q.1,q.2)) ++ L.map (fun q => (q.1,i::q.2))) [([],[])]

private theorem split_lengths (w : Word) :
    ∀ q ∈ splitWord w, q.1.length + q.2.length = w.length := by
  induction w with
  | nil =>
    intro q hq
    have h : q = ([],[]) := List.mem_singleton.mp hq
    subst q
    rfl
  | cons i w ih =>
    intro q hq
    change q ∈ (splitWord w).map (fun q => (i::q.1,q.2)) ++
      (splitWord w).map (fun q => (q.1,i::q.2)) at hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have := ih r hr
      simp only [List.length_cons]
      omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have := ih r hr
      simp only [List.length_cons]
      omega

private theorem deriv_sums {ι : Type*} (L : List ι) (f : ι → Coord → EndX)
    (hf : ∀ q, ContDiff ℝ ∞ (f q)) :
    ContDiff ℝ ∞ (fun z => (L.map (fun q => f q z)).sum) ∧
      ∀ i, delta i (fun z => (L.map (fun q => f q z)).sum) =
        fun z => (L.map (fun q => delta i (f q) z)).sum := by
  induction L with
  | nil =>
    refine ⟨contDiff_const, fun i => ?_⟩
    funext z
    change fderiv ℝ (fun _ : Coord => (0 : EndX)) z (dir i) = 0
    simp
  | cons x L ih =>
    let g (z : Coord) := (L.map (fun q => f q z)).sum
    refine ⟨(hf x).add ih.1, fun i => ?_⟩
    funext z
    change fderiv ℝ (fun z => f x z + g z) z (dir i) =
      delta i (f x) z + (L.map (fun q => delta i (f q) z)).sum
    rw [fderiv_fun_add ((hf x).differentiable (by simp) z) (ih.1.differentiable (by simp) z), add_apply]
    exact congrArg (fun a : EndX => delta i (f x) z + a) (congrFun (ih.2 i) z)

/-- The two branches for each derivative occurrence retain list multiplicity. -/
private theorem ordered_leibniz (η : Coord → ℝ) (f : Coord → EndX)
    (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f) (w : Word) :
    orderedDeriv w (fun z => η z • f z) =
      fun z => ((splitWord w).map (fun q =>
        orderedDeriv q.1 η z • orderedDeriv q.2 f z)).sum := by
  induction w with
  | nil =>
    funext z
    simp [splitWord]
  | cons i w ih =>
    let L := splitWord w
    let F (q : Word × Word) (z : Coord) := orderedDeriv q.1 η z • orderedDeriv q.2 f z
    let f₁ (q : Word × Word) (z : Coord) :=
      delta i (orderedDeriv q.1 η) z • orderedDeriv q.2 f z
    let f₂ (q : Word × Word) (z : Coord) :=
      orderedDeriv q.1 η z • delta i (orderedDeriv q.2 f) z
    have hSm (q : Word × Word) : ContDiff ℝ ∞ (F q) :=
      (smooth_ordered_jets hη q.1).1.smul (smooth_ordered_jets hf q.2).1
    have hProd (q : Word × Word) (z : Coord) :
        delta i (F q) z = f₁ q z + f₂ q z := by
      change fderiv ℝ (fun z => orderedDeriv q.1 η z • orderedDeriv q.2 f z) z (dir i) = _
      rw [fderiv_fun_smul ((smooth_ordered_jets hη q.1).1.differentiable (by simp) z)
        ((smooth_ordered_jets hf q.2).1.differentiable (by simp) z), add_apply,
        ContinuousLinearMap.smulRight_apply]
      exact add_comm _ _
    change delta i (orderedDeriv w (fun z => η z • f z)) = _
    rw [ih, (deriv_sums L F hSm).2 i]
    funext z
    simp only [splitWord, List.foldr_cons, List.map_append, List.sum_append, List.map_map]
    change (L.map (fun q => delta i (F q) z)).sum =
      (L.map (fun q => f₁ q z)).sum + (L.map (fun q => f₂ q z)).sum
    simp only [hProd, List.sum_map_add]

private abbrev exponent (m : ℕ) (w : Word) : ℝ≥0∞ :=
  if w.length + 4 ≤ m then ∞ else if w.length + 2 ≤ m then 8 else
    if w.length + 1 ≤ m then 4 else 2

private theorem exponent_one_le (m : ℕ) (w : Word) : 1 ≤ exponent m w := by
  unfold exponent
  split_ifs <;> norm_num

private theorem exponent_reverse_length (m : ℕ) {a w : Word} (h : a.length ≤ w.length) :
    exponent m w ≤ exponent m a := by
  unfold exponent
  split_ifs <;> first | (exfalso; omega) | norm_num

private theorem one_uniform_reindex {v : ℕ → Coord → EndX} {u : Coord → EndX} {K : Set Coord}
    (hv : TendstoUniformlyOn v u atTop K) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ n, n ≤ N n) ∧
      ∀ n z, z ∈ K → ‖v (N n) z - u z‖ ≤ (1 / 2 : ℝ) ^ (n+2) := by
  have h (n : ℕ) : ∃ r : ℕ, ∀ j, r ≤ j → ∀ z ∈ K,
      ‖v j z - u z‖ ≤ (1 / 2 : ℝ) ^ (n+2) := by
    obtain ⟨r, hr⟩ := ((Metric.tendstoUniformlyOn_iff.mp hv) _ (by positivity :
      0 < (1 / 2 : ℝ) ^ (n+2))).exists_forall_of_atTop
    refine ⟨r, fun j hj z hz => ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact (hr j hj z hz).le
  choose d hd using h
  let N : ℕ → ℕ := Nat.rec (d 0) (fun n prev => max (d (n+1)) (prev+1))
  have hD (n : ℕ) : d n ≤ N n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hStep (n : ℕ) : N n + 1 ≤ N (n+1) := le_max_right _ _
  have hN (n : ℕ) : n ≤ N n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hStep n)
  exact ⟨N, strictMono_nat_of_lt_succ hStep, hN, fun n => hd n (N n) (hD n)⟩

private theorem cutoff_uniform_on {η : Coord → ℝ} {v : ℕ → Coord → EndX} {u : Coord → EndX}
    {K B : Set Coord} (hη : tsupport η ⊆ K) (hBound : ∀ z, 0 ≤ η z ∧ η z ≤ 1)
    (hv : TendstoUniformlyOn v u atTop K) :
    TendstoUniformlyOn (fun n z => η z • v n z) (fun z => η z • u z) atTop B := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hv) ε hε] with n hn
  intro z hz
  by_cases hs : z ∈ tsupport η
  · have hd := hn z (hη hs)
    rw [dist_comm, dist_eq_norm] at hd ⊢
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hBound z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hBound z).2).trans_lt hd
  · rw [image_eq_zero_of_notMem_tsupport hs, zero_smul, zero_smul, dist_self]
    exact hε



private theorem strong_bounded_scalar_mul {μ : Measure Coord} {p : ℝ≥0∞}
    {η : Coord → ℝ} (hη : Continuous η) (R : ℝ) (hBound : ∀ z, ‖η z‖ ≤ R)
    {v : ℕ → Coord → EndX} {u : Coord → EndX} (h : StrongAt μ p v u) :
    StrongAt μ p (fun n z => η z • v n z) (fun z => η z • u z) := by
  have hNorm (a : Coord → EndX) (z : Coord) : ‖η z • a z‖ ≤ R * ‖a z‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hBound z) (norm_nonneg _)
  have hMul {a : Coord → EndX} (ha : MemLp a p μ) : MemLp (fun z => η z • a z) p μ :=
    ha.of_le_mul (c := R) (hη.aestronglyMeasurable.smul ha.aestronglyMeasurable)
      (Eventually.of_forall (hNorm a))
  refine ⟨hMul h.1, fun n => hMul (h.2.1 n), ?_⟩
  have hScale : Tendsto (fun n => ENNReal.ofReal R *
      eLpNorm (fun z => v n z - u z) p μ) atTop (nhds 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h.2.2 (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScale (fun _ => bot_le) ?_
  intro n
  have heq : (fun z => η z • v n z - η z • u z) = fun z => η z • (v n z - u z) :=
    funext fun z => (smul_sub (η z) (v n z) (u z)).symm
  change eLpNorm (fun z => η z • v n z - η z • u z) p μ ≤
    ENNReal.ofReal R * eLpNorm (fun z => v n z - u z) p μ
  rw [heq]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hη.aestronglyMeasurable.smul ((h.2.1 n).aestronglyMeasurable.sub h.1.aestronglyMeasurable))
    (Eventually.of_forall (hNorm (fun z => v n z - u z))) p

private theorem strong_split_sum {ι : Type*} {μ : Measure Coord} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (L : List ι) (f : ι → ℕ → Coord → EndX) (g : ι → Coord → EndX)
    (h : ∀ i ∈ L, StrongAt μ p (f i) (g i)) :
    StrongAt μ p (fun n z => (L.map (fun i => f i n z)).sum)
      (fun z => (L.map (fun i => g i z)).sum) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  induction L with
  | nil =>
    refine ⟨MemLp.zero, fun n => MemLp.zero, ?_⟩
    change Tendsto (fun _ : ℕ => eLpNorm (fun _ : Coord => (0 : EndX) - 0) p μ) atTop (nhds 0)
    simp
  | cons i L ih =>
    have hi := h i List.mem_cons_self
    have hL := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨hi.1.add hL.1, fun n => (hi.2.1 n).add (hL.2.1 n), ?_⟩
    have he := (add_zero_strong hp (strongAt_difference hi) (strongAt_difference hL)).2.2
    simpa only [List.map_cons, List.sum_cons, Pi.zero_apply, sub_zero, add_sub_add_comm] using he

private theorem bounded_strong_profile {μ : Measure Coord} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Coord → EndX} {g : Coord → EndX} (h : StrongAt μ p f g) :
    ∃ C : ℝ, 1 ≤ C ∧ eLpNorm g p μ ≤ ENNReal.ofReal C ∧
      ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C := by
  let a (n : ℕ) := (h.2.1 n).toLp (f n)
  let b := h.1.toLp g
  have ht : Tendsto a atTop (nhds b) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f h.2.1 g h.1).mpr h.2.2
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto a ht).exists_norm_le
  let C := max 1 (max R ‖b‖)
  have hb : eLpNorm g p μ = ENNReal.ofReal ‖b‖ := by
    change eLpNorm g p μ = ENNReal.ofReal ‖h.1.toLp g‖
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal h.1.eLpNorm_ne_top]
  have ha (n : ℕ) : eLpNorm (f n) p μ = ENNReal.ofReal ‖a n‖ := by
    change eLpNorm (f n) p μ = ENNReal.ofReal ‖(h.2.1 n).toLp (f n)‖
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (h.2.1 n).eLpNorm_ne_top]
  refine ⟨C, le_max_left _ _, ?_, ?_⟩
  · rw [hb]
    exact ENNReal.ofReal_le_ofReal ((le_max_right R ‖b‖).trans (le_max_right 1 _))
  · intro n
    rw [ha]
    exact ENNReal.ofReal_le_ofReal
      ((hR (a n) ⟨n,rfl⟩).trans ((le_max_left R ‖b‖).trans (le_max_right 1 _)))

private theorem weighted_word_profile {μ : Measure Coord} [IsFiniteMeasure μ]
    {m : ℕ} {η : Coord → ℝ} (hη : ContDiff ℝ ∞ η) (hK : HasCompactSupport η)
    {v : ℕ → Coord → EndX} (hv : ∀ n, ContDiff ℝ ∞ (v n))
    {jet : Word → Coord → EndX}
    (h : ∀ w, w.length ≤ m → StrongAt μ (exponent m w) (fun n => orderedDeriv w (v n)) (jet w))
    (w : Word) (hw : w.length ≤ m) :
    StrongAt μ (exponent m w) (fun n => orderedDeriv w (fun z => η z • v n z))
      (fun z => ((splitWord w).map (fun q => orderedDeriv q.1 η z • jet q.2 z)).sum) := by
  have hSingle (q : Word × Word) (hq : q ∈ splitWord w) :
      StrongAt μ (exponent m w) (fun n z => orderedDeriv q.1 η z • orderedDeriv q.2 (v n) z)
        (fun z => orderedDeriv q.1 η z • jet q.2 z) := by
    have hLen : q.2.length ≤ w.length := by
      have hq' := split_lengths w q hq
      omega
    have hd := smooth_ordered_jets hη q.1
    have hComp : HasCompactSupport (orderedDeriv q.1 η) :=
      hK.of_isClosed_subset (isClosed_tsupport _) hd.2
    obtain ⟨R, hR⟩ := hd.1.continuous.bounded_above_of_compact_support hComp
    have hLow := strongAt_lower_exponent (lt_of_lt_of_le zero_lt_one (exponent_one_le m w))
      (exponent_reverse_length m hLen) (h q.2 (hLen.trans hw))
    exact strong_bounded_scalar_mul hd.1.continuous R hR hLow
  have hSum := strong_split_sum (exponent_one_le m w) (splitWord w)
    (fun q n z => orderedDeriv q.1 η z • orderedDeriv q.2 (v n) z)
    (fun q z => orderedDeriv q.1 η z • jet q.2 z) hSingle
  have hEq (n : ℕ) := ordered_leibniz η (v n) hη (hv n) w
  simpa only [hEq] using hSum



theorem the_original_smooth_scalar_cutoff_preserves_mixed_profiles_with_one_countable_uniform_subsequence :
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
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let m := S.order;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Word := List (Fin 4);
  let D := fun (w : Word) (f : Z → X) =>
    w.foldr (fun i g x => fderiv ℝ g x (d i)) f;
  let D₀ := fun (w : Word) (f : Z → ℝ) =>
    w.foldr (fun i g x => fderiv ℝ g x (d i)) f;
  let split := fun (w : Word) => w.foldr
    (fun i (ws : List (Word × Word)) =>
      ws.map (fun v => (i :: v.1, v.2)) ++ ws.map (fun v => (v.1, i :: v.2))) [([], [])];
  let p := fun (w : Word) =>
    (if w.length + 4 ≤ m then ∞ else if w.length + 2 ≤ m then 8 else
      if w.length + 1 ≤ m then 4 else 2 : ℝ≥0∞);
  4 ≤ m →
  ∀ (μ : ℕ → Measure Z) (B : ℕ → Set Z) (K : ℕ → Set Z),
    (∀ i, μ i Set.univ < (⊤ : ℝ≥0∞) ∧ μ i (B i)ᶜ = 0 ∧ IsOpen (B i) ∧
      IsCompact (K i) ∧ K i ⊆ B i) →
  ∀ (η : ℕ → Z → ℝ),
    (∀ i, ContDiff ℝ ∞ (η i) ∧ tsupport (η i) ⊆ K i ∧ (∀ z, 0 ≤ η i z ∧ η i z ≤ 1)) →
  ∀ (v : ℕ → ℕ → Z → X) (u : ℕ → Z → X) (jet : ℕ → Word → Z → X),
    (∀ i n, ContDiff ℝ ∞ (v i n)) →
    (∀ i, ContinuousOn (u i) (B i) ∧ TendstoUniformlyOn (v i) (u i) atTop (K i) ∧
      (jet i [] =ᵐ[μ i] u i)) →
    (∀ i (w : Word), w.length ≤ m → MemLp (jet i w) (p w) (μ i) ∧
      (∀ n, MemLp (D w (v i n)) (p w) (μ i)) ∧
      Tendsto (fun n => eLpNorm (fun z => D w (v i n) z - jet i w z) (p w) (μ i)) atTop (nhds 0)) →
    ∃ (N : ℕ → ℕ → ℕ) (C : ℕ → ℝ),
      (∀ i, StrictMono (N i)) ∧ (∀ i n, n ≤ N i n) ∧ (∀ i, 1 ≤ C i) ∧
      let cut := fun i n z => η i z • v i (N i n) z;
      let target := fun i (w : Word) z =>
        ((split w).map (fun q => D₀ q.1 (η i) z • jet i q.2 z)).sum;
      (∀ i n z, z ∈ K i → ‖v i (N i n) z - u i z‖ ≤ (1/2 : ℝ) ^ (n+2)) ∧
      (∀ i n, ContDiff ℝ ∞ (cut i n) ∧ HasCompactSupport (cut i n) ∧ tsupport (cut i n) ⊆ K i) ∧
      (∀ i n z, z ∉ tsupport (η i) → cut i n z = 0) ∧
      (∀ i, TendstoUniformlyOn (cut i) (fun z => η i z • u i z) atTop (B i) ∧
        (target i [] =ᵐ[μ i] fun z => η i z • u i z)) ∧
      ∀ i (w : Word), w.length ≤ m →
        (∀ n z, D w (cut i n) z =
          ((split w).map (fun q => D₀ q.1 (η i) z • D q.2 (v i (N i n)) z)).sum) ∧
        (∀ z, z ∉ tsupport (η i) → target i w z = 0 ∧ ∀ n, D w (cut i n) z = 0) ∧
        MemLp (target i w) (p w) (μ i) ∧ eLpNorm (target i w) (p w) (μ i) ≤ ENNReal.ofReal (C i) ∧
        (∀ n, MemLp (D w (cut i n)) (p w) (μ i) ∧ eLpNorm (D w (cut i n)) (p w) (μ i) ≤ ENNReal.ofReal (C i)) ∧
        Tendsto (fun n => eLpNorm (fun z => D w (cut i n) z - target i w z) (p w) (μ i)) atTop (nhds 0) := by
  classical
  intro K₀ disk ν omega S
  dsimp only
  intro hm μ B K hPhys η hη v u jet hv hu hMix
  let m := S.order
  have hPick (i : ℕ) : ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ n, n ≤ N n) ∧
      ∀ n z, z ∈ K i → ‖v i (N n) z - u i z‖ ≤ (1 / 2 : ℝ) ^ (n+2) :=
    one_uniform_reindex (hu i).2.1
  choose N hN hId hUnweighted using hPick
  let cut (i n : ℕ) (z : Coord) : EndX := η i z • v i (N i n) z
  let target (i : ℕ) (w : Word) (z : Coord) : EndX :=
    ((splitWord w).map (fun q => orderedDeriv q.1 (η i) z • jet i q.2 z)).sum
  have hEtaC (i : ℕ) : HasCompactSupport (η i) :=
    (hPhys i).2.2.2.1.of_isClosed_subset (isClosed_tsupport _) (hη i).2.1
  have hCutSupp (i n : ℕ) : tsupport (cut i n) ⊆ tsupport (η i) :=
    tsupport_smul_subset_left (η i) (v i (N i n))
  have hCut (i n : ℕ) : ContDiff ℝ ∞ (cut i n) ∧ HasCompactSupport (cut i n) ∧
      tsupport (cut i n) ⊆ K i :=
    ⟨(hη i).1.smul (hv i _),
      (hEtaC i).of_isClosed_subset (isClosed_tsupport _) (hCutSupp i n),
      (hCutSupp i n).trans (hη i).2.1⟩
  have hCutPointwise (i n : ℕ) (z : Coord) (hz : z ∉ tsupport (η i)) : cut i n z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hCutSupp i n h))
  have hSubUniform (i : ℕ) : TendstoUniformlyOn (fun n => v i (N i n)) (u i) atTop (K i) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact (hN i).tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp (hu i).2.1) ε hε)
  have hUniform (i : ℕ) :
      TendstoUniformlyOn (cut i) (fun z => η i z • u i z) atTop (B i) ∧
      (target i [] =ᵐ[μ i] fun z => η i z • u i z) := by
    refine ⟨cutoff_uniform_on (hη i).2.1 (hη i).2.2 (hSubUniform i), ?_⟩
    filter_upwards [(hu i).2.2] with z hz
    simp [target,splitWord,hz]
  have hStrong (i : ℕ) (w : Word) (hw : w.length ≤ m) :
      StrongAt (μ i) (exponent m w) (fun n => orderedDeriv w (cut i n)) (target i w) := by
    let _ : IsFiniteMeasure (μ i) := ⟨(hPhys i).1⟩
    apply weighted_word_profile (hη i).1 (hEtaC i) (fun n => hv i (N i n))
      (jet := jet i) ?_ w hw
    intro a ha
    obtain ⟨hLim,hApp,hT⟩ := hMix i a ha
    exact ⟨hLim, fun n => hApp (N i n), hT.comp (hN i).tendsto_atTop⟩
  have hLeibniz (i : ℕ) (w : Word) (n : ℕ) (z : Coord) :
      orderedDeriv w (cut i n) z =
        ((splitWord w).map (fun q =>
          orderedDeriv q.1 (η i) z • orderedDeriv q.2 (v i (N i n)) z)).sum :=
    congrFun (ordered_leibniz (η i) (v i (N i n)) (hη i).1 (hv i (N i n)) w) z
  have hZero (i : ℕ) (w : Word) (z : Coord) (hz : z ∉ tsupport (η i)) :
      target i w z = 0 ∧ ∀ n, orderedDeriv w (cut i n) z = 0 := by
    have hL (a : Word) : orderedDeriv a (η i) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz ((smooth_ordered_jets (hη i).1 a).2 h))
    refine ⟨?_,fun n => image_eq_zero_of_notMem_tsupport
      (fun h => hz (hCutSupp i n ((smooth_ordered_jets (hCut i n).1 w).2 h)))⟩
    simp [target,hL]
  let _ : Fintype (BoundedWord m) := Fintype.ofFinite _
  have hBudget (i : ℕ) : ∃ R : ℝ, 1 ≤ R ∧
      ∀ w : Word, w.length ≤ m →
        eLpNorm (target i w) (exponent m w) (μ i) ≤ ENNReal.ofReal R ∧
        ∀ n, eLpNorm (orderedDeriv w (cut i n)) (exponent m w) (μ i) ≤ ENNReal.ofReal R := by
    have hEach (a : BoundedWord m) : ∃ C : ℝ, 1 ≤ C ∧
        eLpNorm (target i a.1) (exponent m a.1) (μ i) ≤ ENNReal.ofReal C ∧
        ∀ n, eLpNorm (orderedDeriv a.1 (cut i n)) (exponent m a.1) (μ i) ≤ ENNReal.ofReal C := by
      let _ : Fact (1 ≤ exponent m a.1) := ⟨exponent_one_le m a.1⟩
      exact bounded_strong_profile (hStrong i a.1 a.2)
    choose C hC using hEach
    let R := 1 + ∑ a : BoundedWord m, C a
    have hNonneg (a : BoundedWord m) : 0 ≤ C a := zero_le_one.trans (hC a).1
    refine ⟨R,le_add_of_nonneg_right (Finset.sum_nonneg (fun a _ => hNonneg a)),?_⟩
    intro w hw
    let a : BoundedWord m := ⟨w,hw⟩
    have hcR : C a ≤ R := by
      have hSum : C a ≤ ∑ b : BoundedWord m, C b :=
        Finset.single_le_sum (fun b _ => hNonneg b) (Finset.mem_univ a)
      exact hSum.trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨(hC a).2.1.trans (ENNReal.ofReal_le_ofReal hcR),
      fun n => ((hC a).2.2 n).trans (ENNReal.ofReal_le_ofReal hcR)⟩
  choose C hC hBound using hBudget
  refine ⟨N,C,hN,hId,hC,hUnweighted,hCut,hCutPointwise,hUniform,?_⟩
  intro i w hw
  have h := hStrong i w hw
  obtain ⟨hT,hV,hConv⟩ := h
  obtain ⟨hTB,hVB⟩ := hBound i w hw
  exact ⟨hLeibniz i w,hZero i w,hT,hTB,fun n => ⟨hV n,hVB n⟩,hConv⟩



end KnotHolonomy.ProofExecution20261113.OriginalASDOneCutoffPreservesTheSameMixedJetProfiles
