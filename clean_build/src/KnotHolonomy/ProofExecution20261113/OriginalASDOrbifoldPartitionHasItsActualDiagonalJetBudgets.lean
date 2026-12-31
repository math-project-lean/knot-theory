import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldPartitionHasItsActualDiagonalJetBudgets
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  0 < ν → S.GeometryConditions →
  let SmoothLift := fun (b : M → ℝ) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      ContDiffOn ℝ ∞ (b ∘ Φ) U ∧
        ∀ a : ℤ, Set.EqOn ((b ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (b ∘ Φ) U;
  let V := Model 4;
  let Ω : Set M := Set.univ;
  ∀ (L : P → V ≃L[ℝ] V) (rOrd : P → ℝ) (rAxis : Completion.Surface disk → ℝ),
    (∀ a : P, 0 < rOrd a) → (∀ s : Completion.Surface disk, 0 < rAxis s) →
      let RegularWindow := fun (W : Set M) =>
        ∃ (a : P) (r : ℝ), a.val ∈ Ω ∧ 0 < r ∧ r < rOrd a ∧
          let c := extChartAt (𝓡 4) a;
          let coord := fun z : V => c a + L a z;
          let qMap := fun z : V => c.symm (coord z);
          let shell := Metric.closedBall (0 : V) r;
          let ball := Metric.ball (0 : V) r;
          shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
          W = (Subtype.val : P → M) '' (qMap '' ball) ∧
          IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
          (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω ∧
          ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
            let β := fun q : P => f q.val;
            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball;
      let AxisWindow := fun (W : Set M) =>
        ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω ∧
          0 < r ∧ r < rAxis s ∧
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Φ := ASDGeometry.uniformizingMap G ν C.chart;
          let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
          let shell := Metric.closedBall x₀ r;
          let ball := Metric.ball x₀ r;
          x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
          (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
          shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω ∧
          (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
          (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
          ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
            SmoothLift f →
            ∃ χ : V → ℝ,
              ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
              (∀ z ∈ U, χ z = f (Φ z)) ∧
              (∀ z ∉ U, χ z = 0) ∧
              (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z);
      ∃ (W : ℕ → Set M) (η : ℕ → M → ℝ),
        LocallyFinite W ∧
        (∀ i, IsOpen (W i) ∧ IsCompact (closure (W i)) ∧
          (W i = ∅ ∨ RegularWindow (W i) ∨ AxisWindow (W i))) ∧
        (⋃ i, W i) = Set.univ ∧
        LocallyFinite (fun i => tsupport (η i)) ∧
        (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η i) ∧ HasCompactSupport (η i) ∧
          tsupport (η i) ⊆ W i ∧ (∀ q : M, 0 ≤ η i q ∧ η i q ≤ 1) ∧ SmoothLift (η i)) ∧
        (∀ q : M, ∑ᶠ i, η i q = 1) ∧
        (∀ (s : Completion.Surface disk) (z : V),
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Φ := ASDGeometry.uniformizingMap G ν C.chart;
          z ∈ U →
          ∃ J₀ : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ i ∉ J₀, η i (Φ y) = 0) ∧
        ∃ I J : ℕ → Finset ℕ,
          (∀ i j, i ∈ I j ↔ (tsupport (η i) ∩ closure (W j)).Nonempty) ∧
          (∀ i j, j ∈ J i ↔ i ∈ I j) ∧
          (∀ j q, q ∈ W j → ∑ i ∈ I j, η i q = 1) ∧
          let X := ASDWeightedGauge.EndModel;
          let dir := fun k : Fin 4 => EuclideanSpace.single k (1 : ℝ);
          let D := fun (k : Fin 4) (f : V → X) z => fderiv ℝ f z (dir k);
          let Dword := fun (word : List (Fin 4)) (f : V → X) => word.foldr D f;
          ∀ (Q : ℕ → Set V) (qMap : ℕ → V → M) (μ : ℕ → Measure V),
            (∀ j, IsOpen (Q j) ∧ ContinuousOn (qMap j) (Q j) ∧ MapsTo (qMap j) (Q j) (W j)) →
          let νm := fun j => (μ j).restrict (Q j);
          ∀ (m : ℕ), 4 ≤ m →
            let exponent : List (Fin 4) → ℝ≥0∞ := fun word =>
              if word.length + 4 ≤ m then ∞ else if word.length + 2 ≤ m then 8 else
                if word.length + 1 ≤ m then 4 else 2;
            ∀ (u : ℕ → V → X), (∀ j z, z ∈ Q j → ‖u j z‖ ≤ 1) →
            ∀ (v : ℕ → ℕ → ℕ → V → X) (lim : ℕ → ℕ → List (Fin 4) → V → X),
              (∀ i j n, ContDiff ℝ ∞ (v i j n)) →
              (∀ i j n z, z ∈ Q j → qMap j z ∉ tsupport (η i) → v i j n z = 0) →
              (∀ i j, TendstoUniformlyOn (v i j) (fun z => η i (qMap j z) • u j z) atTop (Q j)) →
              (∀ i j word, word.length ≤ m →
                MemLp (lim i j word) (exponent word) (νm j) ∧
                (∀ n, MemLp (Dword word (v i j n)) (exponent word) (νm j)) ∧
                Tendsto (fun n => eLpNorm (fun z => Dword word (v i j n) z - lim i j word z)
                  (exponent word) (νm j)) atTop (nhds 0)) →
            ∀ (ε δ : ℕ → ℝ), (∀ n, 0 < ε n) → Antitone ε → Tendsto ε atTop (nhds 0) →
              (∀ j, 0 < δ j) → Summable δ →
              ∃ (select : ℕ → ℕ → ℕ) (raw : ℕ → ℕ → V → X)
                (jet : ℕ → List (Fin 4) → V → X) (B : ℕ → ℝ),
                (∀ i, Monotone (select i)) ∧ (∀ i n, n ≤ select i n) ∧ (∀ j, 1 ≤ B j) ∧
                (∀ j n z, raw j n z = ∑ i ∈ I j, v i j (select i n) z) ∧
                (∀ j word z, jet j word z = ∑ i ∈ I j, lim i j word z) ∧
                (∀ j n, ContDiff ℝ ∞ (raw j n)) ∧
                (∀ j n z, z ∈ Q j → ‖raw j n z - u j z‖ ≤ ε n * δ j ∧ ‖raw j n z‖ ≤ B j) ∧
                (∀ j, TendstoUniformlyOn (raw j) (u j) atTop (Q j)) ∧
                (∀ j, (fun z => jet j [] z) =ᵐ[νm j] u j) ∧
                (∀ j n word z, Dword word (raw j n) z = ∑ i ∈ I j,
                  Dword word (v i j (select i n)) z) ∧
                (∀ j n word, word.length ≤ m →
                  MemLp (jet j word) (exponent word) (νm j) ∧
                  MemLp (Dword word (raw j n)) (exponent word) (νm j) ∧
                  eLpNorm (Dword word (raw j n)) (exponent word) (νm j) ≤ ENNReal.ofReal (B j) ∧
                  eLpNorm (fun z => Dword word (raw j n) z - jet j word z) (exponent word) (νm j) ≤
                    ENNReal.ofReal (ε n * δ j)) ∧
                ∀ j N n n', N ≤ n → N ≤ n' →
                  (∀ z ∈ Q j, ‖raw j n z - raw j n' z‖ ≤ 2 * ε N * δ j) ∧
                  ∀ word, word.length ≤ m →
                    eLpNorm (fun z => Dword word (raw j n) z - Dword word (raw j n') z)
                      (exponent word) (νm j) ≤ ENNReal.ofReal (2 * ε N * δ j)


private theorem finiteOverlaps {M : Type*} [TopologicalSpace M]
    {W : ℕ → Set M} {η : ℕ → M → ℝ} (hW : LocallyFinite W)
    (hWC : ∀ j, IsCompact (closure (W j))) (hη : LocallyFinite (fun i => tsupport (η i)))
    (hηC : ∀ i, HasCompactSupport (η i)) (hSum : ∀ q : M, ∑ᶠ i, η i q = 1) :
    ∃ I J : ℕ → Finset ℕ,
      (∀ i j, i ∈ I j ↔ (tsupport (η i) ∩ closure (W j)).Nonempty) ∧
      (∀ i j, j ∈ J i ↔ i ∈ I j) ∧
      ∀ j q, q ∈ W j → ∑ i ∈ I j, η i q = 1 := by
  classical
  let finI (j : ℕ) := hη.finite_nonempty_inter_compact (hWC j)
  let finJ (i : ℕ) := hW.closure.finite_nonempty_inter_compact (hηC i)
  let I (j : ℕ) := (finI j).toFinset
  let J (i : ℕ) := (finJ i).toFinset
  have hI (i j : ℕ) : i ∈ I j ↔ (tsupport (η i) ∩ closure (W j)).Nonempty :=
    (finI j).mem_toFinset
  refine ⟨I, J, hI, ?_, ?_⟩
  · intro i j
    rw [hI, show j ∈ J i ↔ (closure (W j) ∩ tsupport (η i)).Nonempty from (finJ i).mem_toFinset,
      inter_comm]
  · intro j q hq
    have hSupp : Function.support (fun i => η i q) ⊆ (I j : Set ℕ) := by
      intro i hi
      exact (hI i j).2 ⟨q, subset_tsupport (η i) hi, subset_closure hq⟩
    rw [← finsum_eq_sum_of_support_subset _ hSupp]
    exact hSum q

private abbrev Space := Model 4
private abbrev Value := ASDWeightedGauge.EndModel
private abbrev Word := List (Fin 4)
private abbrev direction (i : Fin 4) : Space := EuclideanSpace.single i 1
private abbrev derivative (i : Fin 4) (f : Space → Value) (x : Space) :=
  fderiv ℝ f x (direction i)
private abbrev ordered (word : Word) (f : Space → Value) : Space → Value :=
  word.foldr derivative f

private def wordsThrough (m : ℕ) : Finset Word :=
  (Finset.range (m + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin 4)).image List.ofFn

private theorem mem_wordsThrough {m : ℕ} {word : Word} :
    word ∈ wordsThrough m ↔ word.length ≤ m := by
  classical
  rw [wordsThrough, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hw⟩
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hw
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro hw
    exact ⟨word.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hw),
      Finset.mem_image.mpr ⟨word.get, Finset.mem_univ _, List.ofFn_get word⟩⟩

private theorem ordered_smooth {f : Space → Value} (hf : ContDiff ℝ ∞ f) :
    ∀ word, ContDiff ℝ ∞ (ordered word f) := by
  intro word
  induction word with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

private theorem ordered_finsetSum {s : Finset ℕ} {f : ℕ → Space → Value}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ∀ word, ordered word (fun z => ∑ i ∈ s, f i z) =
      fun z => ∑ i ∈ s, ordered word (f i) z := by
  intro word
  induction word with
  | nil => rfl
  | cons i w ih =>
    change derivative i (ordered w (fun z => ∑ j ∈ s, f j z)) =
      (fun z => ∑ j ∈ s, derivative i (ordered w (f j)) z)
    rw [ih]
    funext z
    change fderiv ℝ (fun x => ∑ j ∈ s, ordered w (f j) x) z (direction i) = _
    rw [fderiv_fun_sum (fun j hj => (ordered_smooth (hf j hj) w).differentiable (by simp) z),
      _root_.sum_apply]

private theorem ae_eq_of_uniform_and_top_error {Q : Set Space} (hQ : MeasurableSet Q)
    {M : Measure Space} {f : ℕ → Space → Value} {a b : Space → Value}
    (hUa : TendstoUniformlyOn f a atTop Q)
    (hLp : Tendsto (fun n => eLpNorm (fun z => f n z - b z) ∞ (M.restrict Q))
      atTop (𝓝 0)) :
    b =ᵐ[M.restrict Q] a := by
  have hBound (n : ℕ) : ∀ᵐ z ∂M.restrict Q,
      ‖f n z - b z‖ₑ ≤ eLpNorm (fun z => f n z - b z) ∞ (M.restrict Q) :=
    (ae_le_eLpNormEssSup (f := fun z => f n z - b z) (μ := M.restrict Q)).mono
      (fun z hz => hz.trans eLpNormEssSup_le_eLpNorm_top)
  filter_upwards [ae_restrict_mem hQ, ae_all_iff.2 hBound] with z hz hzNorm
  have hAt : Tendsto (fun n => f n z) atTop (𝓝 (b z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
    filter_upwards [hLp.eventually_lt_const hε'] with n hn
    have hNorm : ‖f n z - b z‖ₑ < ENNReal.ofReal ε := (hzNorm n).trans_lt hn
    rw [dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by simpa only [ofReal_norm] using hNorm)
  exact tendsto_nhds_unique hAt (hUa.tendsto_at hz)

private theorem commonMonotoneIndex {J : ℕ → Finset ℕ} {R : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ i n, ∀ᶠ k in atTop, ∀ j ∈ J i, R i j n k) :
    ∃ select : ℕ → ℕ → ℕ,
      (∀ i, Monotone (select i)) ∧ (∀ i n, n ≤ select i n) ∧
      ∀ i j n, j ∈ J i → R i j n (select i n) := by
  classical
  have hThreshold (i n : ℕ) :
      ∃ t : ℕ, ∀ k, t ≤ k → ∀ j ∈ J i, R i j n k :=
    Filter.eventually_atTop.1 (h i n)
  choose threshold hTail using hThreshold
  let select (i n : ℕ) := (Finset.range (n + 1)).sup (fun k => max k (threshold i k))
  have hIndex (i n : ℕ) : max n (threshold i n) ≤ select i n :=
    Finset.le_sup (f := fun k => max k (threshold i k)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  refine ⟨select, ?_, fun i n => (le_max_left _ _).trans (hIndex i n), ?_⟩
  · intro i a b hab
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))
  · intro i j n hj
    exact hTail i n (select i n) ((le_max_right _ _).trans (hIndex i n)) j hj

private def share (s : Finset ℕ) (b : ℝ) : ℝ :=
  b / ((max 1 s.card : ℕ) : ℝ)

private theorem share_pos (s : Finset ℕ) {b : ℝ} (hb : 0 < b) :
    0 < share s b := by
  have hn : 0 < max 1 s.card := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact div_pos hb (by exact_mod_cast hn)

private theorem sum_share_le (s : Finset ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∑ _i ∈ s, share s b) ≤ b := by
  have hn : 0 < max 1 s.card := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hCast : (0 : ℝ) < ((max 1 s.card : ℕ) : ℝ) := by exact_mod_cast hn
  rw [Finset.sum_const, nsmul_eq_mul, share, ← mul_div_assoc, div_le_iff₀ hCast, mul_comm b]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (le_max_right 1 s.card)) hb




private theorem norm_finsetSum_sub_le {s : Finset ℕ} {a b : ℕ → Value} {e : ℝ}
    (h : ∀ i ∈ s, ‖a i - b i‖ ≤ e) :
    ‖(∑ i ∈ s, a i) - (∑ i ∈ s, b i)‖ ≤ ∑ _i ∈ s, e := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

private theorem eLpNorm_finsetSum_sub_le {s : Finset ℕ} {a b : ℕ → Space → Value}
    {p : ℝ≥0∞} {M : Measure Space} (hp : 1 ≤ p) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ s, eLpNorm (fun z => a i z - b i z) p M ≤ ENNReal.ofReal e) :
    eLpNorm (fun z => (∑ i ∈ s, a i z) - ∑ i ∈ s, b i z) p M ≤
      ENNReal.ofReal (∑ _i ∈ s, e) := by
  have hSum : (fun z => (∑ i ∈ s, a i z) - ∑ i ∈ s, b i z) =
      ∑ i ∈ s, (fun z => a i z - b i z) := by
    funext z
    rw [Finset.sum_apply, Finset.sum_sub_distrib]
  rw [hSum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => he)]
  exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum h)

private theorem eLpNorm_sub_le_through {a b c : Space → Value} {p : ℝ≥0∞}
    {M : Measure Space} (hp : 1 ≤ p) :
    eLpNorm (fun z => a z - c z) p M ≤
      eLpNorm (fun z => a z - b z) p M + eLpNorm (fun z => c z - b z) p M := by
  have hSum : (fun z => a z - c z) = (fun z => a z - b z) + (fun z => b z - c z) := by
    funext z
    simp only [Pi.add_apply]
    abel
  have hNeg : (fun z => b z - c z) = -(fun z => c z - b z) := by
    funext z
    simp only [Pi.neg_apply, neg_sub]
  rw [hSum, hNeg]
  exact (eLpNorm_add_le hp).trans (by rw [eLpNorm_neg])

private theorem weightedPartitionSum {M : Type*} {η : ℕ → M → ℝ} {q : M}
    {s : Finset ℕ} (h : ∑ i ∈ s, η i q = 1) (u : Value) :
    (∑ i ∈ s, η i q • u) = u := by
  rw [← Finset.sum_smul, h, one_smul]

set_option linter.style.haveILetI false in
theorem the_same_actual_orbifold_partition_has_a_common_chartwise_jet_diagonal :
    expectedType := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro hν hGeom SmoothLift V Ω L rOrd rAxis hOrdRadius hAxisRadius RegularWindow AxisWindow
  obtain ⟨W, η, hW, hWindows, hCover, hηFinite, hη, hUnity, hGerm⟩ :=
    OriginalASDAmbientHasOneCountableOrbifoldPartition.the_same_original_ambient_has_one_countable_locally_finite_orbifold_partition
      S hν hGeom L rOrd rAxis hOrdRadius hAxisRadius
  refine ⟨W, η, hW, hWindows, hCover, hηFinite, hη, hUnity, hGerm, ?_⟩
  obtain ⟨I, J, hI, hJ, hUnityI⟩ := finiteOverlaps hW (fun j => (hWindows j).2.1)
    hηFinite (fun i => (hη i).2.1) hUnity
  refine ⟨I, J, hI, hJ, hUnityI, ?_⟩
  intro X dir D Dword Q qMap μ hMap νm m hm exponent u hu v lim hvSmooth hvZero hvUniform
    hLp ε δ hε hεAnti hεT hδ hδSum

  let budget (j n : ℕ) : ℝ := ε n * δ j
  let piece (j n : ℕ) : ℝ := share (I j) (budget j n)
  have hBudget (j n : ℕ) : 0 < budget j n := mul_pos (hε n) (hδ j)
  have hPiece (j n : ℕ) : 0 < piece j n := share_pos (I j) (hBudget j n)
  have hSumPiece (j n : ℕ) : (∑ _i ∈ I j, piece j n) ≤ budget j n :=
    sum_share_le (I j) (hBudget j n).le
  have hP (word : Word) : (1 : ℝ≥0∞) ≤ exponent word := by
    change 1 ≤ (if word.length + 4 ≤ m then (⊤ : ℝ≥0∞) else
      if word.length + 2 ≤ m then 8 else if word.length + 1 ≤ m then 4 else 2)
    split_ifs <;> norm_num

  let ready (i j n k : ℕ) : Prop :=
    (∀ z ∈ Q j, ‖v i j k z - η i (qMap j z) • u j z‖ ≤ piece j n) ∧
    ∀ word : Word, word.length ≤ m →
      eLpNorm (fun z => Dword word (v i j k) z - lim i j word z)
        (exponent word) (νm j) ≤ ENNReal.ofReal (piece j n)
  have hReady (i n : ℕ) : ∀ᶠ k in atTop, ∀ j ∈ J i, ready i j n k := by
    apply (eventually_all_finset (J i)).2
    intro j hj
    have hUnif : ∀ᶠ k in atTop, ∀ z ∈ Q j,
        ‖v i j k z - η i (qMap j z) • u j z‖ ≤ piece j n := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hvUniform i j) _ (hPiece j n)]
        with k hk z hz
      exact (by simpa only [dist_comm, dist_eq_norm] using hk z hz :
        ‖v i j k z - η i (qMap j z) • u j z‖ < piece j n).le
    have hLpWords : ∀ᶠ k in atTop, ∀ word ∈ wordsThrough m,
        eLpNorm (fun z => Dword word (v i j k) z - lim i j word z)
          (exponent word) (νm j) ≤ ENNReal.ofReal (piece j n) := by
      apply (eventually_all_finset (wordsThrough m)).2
      intro word hw
      exact ((hLp i j word (mem_wordsThrough.mp hw)).2.2.eventually_lt_const
        (ENNReal.ofReal_pos.2 (hPiece j n))).mono (fun k hk => hk.le)
    filter_upwards [hUnif, hLpWords] with k hkUniform hkWords
    exact ⟨hkUniform, fun word hw => hkWords word (mem_wordsThrough.mpr hw)⟩
  obtain ⟨select, hMonotone, hIndex, hChosen⟩ := commonMonotoneIndex hReady
  have hLocal (j n i : ℕ) (hi : i ∈ I j) : ready i j n (select i n) :=
    hChosen i j n ((hJ i j).2 hi)

  let raw (j n : ℕ) (z : V) := ∑ i ∈ I j, v i j (select i n) z
  let jet (j : ℕ) (word : Word) (z : V) := ∑ i ∈ I j, lim i j word z
  have hRawSmooth (j n : ℕ) : ContDiff ℝ ∞ (raw j n) :=
    ContDiff.sum (fun i _ => hvSmooth i j (select i n))
  have hRawDeriv (j n : ℕ) (word : Word) (z : V) :
      Dword word (raw j n) z = ∑ i ∈ I j, Dword word (v i j (select i n)) z :=
    congrFun (ordered_finsetSum (s := I j) (fun i _ => hvSmooth i j (select i n)) word) z
  have hTarget (j : ℕ) (z : V) (hz : z ∈ Q j) :
      (∑ i ∈ I j, η i (qMap j z) • u j z) = u j z :=
    weightedPartitionSum (hUnityI j _ ((hMap j).2.2 hz)) (u j z)
  have hRawError (j n : ℕ) (z : V) (hz : z ∈ Q j) :
      ‖raw j n z - u j z‖ ≤ budget j n := by
    rw [← hTarget j z hz]
    exact (norm_finsetSum_sub_le
      (fun i hi => (hLocal j n i hi).1 z hz)).trans (hSumPiece j n)

  have hRawUnif (j : ℕ) : TendstoUniformlyOn (raw j) (u j) atTop (Q j) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e he
    have hT : Tendsto (budget j) atTop (𝓝 0) := by
      simpa only [budget, zero_mul] using hεT.mul_const (δ j)
    filter_upwards [hT.eventually_lt_const he] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (hRawError j n z hz).trans_lt hn
  have hZeroExp : exponent [] = (⊤ : ℝ≥0∞) := by
    change (if 4 ≤ m then (⊤ : ℝ≥0∞) else _) = (⊤ : ℝ≥0∞)
    simp [hm]
  have hPieceZero (i j : ℕ) : lim i j [] =ᵐ[νm j]
      fun z => η i (qMap j z) • u j z := by
    have hz := (hLp i j [] (Nat.zero_le m)).2.2
    rw [hZeroExp] at hz
    exact ae_eq_of_uniform_and_top_error (hMap j).1.measurableSet (hvUniform i j) hz
  have hJetZero (j : ℕ) : (fun z => jet j [] z) =ᵐ[νm j] u j := by
    filter_upwards [ae_all_iff.2 (fun i => hPieceZero i j),
      ae_restrict_mem (hMap j).1.measurableSet] with z hz hzQ
    change (∑ i ∈ I j, lim i j [] z) = _
    rw [← hTarget j z hzQ]
    exact Finset.sum_congr rfl (fun i _ => hz i)

  have hJetMem (j : ℕ) (word : Word) (hw : word.length ≤ m) :
      MemLp (jet j word) (exponent word) (νm j) :=
    memLp_finsetSum _ (fun i _ => (hLp i j word hw).1)
  have hRawMem (j n : ℕ) (word : Word) (hw : word.length ≤ m) :
      MemLp (Dword word (raw j n)) (exponent word) (νm j) := by
    rw [show Dword word (raw j n) = (fun z =>
      ∑ i ∈ I j, Dword word (v i j (select i n)) z) from funext (hRawDeriv j n word)]
    exact memLp_finsetSum _ (fun i _ => (hLp i j word hw).2.1 (select i n))
  have hJetError (j n : ℕ) (word : Word) (hw : word.length ≤ m) :
      eLpNorm (fun z => Dword word (raw j n) z - jet j word z) (exponent word) (νm j) ≤
        ENNReal.ofReal (budget j n) := by
    simp only [hRawDeriv, jet]
    exact (eLpNorm_finsetSum_sub_le (hP word) (hPiece j n).le
      (fun i hi => (hLocal j n i hi).2 word hw)).trans
        (ENNReal.ofReal_le_ofReal (hSumPiece j n))

  let targetSize (j : ℕ) (word : Word) : ℝ :=
    (eLpNorm (jet j word) (exponent word) (νm j)).toReal
  let bounds (j : ℕ) : ℝ := 1 + budget j 0 + ∑ word ∈ wordsThrough m, targetSize j word
  have hTargetSize (j : ℕ) (word : Word) : 0 ≤ targetSize j word := ENNReal.toReal_nonneg
  have hBoundsNonneg (j : ℕ) : 1 + budget j 0 ≤ bounds j :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun w _ => hTargetSize j w))
  have hBOne (j : ℕ) : 1 ≤ bounds j :=
    (le_add_of_nonneg_right (hBudget j 0).le).trans (hBoundsNonneg j)
  have hBudgetMono (j a b : ℕ) (hab : a ≤ b) : budget j b ≤ budget j a :=
    mul_le_mul_of_nonneg_right (hεAnti hab) (hδ j).le
  have hRawBound (j n : ℕ) (z : V) (hz : z ∈ Q j) : ‖raw j n z‖ ≤ bounds j := by
    calc
      _ ≤ ‖raw j n z - u j z‖ + ‖u j z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (raw j n z - u j z) (u j z)
      _ ≤ budget j n + 1 := add_le_add (hRawError j n z hz) (hu j z hz)
      _ ≤ 1 + budget j 0 := by simpa only [add_comm] using
        (add_le_add_left (hBudgetMono j 0 n (Nat.zero_le n)) 1)
      _ ≤ bounds j := hBoundsNonneg j
  have hJetBound (j n : ℕ) (word : Word) (hw : word.length ≤ m) :
      eLpNorm (Dword word (raw j n)) (exponent word) (νm j) ≤ ENNReal.ofReal (bounds j) := by
    have hWord : targetSize j word ≤ ∑ w ∈ wordsThrough m, targetSize j w :=
      Finset.single_le_sum (fun w _ => hTargetSize j w) (mem_wordsThrough.mpr hw)
    have hReal : budget j n + targetSize j word ≤ bounds j := by
      have hN := hBudgetMono j 0 n (Nat.zero_le n)
      change _ ≤ 1 + budget j 0 + ∑ w ∈ wordsThrough m, targetSize j w
      linarith
    have heq : Dword word (raw j n) =
        (fun z => Dword word (raw j n) z - jet j word z) + jet j word := by
      funext z
      simp only [Pi.add_apply, sub_add_cancel]
    calc
      _ = eLpNorm ((fun z => Dword word (raw j n) z - jet j word z) + jet j word)
          (exponent word) (νm j) :=
        congrArg (fun f => eLpNorm f (exponent word) (νm j)) heq
      _ ≤ eLpNorm (fun z => Dword word (raw j n) z - jet j word z) (exponent word) (νm j) +
          eLpNorm (jet j word) (exponent word) (νm j) :=
        eLpNorm_add_le (hP word)
      _ ≤ ENNReal.ofReal (budget j n) + eLpNorm (jet j word) (exponent word) (νm j) :=
        add_le_add (hJetError j n word hw) le_rfl
      _ = ENNReal.ofReal (budget j n + targetSize j word) := by
        rw [ENNReal.ofReal_add (hBudget j n).le (hTargetSize j word)]
        rw [show ENNReal.ofReal (targetSize j word) = eLpNorm (jet j word) (exponent word) (νm j)
          from ENNReal.ofReal_toReal (hJetMem j word hw).eLpNorm_ne_top]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hReal

  refine ⟨select, raw, jet, bounds, hMonotone, hIndex, hBOne, fun _ _ _ => rfl,
    fun _ _ _ => rfl, hRawSmooth,
    (fun j n z hz => ⟨hRawError j n z hz, hRawBound j n z hz⟩),
    hRawUnif, hJetZero, hRawDeriv, ?_, ?_⟩
  · intro j n word hw
    exact ⟨hJetMem j word hw, hRawMem j n word hw, hJetBound j n word hw, hJetError j n word hw⟩
  · intro j N n n' hn hn'
    have hPair : budget j n + budget j n' ≤ 2 * ε N * δ j := by
      calc
        _ ≤ budget j N + budget j N := add_le_add (hBudgetMono j N n hn) (hBudgetMono j N n' hn')
        _ = _ := by simp only [budget]; ring
    constructor
    · intro z hz
      calc
        _ ≤ ‖raw j n z - u j z‖ + ‖raw j n' z - u j z‖ := by
          simpa only [dist_eq_norm, norm_sub_rev (u j z) (raw j n' z)] using
            dist_triangle (raw j n z) (u j z) (raw j n' z)
        _ ≤ budget j n + budget j n' := add_le_add (hRawError j n z hz) (hRawError j n' z hz)
        _ ≤ _ := hPair
    · intro word hw
      calc
        _ ≤ eLpNorm (fun z => Dword word (raw j n) z - jet j word z) (exponent word) (νm j) +
            eLpNorm (fun z => Dword word (raw j n') z - jet j word z) (exponent word) (νm j) :=
          eLpNorm_sub_le_through (hP word)
        _ ≤ ENNReal.ofReal (budget j n) + ENNReal.ofReal (budget j n') :=
          add_le_add (hJetError j n word hw) (hJetError j n' word hw)
        _ = ENNReal.ofReal (budget j n + budget j n') :=
          (ENNReal.ofReal_add (hBudget j n).le (hBudget j n').le).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hPair



end KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldPartitionHasItsActualDiagonalJetBudgets
