import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveTheirUniformLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedEndJetsHaveTheirSameWeightedCutoffErrors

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantGaugeJetsGiveTheirActualMixedOrderedProfiles
universe u

private abbrev Body := EuclideanSpace ℝ (Fin 4)
private abbrev Fiber := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev Axis := Fin 4
private abbrev Word := List Axis
private abbrev Slots (k : ℕ) := Fin k → Axis
private abbrev Conn := Axis → Body → Fiber →L[ℝ] Fiber
private abbrev Christoffel := Body → Axis → Axis → Axis → ℝ

open private Window Window.mk weighted_finite Formula.slot Formula.eval Formula.deriv delta deltaWord dir
  covDerivative covStep correction correctionFormula correction_eval forward forward_legal cons_get
  eval_deriv eval_agrees value value_ae value_tendsto
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
open private same_covariant_recursion from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
open private nativeSmoothOn from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedEndJetsHaveTheirSameWeightedCutoffErrors
open private smooth_ordered_jets from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits

private abbrev BoundedWord (m : ℕ) := {w : Word // w.length ≤ m}

private instance (m : ℕ) : Finite (BoundedWord m) :=
  Finite.of_injective
    (fun w : BoundedWord m =>
      (⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, w.1.get⟩ :
        Σ k : Fin (m + 1), Fin k.val → Axis))
    (by
      intro w w' h
      apply Subtype.ext
      have hLists := congrArg (fun a : Σ k : Fin (m + 1), Fin k.val → Axis => List.ofFn a.2) h
      simpa only [List.ofFn_get] using hLists)

/-- Evaluation of the verified forward formula on the actual smooth covariant slots. -/
private theorem forward_value_on_smooth_slots {U : Set Body} (hU : IsOpen U)
    {C : Conn} {Γ : Christoffel}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {v : Body → Fiber} (hv : ContDiff ℝ ∞ v) :
    ∀ w : Word, ∀ x ∈ U,
      Formula.eval (forward C Γ w.length w.get) (fun k a => covDerivative C Γ k v a) x =
        deltaWord w v x := by
  let T := fun k a => covDerivative C Γ k v a
  have hStep (i : Axis) (k : ℕ) (a : Slots k) (x : Body) :
      delta i (T k a) x = Formula.eval (covStep C Γ i k a) T x := by
    have hNext : T (k+1) (Fin.cons i a) x = delta i (T k a) x +
        correction C Γ k i a (fun w => T k w x) x := by
      simp only [T, covDerivative, Fin.cons_zero, Fin.tail_cons]
    change _ = T (k+1) (Fin.cons i a) x + (-ContinuousLinearMap.id ℝ Fiber)
      (Formula.eval (correctionFormula C Γ k i a (fun w => Formula.slot k w)) T x)
    rw [correction_eval, hNext, neg_apply, id_apply]
    change delta i (T k a) x = (delta i (T k a) x +
      correction C Γ k i a (fun w => T k w x) x) +
        -(correction C Γ k i a (fun w => T k w x) x)
    abel
  intro w
  induction w with
  | nil => intro x _; rfl
  | cons i w ih =>
      intro x hx
      let p := forward C Γ w.length w.get
      have hDiff := eval_deriv (forward_legal hU hC hΓ w.length w.get) hU
        (T := T) (fun k _ a => nativeSmoothOn hU hC hΓ hv k a)
        (step := covStep C Γ) (i := i) (fun k _ a y _ => hStep i k a y) hx
      have hGerm : Formula.eval p T =ᶠ[𝓝 x] deltaWord w v := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hDir := congrArg (fun L : Body →L[ℝ] Fiber => L (dir i))
        (hGerm.fderiv_eq (𝕜 := ℝ))
      calc
        _ = Formula.eval (Formula.deriv (covStep C Γ) i p) T x := by
          simp only [List.length_cons, cons_get, forward, Fin.cons_zero, Fin.tail_cons, p, T]
        _ = delta i (Formula.eval p T) x := hDiff.symm
        _ = _ := hDir

private theorem ae_zero_off_compact {μ : Measure Body} [IsFiniteMeasure μ]
    {K : Set Body} {f : ℕ → Body → Fiber}
    {l : Lp Fiber 2 μ} {a : ℕ → Lp Fiber 2 μ}
    (hf : ∀ n, tsupport (f n) ⊆ K)
    (ha : ∀ n, (fun x => a n x) =ᵐ[μ] f n)
    (hl : Tendsto a atTop (𝓝 l)) :
    ∀ᵐ x ∂μ, x ∉ K → l x = 0 := by
  obtain ⟨s, _, hSub⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hSub, ae_all_iff.mpr ha] with x hx he hxK
  have hZero (n : ℕ) : a (s n) x = 0 :=
    (he (s n)).trans (image_eq_zero_of_notMem_tsupport (fun h => hxK (hf (s n) h)))
  exact tendsto_nhds_unique hx
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hZero n).symm))

private abbrev Profile (μ : Measure Body) (p : ℝ≥0∞) (f : ℕ → Body → Fiber)
    (g : Body → Fiber) :=
  ∃ R : ℝ, 1 ≤ R ∧
    MemLp g p μ ∧ eLpNorm g p μ ≤ ENNReal.ofReal R ∧
    (∀ n, MemLp (f n) p μ ∧ eLpNorm (f n) p μ ≤ ENNReal.ofReal R) ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) p μ) atTop (𝓝 0)

private theorem profile_of_lp_representatives {μ : Measure Body} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → Body → Fiber} {g : Body → Fiber}
    (l : Lp Fiber p μ) (a : ℕ → Lp Fiber p μ)
    (hl : (fun x => l x) =ᵐ[μ] g) (ha : ∀ n, (fun x => a n x) =ᵐ[μ] f n)
    (ht : Tendsto a atTop (𝓝 l)) : Profile μ p f g := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto a ht).exists_norm_le
  let bound := max 1 (max R ‖l‖)
  have hNorm (u : Lp Fiber p μ) :
      eLpNorm (fun x => u x) p μ = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  have hErrors (n : ℕ) : edist (a n) l = eLpNorm (fun x => f n x - g x) p μ :=
    (Lp.edist_def _ _).trans (eLpNorm_congr_ae ((ha n).sub hl))
  have hMem (u : Lp Fiber p μ) : MemLp (fun x => u x) p μ := Lp.memLp u
  refine ⟨bound, le_max_left _ _, MemLp.ae_eq hl (hMem l), ?_, ?_, ?_⟩
  · rw [← eLpNorm_congr_ae hl, hNorm]
    exact ENNReal.ofReal_le_ofReal ((le_max_right R ‖l‖).trans (le_max_right 1 _))
  · intro n
    refine ⟨MemLp.ae_eq (ha n) (hMem (a n)), ?_⟩
    rw [← eLpNorm_congr_ae (ha n), hNorm]
    exact ENNReal.ofReal_le_ofReal
      ((hR (a n) ⟨n,rfl⟩).trans ((le_max_left R ‖l‖).trans (le_max_right 1 _)))
  · refine tendsto_order.2 ⟨fun x hx => (not_lt_of_ge (zero_le : 0 ≤ x) hx).elim, ?_⟩
    intro ε hε
    exact ((EMetric.tendsto_nhds.1 ht) ε hε).mono (fun n hn => (hErrors n).symm.trans_lt hn)

private theorem uniform_difference_tends_to_zero {μ : Measure Body}
    {f : ℕ → Body → Fiber} {g : Body → Fiber}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : TendstoUniformly f g atTop) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) ∞ μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 (fun ε hε => ?_)
  let b : ℝ≥0∞ := min ε 1
  have hb : 0 < b := lt_min hε (by simp)
  have hfin : b ≠ ⊤ := ne_of_lt ((min_le_right ε (1 : ℝ≥0∞)).trans_lt (by simp))
  have hc : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hfin
  filter_upwards [Metric.tendstoUniformly_iff.1 h _ hc] with n hn
  have hmeas : AEStronglyMeasurable (fun x => f n x - g x) μ :=
    ((hf n).sub hg).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_bound (C := b.toReal) (Eventually.of_forall (fun x => ?_))).trans ?_
  · rw [← dist_eq_norm, dist_comm]
    exact (hn x).le
  · rw [ENNReal.ofReal_toReal hfin]
    exact min_le_left _ _

private theorem profile_of_uniform_compact_limit {μ : Measure Body} {K : Set Body}
    (hK : IsCompact K) {f : ℕ → Body → Fiber} {g : Body → Fiber}
    {l : Lp Fiber 2 μ}
    (hf : ∀ n, Continuous (f n) ∧ tsupport (f n) ⊆ K)
    (hg : Continuous g) (hgK : tsupport g ⊆ K)
    (hae : g =ᵐ[μ] fun x => l x) (ht : TendstoUniformly f g atTop) :
    Profile μ ∞ f (fun x => l x) := by
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have hfLp (n : ℕ) : MemLp (f n) ∞ μ :=
    (hf n).1.memLp_top_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) (hf n).2) μ
  have hgLp : MemLp g ∞ μ :=
    hg.memLp_top_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hgK) μ
  let a (n : ℕ) := (hfLp n).toLp (f n)
  let b := hgLp.toLp g
  have hErr := uniform_difference_tends_to_zero (μ := μ) (fun n => (hf n).1) hg ht
  have hDist : Tendsto a atTop (𝓝 b) := by
    refine EMetric.tendsto_nhds.2 (fun ε hε => ?_)
    filter_upwards [(tendsto_order.1 hErr).2 ε hε] with n hn
    change edist ((hfLp n).toLp (f n)) (hgLp.toLp g) < ε
    rw [Lp.edist_toLp_toLp]
    exact hn
  exact profile_of_lp_representatives b a (hgLp.coeFn_toLp.trans hae)
    (fun n => (hfLp n).coeFn_toLp) hDist



theorem the_same_compact_native_gauge_sequence_has_its_ordered_mixed_norm_profiles :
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
  let Z := Model 4;
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let W := fun k : ℕ => Fin k → Fin 4;
  let w₀ : W 0 := fun i => Fin.elim0 i;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (v : Z → A) (x : Z) => fderiv ℝ v x (d i);
  let δword := fun (word : List (Fin 4)) (v : Z → A) =>
    word.foldr δ v;
  let openBox : Set Z := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  ∀ (r : ℝ), 0 < r → Metric.closedBall (0 : Z) r ⊆ openBox →
  let B := Metric.ball (0 : Z) r;
  let closedB := Metric.closedBall (0 : Z) r;
  ∀ (ρ : Z → ℝ), Measurable ρ → ContinuousOn ρ closedB → (∀ x ∈ closedB, 0 < ρ x) →
    let phys := ((volume : Measure Z).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
    ∀ (U : Set Z), IsOpen U → closedB ⊆ U →
    ∀ (C : Fin 4 → Z → A →L[ℝ] A) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (C i) U) → ContDiffOn ℝ ∞ Γ U →
    let corr := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (z : Z) =>
      C i z (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • u (Function.update w l j);
    ∀ (D : ∀ k : ℕ, (Z → A) → W k → Z → A),
      (∀ v, D 0 v w₀ = v) →
      (∀ k v i (w : W k) z, D (k+1) v (Fin.cons i w) z =
        δ i (D k v w) z + corr k i w (fun a => D k v a z) z) →
    ∀ (m : ℕ), 4 ≤ m →
    ∀ (K : Set Z), IsCompact K → K ⊆ B →
    ∀ (v : ℕ → Z → A), (∀ n, ContDiff ℝ ∞ (v n) ∧ tsupport (v n) ⊆ K) →
    ∀ (t : ∀ k : ℕ, W k → Lp A 2 phys)
      (app : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
      (∀ k, k ≤ m → ∀ w : W k,
        (∀ n, (fun z : Z => app k w n z) =ᵐ[phys] D k (v n) w) ∧
        Tendsto (app k w) atTop (nhds (t k w))) →
      let expn : List (Fin 4) → ℝ≥0∞ := fun word =>
        if word.length + 4 ≤ m then ∞ else
          if word.length + 2 ≤ m then 8 else if word.length + 1 ≤ m then 4 else 2;
      ∃ (jet : List (Fin 4) → Lp A 2 phys)
        (ord : List (Fin 4) → ℕ → Lp A 2 phys)
        (u : List (Fin 4) → Z → A) (bound : ℝ),
        1 ≤ bound ∧
        ((fun z : Z => jet [] z) =ᵐ[phys] fun z => t 0 w₀ z) ∧
        (∀ word, word.length ≤ m →
          (∀ n, (fun z : Z => ord word n z) =ᵐ[phys] δword word (v n)) ∧
          Tendsto (ord word) atTop (nhds (jet word)) ∧
          (∀ᵐ z ∂phys, z ∉ K → jet word z = 0) ∧
          MemLp (fun z : Z => jet word z) (expn word) phys ∧
          eLpNorm (fun z : Z => jet word z) (expn word) phys ≤ ENNReal.ofReal bound ∧
          (∀ n, MemLp (δword word (v n)) (expn word) phys ∧
            eLpNorm (δword word (v n)) (expn word) phys ≤ ENNReal.ofReal bound) ∧
          Tendsto (fun n => eLpNorm (fun z : Z => δword word (v n) z - jet word z)
            (expn word) phys) atTop (nhds 0)) ∧
        (∀ word, word.length + 4 ≤ m →
          Continuous (u word) ∧ tsupport (u word) ⊆ K ∧
          (u word =ᵐ[phys] fun z : Z => jet word z) ∧
          TendstoUniformly (fun n => δword word (v n)) (u word) atTop) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
          (∀ z : Z, ‖v n z - u [] z‖ ≤ ε) ∧
          ∀ word, word.length ≤ m →
            eLpNorm (fun z : Z => δword word (v n) z - jet word z)
              (expn word) phys ≤ ENNReal.ofReal ε := by
  classical
  intro K₀ disk ν omega S
  dsimp only
  intro r hr hBox ρ hρm hρ hPos U hU hClosed C Γ hC hΓ D hD0 hDnext m hm
    K hK hKB v hv t app hSlots
  let B : Set Body := Metric.ball 0 r
  let μ : Measure Body := (volume : Measure Body).restrict B
  let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hB : IsOpen B := Metric.isOpen_ball
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hBC : closure B ⊆ Metric.closedBall (0 : Body) r :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hBallAE : ∀ᵐ x ∂phys, x ∈ B :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_restrict_mem hB.measurableSet)
  -- The value and convergence APIs use only the geometric fields of Window.
  -- The constant test weight fills its unused testing fields, with measure phys throughout.
  have win : Window phys B U (fun _ => (1 : ℝ)) :=
    Window.mk hB hU hBU
      ((isCompact_closedBall (0 : Body) r).of_isClosed_subset isClosed_closure hBC)
      (hBC.trans hClosed) hBallAE contDiffOn_const (fun _ _ => zero_lt_one)
  let _ : IsFiniteMeasure phys := weighted_finite hρ
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hD (n : ℕ) :
      (fun k a => D k (v n) a) = (fun k a => covDerivative C Γ k (v n) a) := by
    funext k a
    exact same_covariant_recursion (C := C) (Γ := Γ) hD0 hDnext k (v n) a
  let legal (w : Word) := forward_legal hU hC hΓ w.length w.get
  let jet (w : Word) : Lp Fiber 2 phys := value win (legal w) t
  let ord (w : Word) (n : ℕ) : Lp Fiber 2 phys :=
    value win (legal w) (fun k a => app k a n)
  have hOrd (w : Word) (hw : w.length ≤ m) :
      (∀ n, (fun x => ord w n x) =ᵐ[phys] deltaWord w (v n)) ∧
      Tendsto (ord w) atTop (𝓝 (jet w)) := by
    refine ⟨?_, value_tendsto win (legal w)
      (T := fun n k a => app k a n) (L := t)
      (fun k hk a => (hSlots k (hk.trans hw) a).2)⟩
    intro n
    have hSame := eval_agrees (M := phys) (legal w)
      (T := fun k a x => app k a n x) (S := fun k a => D k (v n) a)
      (fun k hk a => (hSlots k (hk.trans hw) a).1 n)
    rw [hD n] at hSame
    filter_upwards [value_ae win (legal w) (fun k a => app k a n), hSame, hBallAE] with x hx hs hxB
    exact hx.trans (hs.trans (forward_value_on_smooth_slots hU hC hΓ (hv n).1 w x (hBU hxB)))
  have hZero : (fun x => jet [] x) =ᵐ[phys] fun x => t 0 (fun i => Fin.elim0 i) x := by
    have h := value_ae win (legal ([] : Word)) t
    change (fun x => jet [] x) =ᵐ[phys] (fun x => t 0 ([] : Word).get x) at h
    have hw₀ : ([] : Word).get = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    rwa [hw₀] at h
  have hSupport (w : Word) (n : ℕ) :
      Continuous (deltaWord w (v n)) ∧ tsupport (deltaWord w (v n)) ⊆ K := by
    have hj := smooth_ordered_jets (hv n).1 w
    exact ⟨hj.1.continuous, hj.2.trans (hv n).2⟩
  have hZeroK (w : Word) (hw : w.length ≤ m) : ∀ᵐ x ∂phys, x ∉ K → jet w x = 0 :=
    ae_zero_off_compact (fun n => (hSupport w n).2) (hOrd w hw).1 (hOrd w hw).2
  obtain ⟨_, _, _, hUniform⟩ :=
    OriginalASDCompactPhysicalEndJetsHaveTheirUniformLimits.the_same_physical_end_jet_approximants_converge_uniformly_to_their_stored_values
        ASDWeightedGauge.endCoefficientDimension r hr hBox ρ hρm hρ hPos
  obtain ⟨u, hUniformOn, _⟩ := hUniform m K hK hKB v jet ord hv hOrd
  obtain ⟨_, _, _, _, _, hStrong⟩ :=
    OriginalASDCompactPhysicalEndJetsHaveStrongL4L8Limits.the_same_compact_physical_end_jets_have_strong_fourth_and_eighth_norm_limits
        ASDWeightedGauge.endCoefficientDimension r hr ρ hρm hρ hPos
  obtain ⟨hL4, hL8⟩ := hStrong m K hK hKB v jet ord hv hOrd
  let p (w : Word) : ℝ≥0∞ :=
    if w.length + 4 ≤ m then ∞ else
      if w.length + 2 ≤ m then 8 else if w.length + 1 ≤ m then 4 else 2
  have hProfile (w : Word) (hw : w.length ≤ m) :
      Profile phys (p w) (fun n => deltaWord w (v n)) (fun x => jet w x) := by
    by_cases h4 : w.length + 4 ≤ m
    · rw [show p w = (∞ : ℝ≥0∞) by
        dsimp only [p]
        rw [ite_eq_left h4]]
      obtain ⟨hc, hs, hae, ht, _⟩ := hUniformOn w h4
      exact profile_of_uniform_compact_limit hK (hSupport w) hc hs hae ht
    by_cases h2 : w.length + 2 ≤ m
    · rw [show p w = 8 by
        dsimp only [p]
        rw [ite_eq_right h4, ite_eq_left h2]]
      obtain ⟨l, a, hl, ha, ht, _⟩ := hL8 w h2
      exact profile_of_lp_representatives l a hl ha ht
    by_cases h1 : w.length + 1 ≤ m
    · rw [show p w = 4 by
        dsimp only [p]
        rw [ite_eq_right h4, ite_eq_right h2, ite_eq_left h1]]
      obtain ⟨l, a, hl, ha, ht, _⟩ := hL4 w h1
      exact profile_of_lp_representatives l a hl ha ht
    · rw [show p w = 2 by
        dsimp only [p]
        rw [ite_eq_right h4, ite_eq_right h2, ite_eq_right h1]]
      exact profile_of_lp_representatives (jet w) (ord w) ae_eq_rfl (hOrd w hw).1 (hOrd w hw).2
  let _ : Fintype (BoundedWord m) := Fintype.ofFinite _
  choose R hR using (fun a : BoundedWord m => hProfile a.1 a.2)
  let bound : ℝ := 1 + ∑ a : BoundedWord m, R a
  have hNonneg (a : BoundedWord m) : 0 ≤ R a := zero_le_one.trans (hR a).1
  have hBound : 1 ≤ bound :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hNonneg a)
  have hBudget (a : BoundedWord m) : R a ≤ bound := by
    have hSum : R a ≤ ∑ b : BoundedWord m, R b :=
      Finset.single_le_sum (fun b _ => hNonneg b) (Finset.mem_univ a)
    exact hSum.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨jet, ord, u, bound, hBound, hZero, ?_, ?_, ?_⟩
  · intro w hw
    let a : BoundedWord m := ⟨w,hw⟩
    obtain ⟨_, hl, hln, hf, ht⟩ := hR a
    have hb := ENNReal.ofReal_le_ofReal (hBudget a)
    exact ⟨(hOrd w hw).1, (hOrd w hw).2, hZeroK w hw, hl, hln.trans hb,
      fun n => ⟨(hf n).1, (hf n).2.trans hb⟩, ht⟩
  · intro w hw
    obtain ⟨hc, hs, hae, ht, _⟩ := hUniformOn w hw
    exact ⟨hc, hs, hae, ht⟩
  · intro ε hε
    have h0 : ([] : Word).length + 4 ≤ m := hm
    have hPointwise : ∀ᶠ n : ℕ in atTop, ∀ x, ‖v n x - u [] x‖ ≤ ε := by
      filter_upwards [Metric.tendstoUniformly_iff.1 (hUniformOn [] h0).2.2.2.1 ε hε] with n hn
      intro x
      rw [← dist_eq_norm, dist_comm]
      exact (hn x).le
    have hNorms : ∀ᶠ n : ℕ in atTop, ∀ a : BoundedWord m,
        eLpNorm (fun x => deltaWord a.1 (v n) x - jet a.1 x) (p a.1) phys ≤ ENNReal.ofReal ε :=
      Filter.eventually_all.2 (fun a => (ENNReal.tendsto_nhds_zero.1 (hR a).2.2.2.2)
        _ (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨N, hN⟩ := (hPointwise.and hNorms).exists_forall_of_atTop
    exact ⟨N, fun n hn => ⟨(hN n hn).1, fun w hw => (hN n hn).2 ⟨w,hw⟩⟩⟩



end KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantGaugeJetsGiveTheirActualMixedOrderedProfiles
