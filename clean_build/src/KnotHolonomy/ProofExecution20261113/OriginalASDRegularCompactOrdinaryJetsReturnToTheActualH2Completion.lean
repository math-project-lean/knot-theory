import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartBoundsItsActualForwardCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactOrdinaryJetsReturnToTheActualH2Completion

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1238:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_35c817b6285c_B1238_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

section Locality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y,σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y,σ y⟩ : TotalSpace F V) = ⟨y,0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha, CovariantDerivative.zero, Pi.zero_apply]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem jet_sections_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) :
    ∀ (k : ℕ) (X : Fin (CovariantSobolev.tensorRank p k) →
        CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
      CovariantSobolev.iteratedCovariantJet F g A T k X x = 0 := by
  intro k
  induction k with
  | zero =>
    intro X x hx
    simp [CovariantSobolev.iteratedCovariantJet, hT x hx]
  | succ k ih =>
    intro X x hx
    let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
    let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
    have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => ih Y y hy
    have ha := covariant_germ_zero A σ hσ
    let z₀ : Fin (CovariantSobolev.tensorRank p (k+1)) := (0 : Fin (CovariantSobolev.tensorRank p k+1))
    change A σ x (X z₀ x) - (∑ i,
      CovariantSobolev.iteratedCovariantJet F g A T k
        (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
    rw [ha, zero_apply, Finset.sum_eq_zero (fun _ _ => ih _ x hx), sub_zero]

omit [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem weighted_jets_zero_on_open
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p r : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) {O : Set M}
    (hO : IsOpen O) (hT : ∀ x ∈ O, T x = 0) (j : ℕ) (x : M) (hx : x ∈ O) :
    CovariantSobolev.weightedJet F g A b (fun _ => 1) T j x = 0 := by
  apply WithLp.ofLp_injective 2
  funext a
  have hz : CovariantSobolev.jetAt F g A T j x (fun i =>
      CovariantSobolev.metricFrame g x (a.1 i)) = 0 :=
    jet_sections_zero_on_open g A T hO hT j _ x hx
  simp [CovariantSobolev.weightedJet, hz]

end Locality

run_cmd recordBoundary "ORIGINAL_COVARIANT_JETS_VANISH_ON_OPEN_ZERO_GERMS"

section LinearCompletion

variable {A Y H : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem bounded_return_on_represented_closure (W : Submodule ℝ (A × Y))
    (q : W →ₗ[ℝ] H) (K : Set H) (hK : IsClosed K) (hq : ∀ z, q z ∈ K)
    (C : ℝ) (hC : ∀ z : W, ‖q z‖ ≤ C * ‖z.val.2‖) :
    let Z := (Submodule.span ℝ {y : Y | ∃ a : A, (a,y) ∈ W}).topologicalClosure;
    ∃ R : Z →L[ℝ] H, (∀ z, R z ∈ K ∧ ‖R z‖ ≤ C * ‖z.val‖) ∧
      ∀ (z : Z) (w : W), z.val = w.val.2 → R z = q w := by
  classical
  let Y₀ : Submodule ℝ Y := W.map (LinearMap.snd ℝ A Y)
  have hy (y : Y) : y ∈ Y₀ ↔ ∃ a : A, (a,y) ∈ W := by
    constructor
    · rintro ⟨⟨a,b⟩,hab,rfl⟩
      exact ⟨a,hab⟩
    · rintro ⟨a,ha⟩
      exact ⟨(a,y),ha,rfl⟩
  have hspan : Submodule.span ℝ {y : Y | ∃ a : A, (a,y) ∈ W} = Y₀ := by
    have hset : {y : Y | ∃ a : A, (a,y) ∈ W} = (Y₀ : Set Y) := Set.ext fun y => (hy y).symm
    rw [hset, Submodule.span_eq]
  dsimp only
  rw [hspan]
  let Z := Y₀.topologicalClosure
  let p : W →ₗ[ℝ] Y := (LinearMap.snd ℝ A Y).comp W.subtype
  let e : W →ₗ[ℝ] Z := p.codRestrict Z fun w =>
    Submodule.le_topologicalClosure _ ((hy _).mpr ⟨w.val.1,w.property⟩)
  have he (w : W) : (e w).val = w.val.2 := rfl
  have hD : DenseRange e := by
    intro x
    rw [closure_subtype]
    apply closure_mono _ x.property
    intro y hy'
    obtain ⟨a,ha⟩ := (hy y).mp hy'
    let w : W := ⟨(a,y),ha⟩
    exact ⟨e w,⟨w,rfl⟩,he w⟩
  have hb : ∃ c : ℝ, ∀ w : W, ‖q w‖ ≤ c * ‖e w‖ := ⟨C,hC⟩
  let R := q.extendOfNorm e
  have hR (w : W) : R (e w) = q w := LinearMap.extendOfNorm_eq hD hb w
  refine ⟨R,?_,?_⟩
  · have hClosedBound : IsClosed {x : Z | ‖R x‖ ≤ C * ‖x.val‖} :=
      isClosed_le R.continuous.norm (continuous_const.mul continuous_subtype_val.norm)
    have hClosedBoth : IsClosed {x : Z | R x ∈ K ∧ ‖R x‖ ≤ C * ‖x.val‖} :=
      (hK.preimage R.continuous).inter hClosedBound
    refine hD.induction ?_ hClosedBoth
    rintro _ ⟨w,rfl⟩
    rw [hR,he]
    exact ⟨hq w,hC w⟩
  · intro z w hz
    have hz' : z = e w := Subtype.ext (hz.trans (he w).symm)
    rw [hz', hR]

end LinearCompletion

private def restrictLpRaw {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) : Lp F 2 η :=
  ((Lp.memLp f).mono_measure h).toLp f

private theorem restrictLpRaw_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    (fun x => restrictLpRaw h f x) =ᵐ[η] fun x => f x :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private def restrictLpL {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) : Lp F 2 μ →L[ℝ] Lp F 2 η := by
  let f : Lp F 2 μ →ₗ[ℝ] Lp F 2 η :=
    { toFun := restrictLpRaw h
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [restrictLpRaw_read h (x+y),ae_mono h (Lp.coeFn_add x y),
          Lp.coeFn_add (restrictLpRaw h x) (restrictLpRaw h y),
          restrictLpRaw_read h x,restrictLpRaw_read h y] with a hxy hsum hr hx hy
        change restrictLpRaw h (x+y) a = (restrictLpRaw h x+restrictLpRaw h y) a
        rw [hxy,hsum,hr]
        change x a + y a = restrictLpRaw h x a + restrictLpRaw h y a
        rw [hx,hy]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [restrictLpRaw_read h (c • x),ae_mono h (Lp.coeFn_smul c x),
          Lp.coeFn_smul c (restrictLpRaw h x),restrictLpRaw_read h x] with a hcx hsm hr hx
        change restrictLpRaw h (c • x) a = (c • restrictLpRaw h x) a
        rw [hcx,hsm,hr]
        change c • x a = c • restrictLpRaw h x a
        rw [hx] }
  refine f.mkContinuous 1 fun g => ?_
  change ‖restrictLpRaw h g‖ ≤ 1 * ‖g‖
  rw [one_mul,Lp.norm_def,eLpNorm_congr_ae (restrictLpRaw_read h g),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_mono_measure _ h)

private theorem restrictLpL_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    (fun x => restrictLpL h f x) =ᵐ[η] fun x => f x :=
  restrictLpRaw_read h f

private theorem restrictLpL_zero_iff {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ η : Measure X} (h : η ≤ μ) (f : Lp F 2 μ) :
    restrictLpL h f = 0 ↔ (fun x => f x) =ᵐ[η] 0 := by
  constructor
  · intro hz
    exact (restrictLpL_read h f).symm.trans (hz.symm ▸ Lp.coeFn_zero (E := F) (p := 2) (μ := η))
  · intro hz
    exact Lp.ext ((restrictLpL_read h f).trans (hz.trans (Lp.coeFn_zero F 2 η).symm))

run_cmd recordBoundary "BOUNDED_LINEAR_EXTENSION_AND_CLOSED_SLOT_RESTRICTIONS_CHECKED"

private abbrev M4 := Model 4
private abbrev Coord (k : ℕ) := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension k)
private abbrev V0 := Coord 0
private abbrev dir (i : Fin 4) : M4 := EuclideanSpace.single i (1 : ℝ)
private abbrev L2 (μ : Measure M4) := MeasureTheory.Lp V0 2 μ
private abbrev Slots (μ : Measure M4) := L2 μ × (Fin 4 → L2 μ) × (Fin 4 → Fin 4 → L2 μ)

section CoordinateRelations
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000

private def d1 (f : M4 → V0) (i : Fin 4) : M4 → V0 := fun z => fderiv ℝ f z (dir i)
private def d2 (f : M4 → V0) (i k : Fin 4) : M4 → V0 := d1 (d1 f k) i

private theorem d1_smooth {f : M4 → V0} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d1 f i) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem d1_add {f g : M4 → V0} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) : d1 (f + g) i = d1 f i + d1 g i := by
  funext z
  change fderiv ℝ (f+g) z (dir i) = fderiv ℝ f z (dir i) + fderiv ℝ g z (dir i)
  rw [fderiv_add ((hf.differentiable (by simp)) z) ((hg.differentiable (by simp)) z), add_apply]

private theorem d1_smul {f : M4 → V0} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 4) :
    d1 (c • f) i = c • d1 f i := by
  funext z
  change fderiv ℝ (c • f) z (dir i) = c • fderiv ℝ f z (dir i)
  rw [fderiv_const_smul ((hf.differentiable (by simp)) z) c, smul_apply]

private theorem d2_add {f g : M4 → V0} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i k : Fin 4) : d2 (f + g) i k = d2 f i k + d2 g i k := by
  unfold d2
  rw [d1_add hf hg, d1_add (d1_smooth hf k) (d1_smooth hg k)]

private theorem d2_smul {f : M4 → V0} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i k : Fin 4) :
    d2 (c • f) i k = c • d2 f i k := by
  unfold d2
  rw [d1_smul hf, d1_smul (d1_smooth hf k)]

private theorem d1_zero (i : Fin 4) : d1 0 i = 0 := by
  funext z
  simp only [d1, fderiv_zero, Pi.zero_apply, zero_apply]

private theorem d2_zero (i k : Fin 4) : d2 0 i k = 0 := by
  simp only [d2, d1_zero]

run_cmd recordBoundary "SMOOTH_ORDINARY_DIFFERENTIATION_LINEAR"

private def JetRel (μ : Measure M4) (f : M4 → V0) (y : Slots μ) : Prop :=
  ((y.1 : M4 → V0) =ᵐ[μ] f) ∧
  (∀ i, ((y.2.1 i : L2 μ) : M4 → V0) =ᵐ[μ] d1 f i) ∧
  ∀ i k, ((y.2.2 i k : L2 μ) : M4 → V0) =ᵐ[μ] d2 f i k

private theorem rel_zero (μ : Measure M4) : JetRel μ 0 0 := by
  refine ⟨Lp.coeFn_zero V0 2 μ,?_,?_⟩
  · intro i; simpa only [d1_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] using
      (Lp.coeFn_zero (E := V0) (p := 2) (μ := μ))
  · intro i k; simpa only [d2_zero, Prod.snd_zero, Pi.zero_apply] using
      (Lp.coeFn_zero (E := V0) (p := 2) (μ := μ))

private theorem ae_add_slot {μ : Measure M4} {f g : M4 → V0} {x y : L2 μ}
    (hx : (x : M4 → V0) =ᵐ[μ] f) (hy : (y : M4 → V0) =ᵐ[μ] g) :
    ((x+y : L2 μ) : M4 → V0) =ᵐ[μ] f+g :=
  (Lp.coeFn_add x y).trans (hx.add hy)

private theorem ae_smul_slot {μ : Measure M4} {f : M4 → V0} {x : L2 μ}
    (c : ℝ) (hx : (x : M4 → V0) =ᵐ[μ] f) :
    ((c • x : L2 μ) : M4 → V0) =ᵐ[μ] c • f :=
  (Lp.coeFn_smul c x).trans (hx.const_smul c)

private theorem rel_add {μ : Measure M4} {f g : M4 → V0} {x y : Slots μ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hx : JetRel μ f x) (hy : JetRel μ g y) :
    JetRel μ (f+g) (x+y) := by
  refine ⟨ae_add_slot hx.1 hy.1,?_,?_⟩
  · intro i
    rw [d1_add hf hg]
    exact ae_add_slot (hx.2.1 i) (hy.2.1 i)
  · intro i k
    rw [d2_add hf hg]
    exact ae_add_slot (hx.2.2 i k) (hy.2.2 i k)

private theorem rel_smul {μ : Measure M4} {f : M4 → V0} {x : Slots μ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (hx : JetRel μ f x) : JetRel μ (c • f) (c • x) := by
  refine ⟨ae_smul_slot c hx.1,?_,?_⟩
  · intro i
    rw [d1_smul hf]
    exact ae_smul_slot c (hx.2.1 i)
  · intro i k
    rw [d2_smul hf]
    exact ae_smul_slot c (hx.2.2 i k)

run_cmd recordBoundary "MEASURED_COORDINATE_RELATIONS_LINEAR"

private def Good (Q : Set M4) (f : M4 → V0) : Prop := ContDiff ℝ ∞ f ∧ tsupport f ⊆ Q

private theorem supported_by_closed {Q : Set M4} (hQ : IsClosed Q) {f : M4 → V0}
    (hf : ∀ z ∉ Q, f z = 0) : tsupport f ⊆ Q := by
  apply closure_minimal _ hQ
  intro z hz
  by_contra h
  exact hz (hf z h)

private theorem good_zero (Q : Set M4) : Good Q 0 := by
  refine ⟨contDiff_const,?_⟩
  change closure (Function.support (0 : M4 → V0)) ⊆ Q
  rw [Function.support_zero, closure_empty]
  exact Set.empty_subset Q

private theorem good_add {Q : Set M4} (hQ : IsClosed Q) {f g : M4 → V0}
    (hf : Good Q f) (hg : Good Q g) : Good Q (f+g) := by
  refine ⟨hf.1.add hg.1,supported_by_closed hQ (fun z hz => ?_)⟩
  have a : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf.2 h)
  have b : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hg.2 h)
  simp [Pi.add_apply, a, b]

private theorem good_smul {Q : Set M4} (hQ : IsClosed Q) {f : M4 → V0}
    (hf : Good Q f) (c : ℝ) : Good Q (c • f) := by
  refine ⟨hf.1.const_smul c,supported_by_closed hQ (fun z hz => ?_)⟩
  have a : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf.2 h)
  simp [Pi.smul_apply, a]

private def represented (Q : Set M4) (hQ : IsClosed Q) (μ : Measure M4) :
    Submodule ℝ ((M4 → V0) × Slots μ) where
  carrier := {z | Good Q z.1 ∧ JetRel μ z.1 z.2}
  zero_mem' := ⟨good_zero Q,rel_zero μ⟩
  add_mem' := fun hx hy => ⟨good_add hQ hx.1 hy.1,rel_add hx.1.1 hy.1.1 hx.2 hy.2⟩
  smul_mem' := fun c _ hx => ⟨good_smul hQ hx.1 c,rel_smul hx.1.1 c hx.2⟩

end CoordinateRelations

private theorem continuous_memLp_on_compact {F : Type*} [NormedAddCommGroup F]
    {Q : Set M4} (hQ : IsCompact Q) {f : M4 → F} (hf : Continuous f) :
    MemLp f 2 ((volume : Measure M4).restrict Q) := by
  let : IsFiniteMeasure ((volume : Measure M4).restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hQ.measure_lt_top (μ := (volume : Measure M4))⟩
  obtain ⟨B,hB⟩ := hQ.bddAbove_image hf.continuousOn.norm
  exact MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable B
    ((ae_restrict_mem hQ.measurableSet).mono fun z hz => hB ⟨z,hz,rfl⟩)

private theorem measured_smooth_slots {Q : Set M4} (hQ : IsCompact Q)
    (f : M4 → V0) (hf : ContDiff ℝ ∞ f) :
    ∃ y : Slots ((volume : Measure M4).restrict Q),
      JetRel ((volume : Measure M4).restrict Q) f y := by
  have h0 := continuous_memLp_on_compact hQ hf.continuous
  have h1 (i : Fin 4) := continuous_memLp_on_compact hQ (d1_smooth hf i).continuous
  have h2 (i j : Fin 4) := continuous_memLp_on_compact hQ (d1_smooth (d1_smooth hf j) i).continuous
  exact ⟨(h0.toLp f,fun i => (h1 i).toLp (d1 f i),fun i j => (h2 i j).toLp (d2 f i j)),
    h0.coeFn_toLp,fun i => (h1 i).coeFn_toLp,fun i j => (h2 i j).coeFn_toLp⟩

run_cmd recordBoundary "EXACT_COMPACT_SMOOTH_21_SLOT_GRAPH_CHECKED"

private def nativeCoreLinearName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- These are the two kernel-checked native linearity lemmas in the frozen parent closure.
local macro "nativeWeightedJetAdd" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "weightedJet_add"))
local macro "nativeWeightedJetSmul" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "weightedJet_smul"))





private theorem lp_le_of_ae_slot {μ : Measure M4} {u : L2 μ} {f : M4 → V0}
    (he : (u : M4 → V0) =ᵐ[μ] f) (c : ℝ) (hc : ‖u‖ ≤ c) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c := by
  rw [← eLpNorm_congr_ae he, ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hc

private theorem represented_lp_sum_le {μ : Measure M4} {θ : M4 → V0} {y : Slots μ}
    (h : JetRel μ θ y) :
    eLpNorm θ 2 μ + (∑ i, eLpNorm (d1 θ i) 2 μ) +
      (∑ i, ∑ k, eLpNorm (d2 θ i k) 2 μ) ≤ 21 * ENNReal.ofReal ‖y‖ := by
  let k := ENNReal.ofReal ‖y‖
  have h₀ : eLpNorm θ 2 μ ≤ k := lp_le_of_ae_slot h.1 _ (norm_fst_le y)
  have h₁ (i : Fin 4) : eLpNorm (d1 θ i) 2 μ ≤ k :=
    lp_le_of_ae_slot (h.2.1 i) _
      ((norm_le_pi_norm y.2.1 i).trans ((norm_fst_le y.2).trans (norm_snd_le y)))
  have h₂ (i j : Fin 4) : eLpNorm (d2 θ i j) 2 μ ≤ k :=
    lp_le_of_ae_slot (h.2.2 i j) _
      ((norm_le_pi_norm (y.2.2 i) j).trans
        ((norm_le_pi_norm y.2.2 i).trans ((norm_snd_le y.2).trans (norm_snd_le y))))
  calc
    _ ≤ k + (∑ _ : Fin 4, k) + (∑ _ : Fin 4, ∑ _ : Fin 4, k) :=
      add_le_add (add_le_add h₀ (Finset.sum_le_sum fun i _ => h₁ i))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₂ i j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem piLp_two_norm_le_sum {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] (v : PiLp 2 β) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have hv : v = ∑ i, PiLp.single 2 i (v i) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  calc
    ‖v‖ = ‖∑ i, PiLp.single 2 i (v i)‖ := congrArg norm hv
    _ ≤ ∑ i, ‖PiLp.single 2 i (v i)‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => PiLp.norm_single 2 β i _

run_cmd recordBoundary "TWENTY_ONE_LITERAL_L2_NORMS_CONTROL_OPERATOR"

private def pointJet (f : M4 → V0) (z : M4) :
    V0 × ((Fin 4 → V0) × (Fin 4 → Fin 4 → V0)) :=
  (f z, fun i => d1 f i z, fun i j => d2 f i j z)

private def pointMajor (f : M4 → V0) (z : M4) : ℝ :=
  ‖f z‖ + (∑ i : Fin 4, ‖d1 f i z‖) + ∑ i : Fin 4, ∑ j : Fin 4, ‖d2 f i j z‖

private theorem pointMajor_nonneg (f : M4 → V0) (z : M4) : 0 ≤ pointMajor f z := by
  unfold pointMajor
  positivity

private theorem pointJet_le_major (f : M4 → V0) (z : M4) : ‖pointJet f z‖ ≤ pointMajor f z := by
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · change ‖f z‖ ≤ pointMajor f z
    unfold pointMajor
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · apply (pi_norm_le_iff_of_nonneg (pointMajor_nonneg f z)).mpr
    intro i
    change ‖d1 f i z‖ ≤ pointMajor f z
    have h := Finset.single_le_sum (f := fun i : Fin 4 => ‖d1 f i z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact h.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)))
  · apply (pi_norm_le_iff_of_nonneg (pointMajor_nonneg f z)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (pointMajor_nonneg f z)).mpr
    intro j
    change ‖d2 f i j z‖ ≤ pointMajor f z
    have h := Finset.single_le_sum (f := fun j : Fin 4 => ‖d2 f i j z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h' := Finset.single_le_sum (f := fun i : Fin 4 => ∑ j : Fin 4, ‖d2 f i j z‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact h.trans (h'.trans (le_add_of_nonneg_left (by positivity)))

private theorem eLpNorm_finite_point_sum {I : Type*} [Fintype I] {μ : Measure M4}
    (fs : I → M4 → ℝ) :
    eLpNorm (fun z => ∑ i, fs i z) 2 μ ≤ ∑ i, eLpNorm (fs i) 2 μ := by
  have he : (∑ i, fs i) = fun z => ∑ i, fs i z := by
    funext z
    exact Finset.sum_apply z Finset.univ fs
  rw [← he]
  exact eLpNorm_sum_le (μ := μ) (f := fs) (s := Finset.univ) (p := 2) (by norm_num)

private theorem measured_major_bound {μ : Measure M4} {f : M4 → V0} {y : Slots μ}
    (hf : ContDiff ℝ ∞ f) (h : JetRel μ f y) :
    eLpNorm (pointMajor f) 2 μ ≤ 21 * ENNReal.ofReal ‖y‖ := by
  let s0 : M4 → ℝ := fun z => ‖f z‖
  let s1 : Fin 4 → M4 → ℝ := fun i z => ‖d1 f i z‖
  let s2 : Fin 4 → Fin 4 → M4 → ℝ := fun i j z => ‖d2 f i j z‖
  have h0 : eLpNorm s0 2 μ = eLpNorm f 2 μ :=
    eLpNorm_norm f hf.continuous.stronglyMeasurable.aestronglyMeasurable
  have h1 (i : Fin 4) : eLpNorm (s1 i) 2 μ = eLpNorm (d1 f i) 2 μ :=
    eLpNorm_norm _ (d1_smooth hf i).continuous.stronglyMeasurable.aestronglyMeasurable
  have h2 (i j : Fin 4) : eLpNorm (s2 i j) 2 μ = eLpNorm (d2 f i j) 2 μ :=
    eLpNorm_norm _ (d1_smooth (d1_smooth hf j) i).continuous.stronglyMeasurable.aestronglyMeasurable
  have hss1 := eLpNorm_finite_point_sum (μ := μ) s1
  have hss2 := (eLpNorm_finite_point_sum (μ := μ)
    (fun i z => ∑ j : Fin 4, s2 i j z)).trans
      (Finset.sum_le_sum fun i _ => eLpNorm_finite_point_sum (μ := μ) (s2 i))
  have hPlus : eLpNorm (pointMajor f) 2 μ ≤
      eLpNorm s0 2 μ + eLpNorm (fun z => ∑ i, s1 i z) 2 μ +
        eLpNorm (fun z => ∑ i, ∑ j, s2 i j z) 2 μ := by
    let u : M4 → ℝ := fun z => ∑ i, s1 i z
    let v : M4 → ℝ := fun z => ∑ i, ∑ j, s2 i j z
    change eLpNorm (s0 + u + v) 2 μ ≤ _
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) le_rfl)
  have hSum := hPlus.trans (add_le_add (add_le_add le_rfl hss1) hss2)
  simp only [h0,h1,h2] at hSum
  exact hSum.trans (represented_lp_sum_le h)

private theorem physical_slot_bound {P A B : Type*} [MeasurableSpace P]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    (μ : Measure P) (m n : Measure M4) (S : Set P) (hS : MeasurableSet S)
    (c : P → M4) (hc : AEMeasurable c (μ.restrict S))
    (hMap : Measure.map c (μ.restrict S) = n) (densityBound : ℝ≥0∞)
    (hDensity : n ≤ densityBound • m)
    (p : P → A) (hp : AEStronglyMeasurable p μ) (hSupp : Function.support p ⊆ S)
    (r : M4 → B) (hr : AEStronglyMeasurable r n)
    (hNorm : ∀ q ∈ S, ‖p q‖ = ‖r (c q)‖) :
    eLpNorm p 2 μ ≤ densityBound ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm r 2 m := by
  have hMapNorm : AEStronglyMeasurable (fun z => ‖r z‖) (Measure.map c (μ.restrict S)) :=
    hMap.symm ▸ hr.norm
  calc
    _ = eLpNorm p 2 (μ.restrict S) := (eLpNorm_restrict_eq_of_support_subset hp hSupp).symm
    _ = eLpNorm (fun q => ‖p q‖) 2 (μ.restrict S) := (eLpNorm_norm p hp.restrict).symm
    _ = eLpNorm (fun q => ‖r (c q)‖) 2 (μ.restrict S) :=
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hS hNorm)
    _ = eLpNorm (fun z => ‖r z‖) 2 n := by
      exact (eLpNorm_map_measure (p := 2) hMapNorm hc).symm.trans
        (congrArg (fun nu => eLpNorm (fun z => ‖r z‖) 2 nu) hMap)
    _ = eLpNorm r 2 n := eLpNorm_norm r hr
    _ ≤ _ := by
      simpa only [smul_eq_mul] using (eLpNorm_le_of_measure_le_smul (p := 2) (f := r) hDensity)

run_cmd recordBoundary "COMPACT_ORDINARY_SLOT_AND_EXACT_PHYSICAL_DENSITY_NORMS_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_regular_compact_ordinary_jets_have_a_bounded_native_H2_return :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let tr := trivializationAt ad (ASDAdjoint.Fiber E) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let decode := fun y : W0 =>
      ∑ j : Fin ASDDomains.coefficientDimension, y ((fun i : Fin 0 => Fin.elim0 i),j) • bF j;
    let fromLocal := fun (f : V → W0) (q : P) =>
      @ite (ASDAdjoint.Fiber E q) (q ∈ c.source ∧ q ∈ tr.baseSet)
        (Classical.propDecidable _) (tr.symmL ℝ q (decode (f (c q)))) 0;
    ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let muHaar := (volume : Measure V).restrict Q;
      let Pq := c.source ∩ c ⁻¹' Q;
      let L := Lp W0 2 muHaar;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let Jnative := ASDDomains.JetSpace μ 0 2;
      let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
      let Local := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      let Good := fun f : V → W0 => ContDiff ℝ ∞ f ∧ tsupport f ⊆ Q;
      let JetRel := fun (f : V → W0) (y : Local) =>
        (fun z : V => y.1 z) =ᵐ[muHaar] f ∧
        (∀ i, (fun z : V => y.2.1 i z) =ᵐ[muHaar] fun z => fderiv ℝ f z (dir i)) ∧
        (∀ i j, (fun z : V => y.2.2 i j z) =ᵐ[muHaar]
          fun z => fderiv ℝ (fun x => fderiv ℝ f x (dir j)) z (dir i));
      let Z := (Submodule.span ℝ {y : Local | ∃ f, Good f ∧ JetRel f y}).topologicalClosure;
      (∀ f : V → W0, Good f → ∃ y : Local, JetRel f y ∧ y ∈ Z) ∧
      ∃ M > (0 : ℝ), ∃ R : Z →L[ℝ] Jnative,
        (∀ y : Z, R y ∈ Xnative ∧ ‖R y‖ ≤ M * ‖y.val‖) ∧
        (∀ (y : Z) (k : Fin 3),
          (fun q : P => R y k q) =ᵐ[μ.restrict Pqᶜ] fun _ => 0) ∧
        ∀ (y : Z) (f : V → W0), Good f → JetRel f y.val →
          ∃ x : Core,
            (∀ q v, x.val.val q v = fromLocal f q) ∧
            R y = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 x
:= by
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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad μ Adj Tan AdjMap TanMap adjPreferred tanFixed
    hGeom hAdj hTan a V c tr U I0 W0 bF decode fromLocal Q hQ hQU
    muHaar Pq L dir Core Jnative Xnative Local Good JetRel Z
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  let embed := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let W : Submodule ℝ ((V → W0) × Local) := represented Q hQ.isClosed muHaar
  have hGood (w : W) : Good w.val.1 := w.property.1
  have hRel (w : W) : JetRel w.val.1 w.val.2 := w.property.2
  refine ⟨?_, ?_⟩
  · intro f hF
    obtain ⟨y, h⟩ := measured_smooth_slots hQ f hF.1
    exact ⟨y, h, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f,hF,h⟩)⟩
  run_tac liftM (recordBoundary "EXACT_REGISTERED_SMOOTH_SLOTS_AND_PHYSICAL_GEOMETRY_OPENED")
  have hQt : Q ⊆ c.target := fun z hz => (hQU hz).1
  have hBack : MapsTo c.symm Q Pq := by
    intro z hz
    refine ⟨c.map_target (hQt hz), ?_⟩
    change c (c.symm z) ∈ Q
    rw [c.right_inv (hQt hz)]
    exact hz
  let rho := AdjointCoordinateDensity.density G g a
  let dens := muHaar.withDensity (fun z => ENNReal.ofReal (rho z))
  have hPhysical := @OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension.{u}
    K disk ν omega S hGeom a Q hQ hQt
  obtain ⟨hPq, hMap, lo, hi, hlo, hhi, hRho, hLower, hUpper, _⟩ := hPhysical
  have hMapExact : Measure.map c (μ.restrict Pq) = dens := hMap
  have hUpperExact : dens ≤ ENNReal.ofReal hi • muHaar := hUpper
  have hChartMeas : AEMeasurable c (μ.restrict Pq) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ Set.inter_subset_left)
  have hCoreData :=
    @OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores.{u}
      K disk ν omega S hGeom a Q hQ hQU
  have hCores (w : W) : ∃ x : Core,
      (∀ q v, x.val.val q v = fromLocal w.val.1 q) ∧
      Set.EqOn (AdjointTensorChartReadout.localReadout E J (p := 0) g a bF x.val.val) w.val.1 U ∧
      (∀ q ∉ Pq, x.val.val q = 0) := by
    obtain ⟨T, hT, _, hRead, _, hSupport, hMembers⟩ :=
      hCoreData w.val.1 (hGood w).1 (hGood w).2
    obtain ⟨_, x, _, hx⟩ := hMembers hAdj hTan
    refine ⟨x, ?_, ?_, ?_⟩
    · rw [hx]
      exact hT
    · rw [hx]
      exact hRead
    · rw [hx]
      intro q hq
      apply ContinuousMultilinearMap.ext
      intro v
      change T q v = 0
      by_contra hne
      have hmem := hSupport (subset_closure (show q ∈ {q | ∃ v, T q v ≠ 0} from ⟨v,hne⟩))
      obtain ⟨z,hz,rfl⟩ := hmem
      exact hq (hBack ((hGood w).2 hz))
  let core (w : W) : Core := (hCores w).choose
  have hCoreValue (w : W) : ∀ q v, (core w).val.val q v = fromLocal w.val.1 q :=
    (hCores w).choose_spec.1
  have hCoreRead (w : W) :
      Set.EqOn (AdjointTensorChartReadout.localReadout E J (p := 0) g a bF (core w).val.val) w.val.1 U :=
    (hCores w).choose_spec.2.1
  have hCoreZero (w : W) : ∀ q ∉ Pq, (core w).val.val q = 0 :=
    (hCores w).choose_spec.2.2
  run_tac liftM (recordBoundary "PUBLISHED_COMPACT_PHYSICAL_MEASURE_AND_SAME_NATIVE_CORE_ATTACHED")
  let base := ASDDomains.coefficientBasis
  let read (T : ASDAdjoint.CovariantTensor E 0) j :=
    CovariantSobolev.weightedJet ad g Dref.val base (fun _ => 1) T j
  have hReadSupport (w : W) (j : Fin 3) : Function.support (read (core w).val.val j.val) ⊆ Pq := by
    intro q hq
    by_contra hOut
    exact hq (weighted_jets_zero_on_open g Dref.val base (core w).val.val
      hPq.isClosed.isOpen_compl (hCoreZero w) j.val q hOut)
  have hCoreRep (w : W) (j : Fin 3) :
      (fun p : P => embed (core w) j p) =ᵐ[μ] read (core w).val.val j.val :=
    ((core w).val.property.2 j).coeFn_toLp
  let decodeL : W0 →L[ℝ] ad := ∑ j : Fin ASDDomains.coefficientDimension,
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : I0 => ℝ)
      ((fun i : Fin 0 => Fin.elim0 i),j)).smulRight (bF j)
  have hDecode (v : W0) : decodeL v = decode v := by
    simp [decodeL,decode,PiLp.proj,PiLp.projₗ,WithLp.linearEquiv]
  have hLocalAdd (f h : V → W0) (q : P) :
      fromLocal (f+h) q = fromLocal f q + fromLocal h q := by
    by_cases hq : q ∈ c.source ∧ q ∈ tr.baseSet
    · simp only [fromLocal, ite_eq_left hq, ← hDecode, Pi.add_apply, map_add]
    · simp [fromLocal, hq]
  have hLocalSmul (t : ℝ) (f : V → W0) (q : P) :
      fromLocal (t • f) q = t • fromLocal f q := by
    by_cases hq : q ∈ c.source ∧ q ∈ tr.baseSet
    · simp only [fromLocal, ite_eq_left hq, ← hDecode, Pi.smul_apply, map_smul]
    · simp [fromLocal, hq]
  have hadd (w₁ w₂ : W) : (core (w₁+w₂)).val.val = (core w₁).val.val + (core w₂).val.val := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hCoreValue, Pi.add_apply, _root_.add_apply, hCoreValue, hCoreValue]
    exact hLocalAdd w₁.val.1 w₂.val.1 q
  have hsmul (t : ℝ) (w : W) : (core (t • w)).val.val = t • (core w).val.val := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rw [hCoreValue, Pi.smul_apply, _root_.smul_apply, hCoreValue]
    exact hLocalSmul t w.val.1 q
  have haAdd (w₁ w₂ : W) : embed (core (w₁+w₂)) = embed (core w₁) + embed (core w₂) := by
    apply WithLp.ofLp_injective 2
    funext j
    let l₁ := ((core w₁).val.property.2 j).toLp (read (core w₁).val.val j.val)
    let l₂ := ((core w₂).val.property.2 j).toLp (read (core w₂).val.val j.val)
    let l := ((core (w₁+w₂)).val.property.2 j).toLp (read (core (w₁+w₂)).val.val j.val)
    change l = l₁+l₂
    apply Lp.ext
    filter_upwards [((core (w₁+w₂)).val.property.2 j).coeFn_toLp,
      ((core w₁).val.property.2 j).coeFn_toLp, ((core w₂).val.property.2 j).coeFn_toLp,
      Lp.coeFn_add l₁ l₂] with x hl h₁ h₂ hs
    change l x = (l₁+l₂) x
    have hjet := nativeWeightedJetAdd E J g Aref Dref (core w₁).val.val (core w₂).val.val
      (core w₁).val.property.1 (core w₂).val.property.1 j.val
    calc
      l x = read (core (w₁+w₂)).val.val j.val x := hl
      _ = read ((core w₁).val.val + (core w₂).val.val) j.val x :=
        congrArg (fun U : ASDAdjoint.CovariantTensor E 0 => read U j.val x) (hadd w₁ w₂)
      _ = read (core w₁).val.val j.val x + read (core w₂).val.val j.val x := congrFun hjet x
      _ = l₁ x + l₂ x := congrArg₂ (· + ·) h₁.symm h₂.symm
      _ = (l₁+l₂) x := hs.symm
  run_tac liftM (recordBoundary "SAME_NATIVE_LP_ADD")
  have haSmul (c : ℝ) (w : W) : embed (core (c • w)) = c • embed (core w) := by
    apply WithLp.ofLp_injective 2
    funext j
    let l₀ := ((core w).val.property.2 j).toLp (read (core w).val.val j.val)
    let l := ((core (c • w)).val.property.2 j).toLp (read (core (c • w)).val.val j.val)
    change l = c • l₀
    apply Lp.ext
    filter_upwards [((core (c • w)).val.property.2 j).coeFn_toLp, ((core w).val.property.2 j).coeFn_toLp,
      Lp.coeFn_smul c l₀] with x hl h₀ hs
    change l x = (c • l₀) x
    have hjet := nativeWeightedJetSmul E J g Aref Dref (core w).val.val (core w).val.property.1 c j.val
    calc
      l x = read (core (c • w)).val.val j.val x := hl
      _ = read (c • (core w).val.val) j.val x :=
        congrArg (fun U : ASDAdjoint.CovariantTensor E 0 => read U j.val x) (hsmul c w)
      _ = c • read (core w).val.val j.val x := congrFun hjet x
      _ = c • l₀ x := congrArg (c • ·) h₀.symm
      _ = (c • l₀) x := hs.symm
  run_tac liftM (recordBoundary "SAME_NATIVE_LP_SMUL")
  let q : W →ₗ[ℝ] Jnative :=
    { toFun := fun w => embed (core w), map_add' := haAdd, map_smul' := haSmul }
  have hForward :=
    @OriginalASDOrdinaryChartBoundsItsActualForwardCovariantJets.the_same_actual_regular_chart_has_its_forward_covariant_jet_maps.{u}
      K disk ν omega S hGeom a
  obtain ⟨hU, L0, L1, H2, _, _, _, _, _, hJetRead, hJetBound⟩ := hForward
  obtain ⟨C, hC, hCbound⟩ := hJetBound Q hQ hQU
  let op (k : ℕ) := AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k
  let Tj (w : W) (j : ℕ) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref (core w).val.val (core w).val.property.1 j
  let readJ (w : W) (j : ℕ) : V → Coord (CovariantSobolev.tensorRank 0 j) :=
    AdjointTensorChartReadout.localReadout E J g a bF (Tj w j)
  have hSmoothJ (w : W) (j : ℕ) :
      CovariantSobolev.SmoothTensor ad (Tj w j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref
      (core w).val.val (core w).val.property.1 j
  have hCong (k : ℕ) {f h : V → Coord k} (he : Set.EqOn f h U) :
      Set.EqOn (op k f) (op k h) U := by
    intro z hz
    have hgerm : f =ᶠ[𝓝 z] h :=
      Filter.Eventually.mono (hU.mem_nhds hz) (fun _ hz' => he hz')
    change AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k f z =
      AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k h z
    rw [AdjointTensorLocalOperator.tensorOperator_full_value]
    simp only [hgerm.eq_of_nhds, hgerm.fderiv_eq]
  have hChartStep (w : W) (j : ℕ) :
      Set.EqOn (op (CovariantSobolev.tensorRank 0 j) (readJ w j)) (readJ w (j+1)) U := by
    intro z hz
    have hn := AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
      E J g Aref Dref a bF (CovariantSobolev.tensorRank 0 j) (Tj w j) (hSmoothJ w j) z hz
    have hs := AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref
      (core w).val.val (core w).val.property.1 j
    exact hn.trans (congrArg (fun tj =>
      AdjointTensorChartReadout.localReadout E J g a bF tj z) hs.symm)
  have hChart0 (w : W) : Set.EqOn (readJ w 0) w.val.1 U := by
    intro z hz
    have he : Tj w 0 = (core w).val.val :=
      AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref
        (core w).val.val (core w).val.property.1
    change AdjointTensorChartReadout.localReadout E J (p := 0) g a bF (Tj w 0) z = w.val.1 z
    rw [he]
    exact hCoreRead w hz
  have hChart1 (w : W) : Set.EqOn (readJ w 1) (op 0 w.val.1) U :=
    (hChartStep w 0).symm.trans (hCong 0 (hChart0 w))
  have hChart2 (w : W) : Set.EqOn (readJ w 2) (op 1 (op 0 w.val.1)) U :=
    (hChartStep w 1).symm.trans (hCong 1 (hChart1 w))
  have hPhysicalNorm (w : W) (j : Fin 3) (p : P) (hp : p ∈ Pq) :
      ‖read (core w).val.val j.val p‖ = ‖readJ w j.val (c p)‖ := by
    let z := c p
    have hz : z ∈ U := hQU hp.2
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC
      E J g a bF base (Tj w j.val) z hz
    have hEq := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val base (fun _ => 1) (core w).val.val j.val (c.symm z)
      (Tj w j.val (c.symm z))
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref
        (core w).val.val (core w).val.property.1 j.val (c.symm z)).symm
    change read (core w).val.val j.val (c.symm z) = _ at hEq
    simp only [one_smul] at hEq
    rw [← hEq] at hNorm
    change ‖readJ w j.val z‖ = ‖read (core w).val.val j.val (c.symm z)‖ at hNorm
    rw [show c.symm z = p from c.left_inv hp.1] at hNorm
    exact hNorm.symm
  run_tac liftM (recordBoundary "ACTUAL_FIRST_AND_SECOND_FORWARD_SLOTS_AND_PHYSICAL_NORMS_ATTACHED")
  let Kbound : NNReal := ⟨1+C, by positivity⟩
  have hOneK : (1 : ℝ) ≤ Kbound := le_add_of_nonneg_right hC.le
  have hCK : C ≤ (Kbound : ℝ) := le_add_of_nonneg_left (by norm_num)
  have hAt (w : W) (j : Fin 3) (z : V) (hz : z ∈ Q) :
      ‖readJ w j.val z‖ ≤ (Kbound : ℝ) * pointMajor w.val.1 z := by
    have hmaj := pointJet_le_major w.val.1 z
    have hpos := pointMajor_nonneg w.val.1 z
    have hread := (hJetRead w.val.1 (hGood w).1.contDiffOn).2 z (hQU hz)
    fin_cases j
    · change ‖readJ w 0 z‖ ≤ _
      rw [hChart0 w (hQU hz)]
      calc
        ‖w.val.1 z‖ ≤ pointMajor w.val.1 z := (norm_fst_le (pointJet w.val.1 z)).trans hmaj
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOneK hpos
    · change ‖readJ w 1 z‖ ≤ _
      have he : L0 z ((pointJet w.val.1 z).1, (pointJet w.val.1 z).2.1) = op 0 w.val.1 z := hread.1
      rw [hChart1 w (hQU hz), ← he]
      calc
        _ ≤ ‖L0 z‖ * ‖((pointJet w.val.1 z).1, (pointJet w.val.1 z).2.1)‖ :=
          (L0 z).le_opNorm _
        _ ≤ _ := mul_le_mul ((hCbound z hz).1.trans hCK)
          (norm_prod_le_iff.mpr ⟨(norm_fst_le (pointJet w.val.1 z)).trans hmaj,
            (norm_fst_le (pointJet w.val.1 z).2).trans ((norm_snd_le (pointJet w.val.1 z)).trans hmaj)⟩)
          (norm_nonneg _) Kbound.coe_nonneg
    · change ‖readJ w 2 z‖ ≤ _
      have he : H2 z (pointJet w.val.1 z) = op 1 (op 0 w.val.1) z := hread.2
      rw [hChart2 w (hQU hz), ← he]
      exact ((H2 z).le_opNorm _).trans
        (mul_le_mul ((hCbound z hz).2.2.trans hCK) hmaj (norm_nonneg _) Kbound.coe_nonneg)
  have hMeasHaar (w : W) (j : Fin 3) : AEStronglyMeasurable (readJ w j.val) muHaar := by
    have hcont : ContinuousOn (readJ w j.val) Q :=
      ((AdjointTensorChartReadout.localReadout_smooth E J g a bF (Tj w j.val)
        (hSmoothJ w j.val)).continuousOn.mono hQU)
    exact (aemeasurable_restrict_of_measurable_subtype hQ.measurableSet
      hcont.domRestrict.measurable).aestronglyMeasurable
  have hBoundRead (w : W) (j : Fin 3) :
      eLpNorm (readJ w j.val) 2 muHaar ≤ (Kbound : ℝ≥0∞) * (21 * ENNReal.ofReal ‖w.val.2‖) := by
    have he : ∀ᵐ z ∂muHaar, ‖readJ w j.val z‖₊ ≤ Kbound * ‖pointMajor w.val.1 z‖₊ := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      rw [← NNReal.coe_le_coe]
      simpa only [coe_nnnorm, NNReal.coe_mul, Real.norm_of_nonneg (pointMajor_nonneg w.val.1 z)]
        using hAt w j z hz
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hMeasHaar w j) he 2
    change eLpNorm (readJ w j.val) 2 muHaar ≤
      (Kbound : ℝ≥0∞) * eLpNorm (pointMajor w.val.1) 2 muHaar at h
    exact h.trans (mul_le_mul_of_nonneg_left (measured_major_bound (hGood w).1 (hRel w)) zero_le)
  let power : ℝ := (1 / (2 : ℝ≥0∞)).toReal
  let B : ℝ≥0∞ := (ENNReal.ofReal hi) ^ power * (Kbound : ℝ≥0∞) * 21
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    ENNReal.coe_ne_top) (by norm_num)
  have hj (w : W) (j : Fin 3) : ‖q w j‖ ≤ B.toReal * ‖w.val.2‖ := by
    have hc : AEStronglyMeasurable (readJ w j.val) dens :=
      (hMeasHaar w j).mono_ac (Measure.absolutelyContinuous_of_le_smul hUpperExact)
    have hNorm := physical_slot_bound μ muHaar dens Pq hPq.measurableSet c hChartMeas hMapExact
      (ENNReal.ofReal hi) hUpperExact (read (core w).val.val j.val)
      ((core w).val.property.2 j).aestronglyMeasurable (hReadSupport w j)
      (readJ w j.val) hc (hPhysicalNorm w j)
    have hLe : eLpNorm (read (core w).val.val j.val) 2 μ ≤ B * ENNReal.ofReal ‖w.val.2‖ := by
      calc
        _ ≤ (ENNReal.ofReal hi) ^ power * eLpNorm (readJ w j.val) 2 muHaar := hNorm
        _ ≤ (ENNReal.ofReal hi) ^ power * ((Kbound : ℝ≥0∞) *
            (21 * ENNReal.ofReal ‖w.val.2‖)) :=
          mul_le_mul_of_nonneg_left (hBoundRead w j) zero_le
        _ = _ := by
          dsimp only [B]
          ac_rfl
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) hLe
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at hReal
    change ‖embed (core w) j‖ ≤ _
    rw [Lp.norm_def, eLpNorm_congr_ae (hCoreRep w j)]
    exact hReal
  let M := 1 + 3 * B.toReal
  have hM : 0 < M := by dsimp [M]; positivity
  have hUniform (w : W) : ‖q w‖ ≤ M * ‖w.val.2‖ := by
    calc
      _ ≤ ∑ j : Fin 3, ‖q w j‖ := piLp_two_norm_le_sum (q w)
      _ ≤ ∑ _ : Fin 3, B.toReal * ‖w.val.2‖ := Finset.sum_le_sum fun j _ => hj w j
      _ = (3 * B.toReal) * ‖w.val.2‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (norm_nonneg _)
  run_tac liftM (recordBoundary "TRUE_NATIVE_H2_NORM_BOUNDED_BY_SAME_MEASURED_ORDINARY_JETS")
  let outside := fun (j : Fin 3) (x : Jnative) => restrictLpL
    (μ := μ) (η := μ.restrict Pqᶜ) Measure.restrict_le_self (x j)
  let Kclose : Set Jnative := Xnative ∩ ⋂ j : Fin 3, {x | outside j x = 0}
  have hOutsideCont (j : Fin 3) : Continuous (outside j) :=
    (restrictLpL (μ := μ) (η := μ.restrict Pqᶜ) Measure.restrict_le_self).continuous.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun k : Fin 3 =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 k.val) 2 μ) j).continuous
  have hX : IsClosed Xnative := isClosed_closure (s := Set.range embed)
  have hK : IsClosed Kclose := hX.inter
    (isClosed_iInter fun j => isClosed_eq (hOutsideCont j) continuous_const)
  have hq (w : W) : q w ∈ Kclose := by
    refine ⟨subset_closure ⟨core w,rfl⟩, Set.mem_iInter.mpr fun j => ?_⟩
    apply (restrictLpL_zero_iff Measure.restrict_le_self (q w j)).mpr
    exact (hCoreRep w j).restrict.trans
      ((ae_restrict_mem hPq.isClosed.measurableSet.compl).mono fun p hp =>
        notMem_support.mp (fun h => hp (hReadSupport w j h)))
  letI : CompleteSpace Jnative := inferInstanceAs
    (CompleteSpace (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 2))
  obtain ⟨R,hR,hValue⟩ := bounded_return_on_represented_closure W q Kclose hK hq M hUniform
  refine ⟨M,hM,R,fun y => ⟨(hR y).1.1,(hR y).2⟩, ?_, ?_⟩
  · intro y j
    exact (restrictLpL_zero_iff Measure.restrict_le_self (R y j)).mp
      (Set.mem_iInter.mp (hR y).1.2 j)
  · intro y f hF hJ
    let w : W := ⟨(f,y.val),hF,hJ⟩
    exact ⟨core w,hCoreValue w,hValue y w rfl⟩

run_cmd recordBoundary "ACTUAL_REGULAR_H2_RETURN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactOrdinaryJetsReturnToTheActualH2Completion
