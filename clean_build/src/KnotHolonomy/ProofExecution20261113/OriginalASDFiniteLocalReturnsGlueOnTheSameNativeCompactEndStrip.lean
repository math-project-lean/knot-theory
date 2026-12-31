import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOrbifoldBumpActsOnTheSameNativeH2
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.ProofExecution20261113

open scoped BigOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFiniteLocalReturnsGlueOnTheSameNativeCompactEndStrip

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1331:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c2f0359be379_B1331_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open _root_.Topology
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

private theorem finite_plateau_cover {M I : Type*} [TopologicalSpace M]
    (A : Set M) (hA : IsCompact A) (plate : I → Set M) (hOpen : ∀ i, IsOpen (plate i))
    (hCover : A ⊆ ⋃ i, plate i) :
    ∃ (n : ℕ) (idx : Fin n → I), A ⊆ ⋃ i : Fin n, plate (idx i) := by
  classical
  obtain ⟨chosen, hChosen⟩ := hA.elim_finite_subcover plate hOpen hCover
  let e := chosen.equivFin
  let idx : Fin chosen.card → I := fun i => (e.symm i).val
  refine ⟨chosen.card, idx, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hChosen hx)
  let j : Fin chosen.card := e ⟨i, hi⟩
  have he : idx j = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
  exact Set.mem_iUnion.mpr ⟨j, he.symm ▸ hxi⟩

private theorem square_sum_pos_of_one {n : ℕ} {a : Fin n → ℝ} (i : Fin n) (hi : a i = 1) :
    0 < ∑ j : Fin n, (a j) ^ 2 := by
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = (a i) ^ 2 := by rw [hi, one_pow]
    _ ≤ ∑ j : Fin n, (a j) ^ 2 := Finset.single_le_sum
      (f := fun j => (a j) ^ 2) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)

private theorem measured_finite_sum {P Z I : Type*} [MeasurableSpace P] [Fintype I]
    [NormedAddCommGroup Z] {μ : Measure P} (f : I → Lp Z 2 μ) :
    (fun p => (∑ i, f i) p) =ᵐ[μ] fun p => ∑ i, f i p := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f] with p hp
  exact hp.trans (Finset.sum_apply p Finset.univ _)


theorem the_same_actual_compact_end_strip_has_one_native_h2_return_from_its_local_returns :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  0 < ν →
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
  let Jet := ASDDomains.JetSpace μ 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let C := S.atlas.charts;
  let U := fun s : Completion.Surface disk => ASDGeometry.uniformizingSource G ν (C s).chart;
  let cover := fun s : Completion.Surface disk => ASDGeometry.uniformizingMap G ν (C s).chart;
  let Lift := fun h : M → ℝ =>
    ∀ s : Completion.Surface disk,
      ContDiffOn ℝ ∞ (h ∘ cover s) (U s) ∧
      ∀ j : ℤ, Set.EqOn ((h ∘ cover s) ∘ ASDAdjoint.deckCoordinates ν j)
        (h ∘ cover s) (U s);
  ∀ (β : M → ℝ), Continuous β → HasCompactSupport β →
    (∀ p : M, β p ∈ Icc (0 : ℝ) 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => β p.val) → Lift β →
  ∀ (I : Type u) (plate wider Ksupp : I → Set M) (bump : I → M → ℝ),
    (∀ i, IsOpen (plate i) ∧ IsOpen (wider i) ∧ IsCompact (Ksupp i) ∧ Ksupp i ⊆ wider i) →
    (tsupport β ⊆ ⋃ i, plate i) →
    (∀ i, Continuous (bump i) ∧ (∀ p : M, bump i p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ plate i, bump i p = 1) ∧ tsupport (bump i) ⊆ Ksupp i ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => bump i p.val) ∧ Lift (bump i)) →
  ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
  ∀ (L : Type v) [NormedAddCommGroup L] [NormedSpace ℝ L],
  ∀ (Value : L →L[ℝ] Lp Z 2 μ) (Rloc : I → L →L[ℝ] X),
    (∀ (i : I) (f : L),
      (fun p : P => (Rloc i f).val.ofLp 0 p) =ᵐ[μ.restrict {p : P | p.val ∈ wider i}]
        fun p => Value f p) →
  ∃ (n : ℕ) (idx : Fin n → I) (ρ : Fin n → M → ℝ) (R : L →L[ℝ] X),
    (tsupport β ⊆ ⋃ i : Fin n, plate (idx i)) ∧
    (∀ i, Continuous (ρ i) ∧ HasCompactSupport (ρ i) ∧
      tsupport (ρ i) ⊆ tsupport β ∩ Ksupp (idx i) ∧
      (∀ p : M, ρ i p ∈ Icc (0 : ℝ) 1) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => ρ i p.val) ∧ Lift (ρ i)) ∧
    (∀ p : P, (∑ i : Fin n, ρ i p.val) = (β p.val)^2) ∧
    (∀ f : L, (fun p : P => (R f).val.ofLp 0 p) =ᵐ[μ]
      fun p => (β p.val)^2 • Value f p) ∧
    (∀ (f : L) (j : Fin 3), (fun p : P => (R f).val.ofLp j p) =ᵐ[
      μ.restrict {p : P | p.val ∉ tsupport β}] fun _ => 0)

:= by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom Adj Tan AdjMap TanMap adjPreferred tanFixed hPreferred hTan hν
    μ Core Native Jet coreJet Z C U cover Lift β hβ hβCompact hβBound hβSmooth hβLift
    I plate wider Ksupp bump hSets hCover hBump X hX L _ _ Value Rloc hRead
  obtain ⟨n,idx,hIdx⟩ := finite_plateau_cover (tsupport β) hβCompact plate (fun i => (hSets i).1) hCover
  let a (i : Fin n) : M → ℝ := bump (idx i)
  let D (q : M) : ℝ := ∑ i : Fin n, (a i q)^2
  let ρ (i : Fin n) (q : M) : ℝ := (β q)^2 * (a i q)^2 / D q
  have denPos (q : M) (hq : q ∈ tsupport β) : 0 < D q := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hIdx hq)
    exact square_sum_pos_of_one i ((hBump (idx i)).2.2.1 q hi)
  have denNonneg (q : M) : 0 ≤ D q := Finset.sum_nonneg fun i _ => sq_nonneg (a i q)
  have denContinuous : Continuous D :=
    continuous_finsetSum _ fun i _ => (hBump (idx i)).1.pow 2
  have denSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => D q.val) :=
    contMDiff_finsetSum fun i _ => (hBump (idx i)).2.2.2.2.1.pow 2
  have βZero (q : M) (hq : q ∉ tsupport β) : β q = 0 :=
    notMem_support.mp (fun h => hq (subset_closure h))
  have ρZero (i : Fin n) (q : M) (hq : q ∉ tsupport β) : ρ i q = 0 := by
    simp [ρ,βZero q hq]
  have ρZeroBump (i : Fin n) (q : M) (hq : q ∉ Ksupp (idx i)) : ρ i q = 0 := by
    have hb : a i q = 0 := notMem_support.mp fun h => hq ((hBump (idx i)).2.2.2.1 (subset_closure h))
    simp [ρ,hb]
  have ρSupport (i : Fin n) : tsupport (ρ i) ⊆ tsupport β ∩ Ksupp (idx i) := by
    have hClosed : IsClosed (tsupport β ∩ Ksupp (idx i)) :=
      isClosed_closure.inter (hSets (idx i)).2.2.1.isClosed
    apply closure_minimal _ hClosed
    intro q hq
    change ρ i q ≠ 0 at hq
    change q ∈ tsupport β ∧ q ∈ Ksupp (idx i)
    constructor
    · by_contra hn
      exact hq (ρZero i q hn)
    · by_contra hn
      exact hq (ρZeroBump i q hn)
  have ρCompact (i : Fin n) : HasCompactSupport (ρ i) :=
    hβCompact.of_isClosed_subset isClosed_closure ((ρSupport i).trans inter_subset_left)
  have ρBound (i : Fin n) (q : M) : ρ i q ∈ Icc (0 : ℝ) 1 := by
    by_cases hq : D q = 0
    · simp [ρ,hq]
    have hd : 0 < D q := lt_of_le_of_ne (denNonneg q) (Ne.symm hq)
    have hβ2 : (β q)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hβBound q).1 (hβBound q).2 2
    have ha (i : Fin n) : (a i q)^2 ≤ D q :=
      Finset.single_le_sum (f := fun i => (a i q)^2) (fun j _ => sq_nonneg (a j q)) (Finset.mem_univ i)
    exact ⟨div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hd.le,
      (div_le_one hd).2 ((mul_le_of_le_one_left (sq_nonneg _) hβ2).trans (ha i))⟩
  have ρSum (q : M) : (∑ i, ρ i q) = (β q)^2 := by
    by_cases hq : q ∈ tsupport β
    · change (∑ i, (β q)^2 * (a i q)^2 / D q) = _
      rw [← Finset.sum_div,← Finset.mul_sum]
      change (β q)^2 * D q / D q = _
      exact mul_div_cancel_right₀ _ (denPos q hq).ne'
    · simp [βZero q hq,fun i => ρZero i q hq]
  have ρContinuous (i : Fin n) : Continuous (ρ i) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q ∈ tsupport β
    · exact ((hβ.continuousAt.pow 2).mul ((hBump (idx i)).1.continuousAt.pow 2)).div
        denContinuous.continuousAt (denPos q hq).ne'
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hq] with q' hq'
      exact ρZero i q' hq'
  let offβ : Set P := {q : P | q.val ∉ tsupport β}
  have offOpen : IsOpen offβ := isClosed_closure.isOpen_compl.preimage
    (continuous_subtype_val : Continuous (Subtype.val : P → M))
  have ρSmooth (i : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => ρ i q.val) := by
    intro q
    by_cases hq : q.val ∈ tsupport β
    · exact ((hβSmooth.contMDiffAt.pow 2).mul ((hBump (idx i)).2.2.2.2.1.contMDiffAt.pow 2)).div₀
        denSmooth.contMDiffAt (denPos q.val hq).ne'
    · apply contMDiffAt_const.congr_of_eventuallyEq
      filter_upwards [offOpen.eventually_mem hq] with y hy
      exact ρZero i y.val hy
  run_tac liftM (recordBoundary "FINITE_NATIVE_SQUARES_AND_SUPPORT")
  have ρLift (i : Fin n) : Lift (ρ i) := by
    intro s
    have hU : IsOpen (U s) := ASDGeometry.uniformizingSource_isOpen G ν (C s).chart
    have hCoverContinuous : ContinuousOn (cover s) (U s) :=
      (C s).chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun z hz => hz)
    have hβS : ContDiffOn ℝ ∞ (β ∘ cover s) (U s) := (hβLift s).1
    have haS (j : Fin n) : ContDiffOn ℝ ∞ (a j ∘ cover s) (U s) :=
      ((hBump (idx j)).2.2.2.2.2 s).1
    have hDS : ContDiffOn ℝ ∞ (D ∘ cover s) (U s) :=
      ContDiffOn.sum fun j _ => (haS j).pow 2
    refine ⟨?_,?_⟩
    · intro z hz
      have hzN := hU.mem_nhds hz
      by_cases hc : cover s z ∈ tsupport β
      · have hβz := hβS.contDiffAt hzN
        have haz := (haS i).contDiffAt hzN
        have hDz := hDS.contDiffAt hzN
        exact (((hβz.pow 2).mul (haz.pow 2)).div hDz (denPos (cover s z) hc).ne').contDiffWithinAt
      · have hg := (hCoverContinuous.continuousAt hzN).preimage_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hc)
        have he : (ρ i ∘ cover s) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hg] with z' hz'
          exact ρZero i (cover s z') hz'
        exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
    · intro k z hz
      have hb : β (cover s (ASDAdjoint.deckCoordinates ν k z)) = β (cover s z) := (hβLift s).2 k hz
      have ha (j : Fin n) : a j (cover s (ASDAdjoint.deckCoordinates ν k z)) = a j (cover s z) :=
        ((hBump (idx j)).2.2.2.2.2 s).2 k hz
      have hD : D (cover s (ASDAdjoint.deckCoordinates ν k z)) = D (cover s z) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ha j]
      change ρ i (cover s (ASDAdjoint.deckCoordinates ν k z)) = ρ i (cover s z)
      simp only [ρ,hb,ha i,hD]
  have physicalMul (i : Fin n) : ∃ A : X →L[ℝ] X,
      (∀ x : X, (fun p : P => (A x).val.ofLp 0 p) =ᵐ[μ]
        fun p => ρ i p.val • x.val.ofLp 0 p) ∧
      ∀ (x : X) (j : Fin 3), (fun p : P => (A x).val.ofLp j p) =ᵐ[
        μ.restrict {p : P | p.val ∉ tsupport (ρ i)}] fun _ => 0 := by
    obtain ⟨A,_,h0,hJ⟩ :=
      OriginalASDCompactOrbifoldBumpActsOnTheSameNativeH2.the_actual_compact_orbifold_scalar_bump_multiplies_the_same_native_h2_completion
        S hGeom hPreferred hTan hν (ρ i) (ρContinuous i) (ρCompact i) (ρSmooth i) (ρLift i) X hX
    exact ⟨A,h0,hJ⟩
  choose Mul hMulZero hMulSupp using physicalMul
  let R : L →L[ℝ] X := ∑ i : Fin n, (Mul i).comp (Rloc (idx i))
  let Zj (j : Fin 3) :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val
  let proj (j : Fin 3) : X →L[ℝ] Lp (Zj j) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 _ j).comp X.subtypeL
  have summation (f : L) (j : Fin 3) : (fun p : P => proj j (R f) p) =ᵐ[μ]
      fun p => ∑ i : Fin n, proj j (Mul i (Rloc (idx i) f)) p := by
    have heq : proj j (R f) = ∑ i : Fin n, proj j (Mul i (Rloc (idx i) f)) := by
      simp only [R,sum_apply,ContinuousLinearMap.comp_apply,map_sum]
    rw [heq]
    exact measured_finite_sum (fun i => proj j (Mul i (Rloc (idx i) f)))
  run_tac liftM (recordBoundary "SAME_NATIVE_MULTIPLIERS_AND_FINITE_RETURN")
  refine ⟨n,idx,ρ,R,hIdx,fun i => ⟨ρContinuous i,ρCompact i,ρSupport i,ρBound i,ρSmooth i,ρLift i⟩,
    fun p => ρSum p.val,?_,?_⟩
  · intro f
    have hEach (i : Fin n) : (fun p : P => proj 0 (Mul i (Rloc (idx i) f)) p) =ᵐ[μ]
        fun p => ρ i p.val • Value f p := by
      let W : Set P := {p : P | p.val ∈ wider (idx i)}
      have hOpen : IsOpen W := (hSets (idx i)).2.1.preimage (continuous_subtype_val : Continuous (Subtype.val : P → M))
      have ha := (ae_restrict_iff' (μ := μ) hOpen.measurableSet).mp (hRead (idx i) f)
      filter_upwards [hMulZero i (Rloc (idx i) f),ha] with p hMul hLocal
      change proj 0 (Mul i (Rloc (idx i) f)) p =
        ρ i p.val • proj 0 (Rloc (idx i) f) p at hMul
      rw [hMul]
      by_cases hp : p ∈ W
      · exact congrArg (fun z : Z => ρ i p.val • z) (hLocal hp)
      · have hK : p.val ∉ Ksupp (idx i) := fun h => hp ((hSets (idx i)).2.2.2 h)
        rw [ρZeroBump i p.val hK]
        simp
    have hAll : ∀ᵐ p ∂μ, ∀ i : Fin n, proj 0 (Mul i (Rloc (idx i) f)) p = ρ i p.val • Value f p :=
      ae_all_iff.mpr hEach
    have hF := summation f 0
    change (fun p : P => proj 0 (R f) p) =ᵐ[μ] fun p => (β p.val)^2 • Value f p
    filter_upwards [hF,hAll] with p hs he
    calc
      _ = ∑ i : Fin n, proj 0 (Mul i (Rloc (idx i) f)) p := hs
      _ = ∑ i : Fin n, ρ i p.val • Value f p := Finset.sum_congr rfl fun i _ => he i
      _ = (β p.val)^2 • Value f p := by rw [← Finset.sum_smul,ρSum p.val]
  · intro f j
    have hAll : ∀ᵐ p ∂(μ.restrict offβ), ∀ i : Fin n, proj j (Mul i (Rloc (idx i) f)) p = 0 := by
      apply ae_all_iff.mpr
      intro i
      have hSub : offβ ⊆ {p : P | p.val ∉ tsupport (ρ i)} :=
        fun p hp h => hp ((ρSupport i h).1)
      exact (hMulSupp i (Rloc (idx i) f) j).filter_mono
        (ae_mono (Measure.restrict_mono hSub le_rfl))
    have hF := (summation f j).restrict (s := offβ)
    change (fun p : P => proj j (R f) p) =ᵐ[μ.restrict offβ] fun _ => 0
    filter_upwards [hF,hAll] with p hs he
    calc
      _ = ∑ i : Fin n, proj j (Mul i (Rloc (idx i) f)) p := hs
      _ = 0 := Finset.sum_eq_zero fun i _ => he i

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFiniteLocalReturnsGlueOnTheSameNativeCompactEndStrip
