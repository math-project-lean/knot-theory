import KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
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
        ∀ (s : Completion.Surface disk) (z : V),
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Φ := ASDGeometry.uniformizingMap G ν C.chart;
          z ∈ U →
          ∃ J₀ : Finset ℕ, ∀ᶠ y in 𝓝 z, ∀ i ∉ J₀, η i (Φ y) = 0


private theorem exhaustionShells {M : Type*} [TopologicalSpace M] [T2Space M]
    (K : CompactExhaustion M) :
    ∃ A O : ℕ → Set M,
      (∀ n, IsCompact (A n) ∧ IsOpen (O n) ∧ A n ⊆ O n) ∧
      (∀ x : M, ∃ n, x ∈ A n) ∧ LocallyFinite O := by
  classical
  let A : ℕ → Set M
    | 0 => K 1
    | n + 1 => K (n + 2) \ interior (K (n + 1))
  let O : ℕ → Set M
    | 0 => interior (K 2)
    | n + 1 => interior (K (n + 3)) \ K n
  refine ⟨A, O, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      exact ⟨K.isCompact 1, isOpen_interior, K.subset_interior_succ 1⟩
    | succ n =>
      refine ⟨(K.isCompact (n + 2)).diff isOpen_interior,
        isOpen_interior.sdiff (K.isCompact n).isClosed, ?_⟩
      intro x hx
      exact ⟨K.subset_interior_succ (n + 2) hx.1,
        fun hxK => hx.2 (K.subset_interior_succ n hxK)⟩
  · intro x
    obtain ⟨k, hk⟩ := K.exists_mem x
    have he : ∃ n : ℕ, x ∈ K (n + 1) := ⟨k, K.subset_succ k hk⟩
    have hx := Nat.find_spec he
    cases hn : Nat.find he with
    | zero =>
      exact ⟨0, by simpa only [hn] using hx⟩
    | succ n =>
      refine ⟨n + 1, ?_, ?_⟩
      · simpa only [hn, Nat.succ_eq_add_one, Nat.add_assoc] using hx
      · intro hInt
        have hmin : Nat.find he ≤ n := Nat.find_min' he (interior_subset hInt)
        omega
  · intro x
    obtain ⟨k, hk⟩ := K.exists_mem x
    let T := interior (K (k + 1))
    refine ⟨T, isOpen_interior.mem_nhds (K.subset_interior_succ k hk),
      (Set.finite_Iic (k + 1)).subset ?_⟩
    intro i hi
    change i ≤ k + 1
    by_contra! hlarge
    cases i with
    | zero => omega
    | succ n =>
      obtain ⟨y, hyO, hyT⟩ := hi
      have hle : k + 1 ≤ n := by omega
      exact hyO.2 (K.subset hle (interior_subset hyT))

private theorem closure_compact_of_subset_compact {M : Type*} [TopologicalSpace M]
    [T2Space M] {W B : Set M} (hB : IsCompact B) (hWB : W ⊆ B) :
    IsCompact (closure W) :=
  hB.of_isClosed_subset isClosed_closure (closure_minimal hWB hB.isClosed)

private theorem embeddedWindowsLocallyFinite {M : Type*} [TopologicalSpace M]
    {N : ℕ → ℕ} {w : (n : ℕ) → Fin (N n) → Set M} {O : ℕ → Set M}
    (hO : LocallyFinite O) (hw : ∀ n i, w n i ⊆ O n)
    (e : (Σ n, Fin (N n)) ↪ ℕ) :
    LocallyFinite (Function.extend e (fun j => w j.1 j.2) (fun _ => ∅)) := by
  classical
  let W : ℕ → Set M := Function.extend e (fun j => w j.1 j.2) (fun _ => ∅)
  change LocallyFinite W
  intro x
  obtain ⟨T, hT, hFinite⟩ := hO x
  let I := hFinite.toFinset.sigma (fun n => (Finset.univ : Finset (Fin (N n))))
  refine ⟨T, hT, (I.map e).finite_toSet.subset ?_⟩
  intro i hi
  by_cases h : ∃ j, e j = i
  · obtain ⟨⟨n, j⟩, rfl⟩ := h
    have hWi : W (e ⟨n, j⟩) = w n j :=
      e.injective.extend_apply _ _ _
    rw [Set.mem_ofPred_eq, hWi] at hi
    obtain ⟨y, hyW, hyT⟩ := hi
    have hn : n ∈ hFinite.toFinset :=
      hFinite.mem_toFinset.mpr ⟨y, hw n j hyW, hyT⟩
    exact Finset.mem_map.mpr
      ⟨⟨n, j⟩, Finset.mem_sigma.mpr ⟨hn, Finset.mem_univ j⟩, rfl⟩
  · have hWi : W i = ∅ := Function.extend_apply' _ _ _ h
    rw [Set.mem_ofPred_eq, hWi] at hi
    exact (Set.notMem_empty _ hi.choose_spec.1).elim

private theorem finiteSupportGerm {M : Type*} [TopologicalSpace M]
    {ρ : ℕ → M → ℝ} (hρ : LocallyFinite (fun i => tsupport (ρ i))) (x : M) :
    ∃ J : Finset ℕ, ∀ᶠ y in 𝓝 x, ∀ i ∉ J, ρ i y = 0 := by
  classical
  obtain ⟨T, hT, hFinite⟩ := hρ x
  refine ⟨hFinite.toFinset, ?_⟩
  filter_upwards [hT] with y hy i hi
  by_contra hn
  exact hi (hFinite.mem_toFinset.mpr ⟨y, subset_tsupport (ρ i) hn, hy⟩)

private theorem finsum_eq_finset_of_zero_off {ρ : ℕ → ℝ} {J : Finset ℕ}
    (h : ∀ i ∉ J, ρ i = 0) : (∑ᶠ i, ρ i) = ∑ i ∈ J, ρ i := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  exact hi (h i hn)

private theorem term_le_nonnegative_finsum {ρ : ℕ → ℝ} {J : Finset ℕ}
    (hρ : ∀ i, 0 ≤ ρ i) (h : ∀ i ∉ J, ρ i = 0) (i : ℕ) :
    ρ i ≤ ∑ᶠ j, ρ j := by
  rw [finsum_eq_finset_of_zero_off h]
  by_cases hi : i ∈ J
  · exact Finset.single_le_sum (fun j _ => hρ j) hi
  · rw [h i hi]
    exact Finset.sum_nonneg (fun j _ => hρ j)



set_option linter.style.haveILetI false in
theorem the_same_original_ambient_has_one_countable_locally_finite_orbifold_partition :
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
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨A, O, hAO, hACover, hOFinite⟩ := exhaustionShells (CompactExhaustion.choice M)

  have hEach (n : ℕ) : ∃ (N : ℕ) (w : Fin N → Set M),
      (∀ i, IsOpen (w i) ∧ IsCompact (closure (w i)) ∧ closure (w i) ⊆ O n ∧
        (RegularWindow (w i) ∨ AxisWindow (w i))) ∧
      A n ⊆ ⋃ i, w i ∧
      ∃ b : Fin N → M → ℝ,
        (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (b i) ∧ HasCompactSupport (b i) ∧
          tsupport (b i) ⊆ w i ∧ (∀ q, 0 ≤ b i q ∧ b i q ≤ 1) ∧ SmoothLift (b i)) ∧
        ∀ q ∈ A n, ∑ i, b i q = 1 := by
    obtain ⟨N, w, hw, hCover, b, hb, hSum, _⟩ :=
      OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles
          S hν hGeom (A n) (O n) (hAO n).1 (hAO n).2.1 (hAO n).2.2 L rOrd rAxis
            (fun a _ => hOrdRadius a) (fun s _ => hAxisRadius s)
    refine ⟨N, w, ?_, hCover, b, hb, hSum⟩
    intro i
    obtain ⟨hOpen, hClose, hShape⟩ := hw i
    rcases hShape with hReg | hAx
    · obtain ⟨a, r, _, hr, hrOrd, hDomain, hImage, hCompact, _, hCutoff⟩ := hReg
      have hClosureCompact : IsCompact (closure (w i)) :=
        closure_compact_of_subset_compact hCompact
          (hImage ▸ image_mono (image_mono Metric.ball_subset_closedBall))
      exact ⟨hOpen, hClosureCompact, hClose, Or.inl
        ⟨a, r, mem_univ _, hr, hrOrd, hDomain, hImage, hCompact, subset_univ _, hCutoff⟩⟩
    · obtain ⟨s, r, _, hr, hrAxis, hCenter, hAtCenter, hFix, hDomain, hImage, hCompact, _,
        hBall, hShell, hCutoff⟩ := hAx
      have hClosureCompact : IsCompact (closure (w i)) :=
        closure_compact_of_subset_compact hCompact
          (hImage ▸ image_mono Metric.ball_subset_closedBall)
      exact ⟨hOpen, hClosureCompact, hClose, Or.inr
        ⟨s, r, mem_univ _, hr, hrAxis, hCenter, hAtCenter, hFix, hDomain, hImage,
          hCompact, subset_univ _, hBall, hShell, hCutoff⟩⟩
  choose N w hw hCover b hb hSum using hEach
  let Index := Σ n : ℕ, Fin (N n)
  let e : Index ↪ ℕ := Classical.choice (countable_iff_nonempty_embedding.mp inferInstance)
  let W : ℕ → Set M := Function.extend e (fun j => w j.1 j.2) (fun _ => ∅)
  let ρ : ℕ → M → ℝ := Function.extend e (fun j => b j.1 j.2) (fun _ => 0)
  have hWApply (j : Index) : W (e j) = w j.1 j.2 := e.injective.extend_apply _ _ _
  have hρApply (j : Index) : ρ (e j) = b j.1 j.2 := e.injective.extend_apply _ _ _
  have hWEmpty (i : ℕ) (hi : ¬ ∃ j, e j = i) : W i = ∅ :=
    Function.extend_apply' _ _ _ hi
  have hρEmpty (i : ℕ) (hi : ¬ ∃ j, e j = i) : ρ i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hWFinite : LocallyFinite W :=
    embeddedWindowsLocallyFinite hOFinite (fun n i => subset_closure.trans (hw n i).2.2.1) e
  have hW (i : ℕ) : IsOpen (W i) ∧ IsCompact (closure (W i)) ∧
      (W i = ∅ ∨ RegularWindow (W i) ∨ AxisWindow (W i)) := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨⟨n, j⟩, rfl⟩ := hi
      rw [hWApply]
      exact ⟨(hw n j).1, (hw n j).2.1, Or.inr (hw n j).2.2.2⟩
    · rw [hWEmpty i hi, closure_empty]
      exact ⟨isOpen_empty, isCompact_empty, Or.inl rfl⟩
  have hWCover : (⋃ i, W i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := hACover x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover n hn)
    exact Set.mem_iUnion.mpr ⟨e ⟨n, i⟩, (hWApply ⟨n, i⟩).symm ▸ hi⟩
  have hρ (i : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
      tsupport (ρ i) ⊆ W i ∧ (∀ q, 0 ≤ ρ i q ∧ ρ i q ≤ 1) ∧ SmoothLift (ρ i) := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨⟨n, j⟩, rfl⟩ := hi
      rw [hρApply, hWApply]
      exact hb n j
    · rw [hρEmpty i hi]
      refine ⟨contMDiff_const, ?_, ?_, ?_, ?_⟩
      · simp [HasCompactSupport]
      · simp
      · intro q
        exact ⟨le_rfl, zero_le_one⟩
      · intro s
        exact ⟨contDiff_const.contDiffOn, fun _ _ _ => rfl⟩
  have hρFinite : LocallyFinite (fun i => tsupport (ρ i)) :=
    hWFinite.subset (fun i => (hρ i).2.2.1)
  have hρPos (x : M) : ∃ i, 0 < ρ i x := by
    obtain ⟨n, hn⟩ := hACover x
    have hbPos : ∃ i, 0 < b n i x := by
      by_contra! hnPos
      have hNonpos : ∑ i, b n i x ≤ 0 := Finset.sum_nonpos (fun i _ => hnPos i)
      rw [hSum n x hn] at hNonpos
      exact (not_le_of_gt zero_lt_one) hNonpos
    obtain ⟨i, hi⟩ := hbPos
    exact ⟨e ⟨n, i⟩, (hρApply ⟨n, i⟩).symm ▸ hi⟩

  let D (x : M) : ℝ := ∑ᶠ i, ρ i x
  have hρLeD (i : ℕ) (x : M) : ρ i x ≤ D x := by
    obtain ⟨J, hJ⟩ := finiteSupportGerm hρFinite x
    exact term_le_nonnegative_finsum (fun j => ((hρ j).2.2.2.1 x).1)
      (mem_of_mem_nhds hJ) i
  have hDPos (x : M) : 0 < D x := by
    obtain ⟨i, hi⟩ := hρPos x
    exact hi.trans_le (hρLeD i x)
  have hDSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ D :=
    contMDiff_finsum (fun i => (hρ i).1) (hρFinite.subset (fun i => subset_tsupport (ρ i)))

  have hUniformizer (s : Completion.Surface disk) :
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Φ := ASDGeometry.uniformizingMap G ν C.chart
      IsOpen U ∧ ContinuousOn Φ U := by
    let C := S.atlas.charts s
    exact ⟨ASDGeometry.uniformizingSource_isOpen G ν C.chart,
      C.chart.chart.continuousOn.comp
        (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hz => hz)⟩
  have hDLift (s : Completion.Surface disk) :
      ContDiffOn ℝ ∞ (D ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart)
        (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let Φ := ASDGeometry.uniformizingMap G ν C.chart
    change ContDiffOn ℝ ∞ (D ∘ Φ) U
    obtain ⟨hU, hΦ⟩ := hUniformizer s
    intro z hz
    have hCont : ContinuousAt Φ z := (hΦ z hz).continuousAt (hU.mem_nhds hz)
    obtain ⟨J, hJ⟩ := finiteSupportGerm hρFinite (Φ z)
    have hLocalSum : ContDiffOn ℝ ∞ (fun y => ∑ i ∈ J, ρ i (Φ y)) U :=
      ContDiffOn.sum (fun i _ => ((hρ i).2.2.2.2 s).1)
    have hEq : (D ∘ Φ) =ᶠ[𝓝 z] (fun y => ∑ i ∈ J, ρ i (Φ y)) := by
      filter_upwards [hCont.tendsto.eventually hJ] with y hy
      exact finsum_eq_finset_of_zero_off hy
    exact (((hLocalSum z hz).contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
      hEq).contDiffWithinAt

  let η (i : ℕ) (x : M) : ℝ := ρ i x / D x
  have hηSupport (i : ℕ) : tsupport (η i) ⊆ tsupport (ρ i) := by
    apply closure_mono
    intro x hx hzero
    exact hx (show ρ i x / D x = 0 by rw [hzero, zero_div])
  have hηFinite : LocallyFinite (fun i => tsupport (η i)) :=
    hρFinite.subset hηSupport
  refine ⟨W, η, hWFinite, hW, hWCover, hηFinite, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hρ i).1.div₀ hDSmooth (fun x => (hDPos x).ne'),
      (hρ i).2.1.of_isClosed_subset isClosed_closure (hηSupport i),
      (hηSupport i).trans (hρ i).2.2.1, ?_, ?_⟩
    · intro x
      exact ⟨div_nonneg ((hρ i).2.2.2.1 x).1 (hDPos x).le,
        (div_le_iff₀ (hDPos x)).2 (by simpa only [one_mul] using hρLeD i x)⟩
    · intro s
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Φ := ASDGeometry.uniformizingMap G ν C.chart
      refine ⟨(((hρ i).2.2.2.2 s).1.div (hDLift s) (fun z _ => (hDPos (Φ z)).ne')), ?_⟩
      intro a z hz
      change η i (Φ (ASDAdjoint.deckCoordinates ν a z)) = η i (Φ z)
      exact congrArg (η i) (C.deck_base a z hz)
  · intro x
    obtain ⟨J, hJ⟩ := finiteSupportGerm hρFinite x
    have hx : ∀ i ∉ J, ρ i x = 0 := mem_of_mem_nhds hJ
    have hηx : ∀ i ∉ J, η i x = 0 := fun i hi => by
      change ρ i x / D x = 0
      rw [hx i hi, zero_div]
    calc
      (∑ᶠ i, η i x) = ∑ i ∈ J, η i x := finsum_eq_finset_of_zero_off hηx
      _ = (∑ i ∈ J, ρ i x) / D x := (Finset.sum_div _ _ _).symm
      _ = D x / D x := by rw [← finsum_eq_finset_of_zero_off hx]
      _ = 1 := div_self (hDPos x).ne'
  · intro s z C U Φ hz
    obtain ⟨hU, hΦ⟩ := hUniformizer s
    have hCont : ContinuousAt Φ z := (hΦ z hz).continuousAt (hU.mem_nhds hz)
    obtain ⟨J, hJ⟩ := finiteSupportGerm hηFinite (Φ z)
    exact ⟨J, hCont.tendsto.eventually hJ⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
