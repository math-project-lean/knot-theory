import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundariesGiveTheClosedNativeWeightedScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAxisAndOrdinaryPatchReturnsGlueEveryEndStrip
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound

universe u

open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1462:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c7884dfa9bb3_B1462_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem same_end {P : Type*} {region : Bool → Set P}
    (hDisjoint : Disjoint (region false) (region true))
    {e e' : Bool} {q : P} (he : q ∈ region e) (he' : q ∈ region e') :
    e = e' := by
  cases e <;> cases e'
  · rfl
  · exact False.elim (Set.disjoint_left.mp hDisjoint he he')
  · exact False.elim (Set.disjoint_left.mp hDisjoint he' he)
  · rfl

private theorem strip_overlap {P : Type*} (region : Bool → Set P) (t : Bool → P → ℝ)
    (hDisjoint : Disjoint (region false) (region true))
    (q : P) (I : Finset (Bool × ℕ))
    (h : ∀ s ∈ I, q ∈ region s.1 ∧ t s.1 q ∈ Ioo ((5/4 : ℝ) + s.2) (13/4 + s.2)) :
    I.card ≤ 2 := by
  classical
  by_cases hI : I.Nonempty
  · let indices := I.image (fun s : Bool × ℕ => s.2)
    have hIndices : indices.Nonempty := hI.image _
    let n := indices.min' hIndices
    obtain ⟨first,hFirst,hIndex⟩ := Finset.mem_image.mp (indices.min'_mem hIndices)
    have hSubset : I ⊆ {(first.1,n), (first.1,n+1)} := by
      intro s hs
      have he := same_end hDisjoint (h s hs).1 (h first hFirst).1
      have hLower : (5/4 : ℝ) + s.2 < t s.1 q := (h s hs).2.1
      have hUpper : t s.1 q < (13/4 : ℝ) + n := by
        have hAt : first.2 = n := hIndex
        rw [he,← hAt]
        exact (h first hFirst).2.2
      have hGap : (s.2 : ℝ) < (n : ℝ) + 2 := by linarith
      have hNatGap : s.2 < n + 2 := by exact_mod_cast hGap
      have hMin : n ≤ s.2 := indices.min'_le s.2 (Finset.mem_image_of_mem _ hs)
      have hTwo : s.2 = n ∨ s.2 = n + 1 := by omega
      rcases hTwo with hn | hn
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext he hn))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext he hn)))
    exact (Finset.card_le_card hSubset).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

private theorem l2_energy {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (f : Lp F 2 μ) :
    ‖f‖^2 = ∫ q : P, ‖f q‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem restrict_strip_slots {P F A : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ : Measure P)
    (strip : A → Set P) (hMeas : ∀ s, MeasurableSet (strip s))
    (hOverlap : ∀ (q : P) (I : Finset A), (∀ s ∈ I, q ∈ strip s) → I.card ≤ 2)
    (f : Lp F 2 μ) :
    ∃ slots : (s : A) → Lp F 2 (μ.restrict (strip s)),
      (∀ s, (fun q : P => slots s q) =ᵐ[μ.restrict (strip s)] (fun q => f q)) ∧
      (∀ I : Finset A, ∑ s ∈ I, ‖slots s‖^2 ≤ 2 * ‖f‖^2) ∧
      Summable (fun s => ‖slots s‖^2) ∧
      (∑' s, ‖slots s‖^2) ≤ 2 * ‖f‖^2 := by
  classical
  have hf (s : A) : MemLp (fun q : P => f q) 2 (μ.restrict (strip s)) :=
    (Lp.memLp f).mono_measure Measure.restrict_le_self
  let slots (s : A) := (hf s).toLp (fun q : P => f q)
  have hRead (s : A) : (fun q : P => slots s q) =ᵐ[μ.restrict (strip s)] (fun q => f q) :=
    (hf s).coeFn_toLp
  let energy (q : P) := ‖f q‖^2
  have hInt : Integrable energy μ := by
    simpa only [energy,real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℝ) f f)
  have hIntInd (s : A) : Integrable ((strip s).indicator energy) μ :=
    hInt.indicator (hMeas s)
  have hEnergy (s : A) : ‖slots s‖^2 = ∫ q : P, (strip s).indicator energy q ∂μ := by
    rw [integral_indicator (hMeas s),l2_energy]
    exact integral_congr_ae ((hRead s).mono fun _ h => congrArg (fun x : F => ‖x‖^2) h)
  have hPoint (I : Finset A) (q : P) : (∑ s ∈ I, (strip s).indicator energy q) ≤ 2 * energy q := by
    let J := I.filter (fun s => q ∈ strip s)
    have hCard := hOverlap q J (fun s hs => (Finset.mem_filter.mp hs).2)
    have hCardReal : (J.card : ℝ) ≤ 2 := by exact_mod_cast hCard
    calc
      _ = ∑ s ∈ J, energy q := by simp only [J,Finset.sum_filter,Set.indicator_apply]
      _ = (J.card : ℝ) * energy q := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCardReal (sq_nonneg _)
  have hFinite (I : Finset A) : ∑ s ∈ I, ‖slots s‖^2 ≤ 2 * ‖f‖^2 := by
    calc
      _ = ∑ s ∈ I, ∫ q : P, (strip s).indicator energy q ∂μ :=
        Finset.sum_congr rfl (fun s _ => hEnergy s)
      _ = ∫ q : P, ∑ s ∈ I, (strip s).indicator energy q ∂μ :=
        (integral_finsetSum I (fun s _ => hIntInd s)).symm
      _ ≤ ∫ q : P, 2 * energy q ∂μ :=
        integral_mono (integrable_finsetSum I (fun s _ => hIntInd s)) (hInt.const_mul 2) (hPoint I)
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (2 * ·) (l2_energy f).symm
  have hSummable : Summable (fun s => ‖slots s‖^2) :=
    summable_of_sum_le (fun s => sq_nonneg _) hFinite
  exact ⟨slots,hRead,hFinite,hSummable,hSummable.tsum_le_of_sum_le hFinite⟩

run_cmd recordBoundary "L2_RESTRICTION_AND_EXACT_MULTIPLICITY_BOUND"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads :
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
  let μ := S.measure;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    let strip := fun s : Bool × ℕ => {q : P | q ∈ region s.1 ∧
      readTime s.1 q ∈ Set.Ioo ((5/4 : ℝ) + s.2) (13/4 + s.2)};
    (∀ s, MeasurableSet (strip s)) ∧
    (∀ (q : P) (I : Finset (Bool × ℕ)), (∀ s ∈ I, q ∈ strip s) → I.card ≤ 2) ∧
    ∀ (p k : ℕ) (j : Fin (k+1)),
      let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val;
      ∀ f : Lp Z 2 μ,
        ∃ slots : (s : Bool × ℕ) → Lp Z 2 (μ.restrict (strip s)),
          (∀ s, (fun q : P => slots s q) =ᵐ[μ.restrict (strip s)] (fun q => f q)) ∧
          (∀ (I : Finset (Bool × ℕ)), ∑ s ∈ I, ‖slots s‖^2 ≤ 2 * ‖f‖^2) ∧
          Summable (fun s => ‖slots s‖^2) ∧
          (∑' s, ‖slots s‖^2) ≤ 2 * ‖f‖^2 := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro μ cyl em off region readTime hOpen hDisjoint _hRegion _hHeight hCont strip
  have hMeas (s : Bool × ℕ) : MeasurableSet (strip s) :=
    ((hOpen s.1).inter (isOpen_Ioo.preimage (hCont s.1))).measurableSet
  have hOverlap (q : P) (I : Finset (Bool × ℕ)) (h : ∀ s ∈ I, q ∈ strip s) : I.card ≤ 2 :=
    strip_overlap region readTime hDisjoint q I h
  refine ⟨hMeas,hOverlap,?_⟩
  intro p k j Z f
  exact restrict_strip_slots μ strip hMeas hOverlap f

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads

end KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
