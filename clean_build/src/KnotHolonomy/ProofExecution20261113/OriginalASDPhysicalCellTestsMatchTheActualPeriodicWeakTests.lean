import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1171:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b8e8e7812e43_B1171_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev LatticeIndex := Fin 4 → ℤ

private abbrev latticeShift (n : LatticeIndex) : E4 :=
  WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))

private abbrev closedCell : Set E4 :=
  {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}

private abbrev translated (K : Set E4) (n : LatticeIndex) : Set E4 :=
  (fun x => x + latticeShift n) ⁻¹' K

private theorem latticeShift_zero : latticeShift 0 = 0 :=
  periodicAGY17% "lattice_zero"

private abbrev periodized {C : Type u} [NormedAddCommGroup C] (f : E4 → C) : E4 → C :=
  (periodicAGY17% "periodize") f

-- AGY17's finite lattice bound applies to the indicator of a compact set,
-- so it controls the translated closed supports, including their boundaries.
private theorem translated_locallyFinite {K : Set E4} (hK : IsCompact K) :
    LocallyFinite (translated K) := by
  classical
  let v : E4 → ℝ := K.indicator (fun _ => 1)
  have hSupport : Function.support v = K := by
    ext x
    by_cases hx : x ∈ K
    · simp [v, hx]
    · simp [v, hx]
  have hc : HasCompactSupport v := by
    change IsCompact (closure (Function.support v))
    rwa [hSupport, hK.isClosed.closure_eq]
  intro x
  obtain ⟨s, hs⟩ := (periodicAGY17% "periodize_local_finite") hc x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), s.finite_toSet.subset ?_⟩
  intro n hn
  obtain ⟨y, hyK, hyB⟩ := hn
  by_contra hns
  have hv := hs y hyB n hns
  change K.indicator (fun _ => (1 : ℝ)) (y + latticeShift n) = 0 at hv
  change y + latticeShift n ∈ K at hyK
  rw [indicator_of_mem hyK] at hv
  exact one_ne_zero hv

run_cmd recordBoundary "ACTUAL_COMPACT_TRANSLATES_LOCALLY_FINITE"

private theorem periodized_support_and_germ {C : Type u} [NormedAddCommGroup C]
    {U : Set E4} (hBox : U ⊆ {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    {f : E4 → C} (hf : HasCompactSupport f) (hSupp : tsupport f ⊆ U) :
    tsupport (periodized f) ⊆ {x | ∃ n : LatticeIndex, x + latticeShift n ∈ U} ∧
      ∃ O : Set E4, IsOpen O ∧ closedCell ⊆ O ∧ EqOn (periodized f) f O := by
  classical
  let copies := translated (tsupport f)
  have hCopies : LocallyFinite copies := translated_locallyFinite hf.isCompact
  have hClosed (n : LatticeIndex) : IsClosed (copies n) :=
    (isClosed_tsupport f).preimage (continuous_id.add continuous_const)
  have hAllClosed : IsClosed (⋃ n, copies n) := hCopies.isClosed_iUnion hClosed
  have hSupport : Function.support (periodized f) ⊆ ⋃ n, copies n := by
    intro x hx
    by_contra hn
    have hZero (n : LatticeIndex) : f (x + latticeShift n) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (mem_iUnion.mpr ⟨n, h⟩))
    apply hx
    change (∑' n : LatticeIndex, f (x + latticeShift n)) = 0
    simp only [hZero, tsum_zero]
  let nonzeroCopies : {n : LatticeIndex // n ≠ 0} → Set E4 := fun n => copies n.val
  have hNonzero : LocallyFinite nonzeroCopies := hCopies.comp_injective Subtype.val_injective
  have hNonzeroClosed : IsClosed (⋃ n, nonzeroCopies n) :=
    hNonzero.isClosed_iUnion (fun n => hClosed n.val)
  refine ⟨(closure_minimal hSupport hAllClosed).trans ?_,
    (⋃ n, nonzeroCopies n)ᶜ, hNonzeroClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨n, hSupp hn⟩
  · intro x hx hn
    obtain ⟨n, hnx⟩ := mem_iUnion.mp hn
    exact n.property ((periodicAGY17% "closed_cell_shift_zero") x n.val hx (hBox (hSupp hnx)))
  · intro x hx
    have hZero (n : LatticeIndex) (hn : n ≠ 0) : f (x + latticeShift n) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (mem_iUnion.mpr ⟨⟨n, hn⟩, h⟩))
    change (∑' n : LatticeIndex, f (x + latticeShift n)) = f x
    simpa only [latticeShift_zero, add_zero] using (tsum_eq_single 0 hZero)

run_cmd recordBoundary "EXACT_PERIODIZED_SUPPORT_AND_CLOSED_CELL_GERM"

private theorem compact_test_of_closed_cell_germ {C : Type u} [NormedAddCommGroup C]
    [NormedSpace ℝ C] {U : Set E4} (hU : IsOpen U) {f : E4 → C} (hf : ContDiff ℝ ∞ f)
    (hK : tsupport f ∩ closedCell ⊆ U) :
    ∃ ψ : E4 → C, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      ∃ O : Set E4, IsOpen O ∧ closedCell ⊆ O ∧ EqOn ψ f O := by
  have hCell : IsCompact closedCell := periodicAGY17% "closedBox_compact"
  obtain ⟨χ, hχ, hχc, hχU, _, hOne⟩ :=
    (periodicAGY17% "actual_compact_cutoff") hU (hCell.inter_left (isClosed_tsupport f)) hK
  let ψ : E4 → C := fun x => χ x • f x
  have hψ : tsupport ψ ⊆ tsupport χ := tsupport_smul_subset_left χ f
  let O : Set E4 := interior {x | χ x = 1} ∪ (tsupport f)ᶜ
  refine ⟨ψ, hχ.smul hf, hχc.of_isClosed_subset (isClosed_tsupport ψ) hψ, hψ.trans hχU,
    O, isOpen_interior.union (isClosed_tsupport f).isOpen_compl, ?_, ?_⟩
  · intro x hx
    by_cases hs : x ∈ tsupport f
    · exact Or.inl (hOne ⟨hs, hx⟩)
    · exact Or.inr hs
  · intro x hx
    change χ x • f x = f x
    rcases hx with hx | hx
    · have hχx : x ∈ {y | χ y = 1} := interior_subset hx
      rw [show χ x = 1 from hχx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]

run_cmd recordBoundary "ACTUAL_REVERSE_COMPACT_TEST_GERM"

/-- Genuine compact and periodic smooth tests agree on an open neighborhood
of the entire physical closed cell in both directions. -/
theorem actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read :
∀ (C : Type u) [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C],
  let E := EuclideanSpace ℝ (Fin 4);
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
  let closedBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi};
  let tor := UnitAddTorus (Fin 4);
  let physRead := fun z : tor => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let Periodic := fun (v : E → C) => ∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x;
  ∀ U : Set E, IsOpen U → U ⊆ openBox →
    let W : Set E := {x | ∃ n : Fin 4 → ℤ, x + lattice n ∈ U};
    let Germ := fun (f g : E → C) => ∃ O : Set E, IsOpen O ∧ closedBox ⊆ O ∧ EqOn f g O;
    IsOpen W ∧ W ∩ closedBox = U ∧ (∀ z : tor, physRead z ∈ closedBox) ∧
    (∀ psi : E → C, ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ U →
      ∃ phi : E → C, ContDiff ℝ ∞ phi ∧ Periodic phi ∧ tsupport phi ⊆ W ∧ Germ phi psi) ∧
    (∀ phi : E → C, ContDiff ℝ ∞ phi → Periodic phi → tsupport phi ⊆ W →
      ∃ psi : E → C, ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U ∧ Germ psi phi) := by
  intro C normC realC completeC E period lattice openBox closedBox tor physRead Periodic U hU hBox W Germ
  have hUnion : W = ⋃ n : LatticeIndex, translated U n := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, hn⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, hn⟩
  have hW : IsOpen W := by
    rw [hUnion]
    exact isOpen_iUnion (fun _ => hU.preimage (continuous_id.add continuous_const))
  have hWU : W ∩ closedBox = U := by
    ext x
    constructor
    · rintro ⟨⟨n, hn⟩, hx⟩
      have hZero : n = 0 := (periodicAGY17% "closed_cell_shift_zero") x n hx (hBox hn)
      change x + latticeShift n ∈ U at hn
      simpa only [hZero, latticeShift_zero, add_zero] using hn
    · intro hx
      refine ⟨⟨0, ?_⟩, fun i => ⟨(hBox hx i).1.le, (hBox hx i).2.le⟩⟩
      change x + latticeShift 0 ∈ U
      simpa only [latticeShift_zero, add_zero] using hx
  have hRead (z : tor) : physRead z ∈ closedBox := by
    have hz :=
      (FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.1 z).1
    exact fun i => ⟨(hz i).1.le, (hz i).2⟩
  refine ⟨hW, hWU, hRead, ?_, ?_⟩
  · intro ψ hψ hc hψU
    obtain ⟨hs, hg⟩ := periodized_support_and_germ hBox hc hψU
    exact ⟨periodized ψ, (periodicAGY17% "periodize_contDiff") hψ hc,
      (periodicAGY17% "periodize_periodic") ψ, hs, hg⟩
  · intro φ hφ _ hφW
    apply compact_test_of_closed_cell_germ hU hφ
    rw [← hWU]
    exact inter_subset_inter hφW Subset.rfl

run_cmd recordBoundary "EXACT_PHYSICAL_TEST_CORRESPONDENCE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests
