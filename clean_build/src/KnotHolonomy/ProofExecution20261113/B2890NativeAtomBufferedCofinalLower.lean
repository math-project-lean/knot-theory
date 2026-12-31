import KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open KnotHolonomy.ProofExecution20261113
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.B2890NativeAtomBufferedCofinalLower

def ExpectedB2890NativeAtomBufferedCofinalLower : Prop :=
  ∀ (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (K : Set E4)
    (p : E4) (δ d : ℝ) (Read : ℕ → Prop),
    Tendsto m atTop (𝓝 L) → 0 < δ → 0 < d →
    Metric.closedBall p d ⊆ interior K →
    ENNReal.ofReal δ ≤ (L : Measure E4) {p} →
    (∀ᶠ n in atTop, Read n) →
    ∃ (κ : ℕ → ℕ) (r : ℕ → ℝ),
      StrictMono κ ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, Read (κ n) ∧ 0 < r n ∧ Metric.closedBall p (r n) ⊆ interior K ∧
        ENNReal.ofReal (δ / 2) ≤ (m (κ n) : Measure E4) (Metric.closedBall p (r n))

open private d191_common_shrinking_threshold_balls from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms

theorem the_same_retained_atom_selects_its_positive_buffered_cofinal_balls :
    ExpectedB2890NativeAtomBufferedCofinalLower := by
  classical
  intro m L K p δ d Read hm hδ hd hDisk hAtom hRead
  let H : Set E4 := {p}
  let T : Finset E4 := {p}
  have hSmall : ∀ x ∈ H, Metric.closedBall x d ⊆ interior K := by
    intro x hx
    have heq : x = p := by simpa only [H, Set.mem_singleton_iff] using hx
    rw [heq]
    exact hDisk
  have hT : ∀ x ∈ T, x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure E4) {x} := by
    intro x hx
    have heq : x = p := by simpa only [T, Finset.mem_singleton] using hx
    subst x
    exact ⟨by simp [H], hAtom⟩
  obtain ⟨κ, r, hκ, hr, hrPos, hEach, _⟩ :=
    d191_common_shrinking_threshold_balls (m := m) (L := L) (H := H) (K := K) (T := T)
      (δ := δ) (d := d) hm hδ hd hSmall hT
  have hAtRead : ∀ᶠ n in atTop, Read (κ n) := hκ.tendsto_atTop.eventually hRead
  have hBuffer : ∀ᶠ n in atTop, r n < d := hr.eventually (Iio_mem_nhds hd)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hAtRead.and hBuffer)
  let tail := fun n : ℕ => n + N
  have hTail : StrictMono tail := by
    intro x y hxy
    exact Nat.add_lt_add_right hxy N
  refine ⟨κ ∘ tail, r ∘ tail, hκ.comp hTail, hr.comp hTail.tendsto_atTop, ?_⟩
  intro n
  have ht : N ≤ tail n := by dsimp only [tail]; omega
  have hh := hN (tail n) ht
  have hP : p ∈ T := Finset.mem_singleton_self p
  refine ⟨hh.1, hrPos (tail n), ?_, ?_⟩
  · exact (Metric.closedBall_subset_closedBall hh.2.le).trans hDisk
  · exact (hEach (tail n) p hP).2.trans (measure_mono Metric.ball_subset_closedBall)

#print axioms the_same_retained_atom_selects_its_positive_buffered_cofinal_balls

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.B2890NativeAtomBufferedCofinalLower.the_same_retained_atom_selects_its_positive_buffered_cofinal_balls
  let expectedHome := `KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
  let some rootInfo := env.find? root | throwError "B2890_STAGE_A_ROOT_MISSING"
  let some value := rootInfo.value? (allowOpaque := true) | throwError "B2890_STAGE_A_ROOT_NO_VALUE"
  let matchesUsed ← IO.mkRef (#[] : Array (Name × Nat))
  let walk : BaseIO Unit := value.forEach fun e => do
    if e.isApp then
      if let .const f _ := e.getAppFn then
        if f.toString.endsWith ".d191_common_shrinking_threshold_balls" then
          matchesUsed.modify (·.push (f,e.getAppNumArgs'))
  liftM walk
  let used ← matchesUsed.get
  let ar := used.foldl (fun m z => max m z.2) 0
  unless ar == 12 && (used.filter (fun x => x.2 == ar)).all
    (fun x => (env.getModuleIdxFor? x.1).map (fun i => env.header.moduleNames[i]!) == some expectedHome) do
    throwError "B2890_STAGE_A_ORIGINAL_APPLIED_ARGC actual={ar} {used.toList}"
  logInfo m!"B2890_STAGE_A_ACTUAL d191_common_shrinking_threshold_balls argv={ar} module={expectedHome}"
  let ax ← Lean.collectAxioms root
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2890_STAGE_A_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2890_STAGE_A_STD3 {root} {ax}"

end KnotHolonomy.ProofExecution20261113.B2890NativeAtomBufferedCofinalLower
