import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasFiniteRegularFibers

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereRegularFiberHasCommonInverseSheets


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B802:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aa4cec4663ec_B802_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

-- The two diagnostic markers deliberately leave the proof state unchanged.
set_option linter.unusedTactic false in
theorem original_quaternion_sphere_regular_fiber_has_common_inverse_sheets :
let S := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1);
let X := EuclideanSpace ℝ (Fin 3);
∀ (f : S → S) (U : Set S), ContMDiff (𝓡 3) (𝓡 3) ∞ f →
  IsOpen U → U.Nonempty →
  ∃ (y : S) (W : Set S), y ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
    W ⊆ (chartAt X y).source ∧
    let F := f ⁻¹' ({y} : Set S);
    F.Finite ∧
    ∃ e : F → OpenPartialHomeomorph S S,
      (∀ x : F, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f (x : S)) ∧
        (x : S) ∈ (e x).source ∧ (e x).target = W ∧
        (e x) x = y ∧ EqOn (e x) f (e x).source ∧
        (e x).source ⊆ (chartAt X (x : S)).source) ∧
      Pairwise (fun a b : F => Disjoint (e a).source (e b).source) ∧
      f ⁻¹' W = ⋃ x : F, (e x).source
:= by
  intro S X f U hf hU hU_nonempty
  classical
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨y, hyU, hFinite, hRegular⟩ :=
    OriginalQuaternionSphereHasFiniteRegularFibers.original_quaternion_sphere_has_finite_regular_fibers
      f U hf hU hU_nonempty
  let F := f ⁻¹' ({y} : Set S)
  let _ : Finite F := hFinite
  have hFiber (x : F) : f (x : S) = y := mem_singleton_iff.mp x.property
  choose initial hxInitial _hyInitial hInitial using
    (fun x : F => (hRegular x (hFiber x)).2)
  obtain ⟨V, hV, hDisjoint⟩ := hFinite.t2_separation
  let N (x : F) : Set S := V x ∩ (chartAt X (x : S)).source
  have hN (x : F) : IsOpen (N x) := (hV x).2.inter (chartAt X (x : S)).open_source
  let branch (x : F) : OpenPartialHomeomorph S S := (initial x).restrOpen (N x) (hN x)
  have hSourceV (x : F) : (branch x).source ⊆ V x := fun _ hz => hz.2.1
  have hSourceChart (x : F) : (branch x).source ⊆ (chartAt X (x : S)).source :=
    fun _ hz => hz.2.2
  have hxBranch (x : F) : (x : S) ∈ (branch x).source :=
    ⟨hxInitial x, (hV x).1, mem_chart_source X (x : S)⟩
  have hBranch (x : F) : EqOn (branch x) f (branch x).source := fun _ hz => hInitial x hz.1
  have hyBranch (x : F) : y ∈ (branch x).target := by
    have he := (branch x).map_source (hxBranch x)
    rwa [hBranch x (hxBranch x), hFiber x] at he
  run_tac do liftM (recordBoundary "FINITE_DISJOINT_CHART_SHEETS")
  let C : Set S := (⋃ x : F, (branch x).source)ᶜ
  have hC : IsCompact C := (isOpen_iUnion fun x : F => (branch x).open_source).isClosed_compl.isCompact
  have hAvoid : y ∉ f '' C := by
    rintro ⟨z, hz, hfz⟩
    let x : F := ⟨z, mem_singleton_iff.mpr hfz⟩
    exact hz (mem_iUnion.mpr ⟨x, hxBranch x⟩)
  have hClosed : IsClosed (f '' C) := (hC.image hf.continuous).isClosed
  let W : Set S := ((U ∩ (chartAt X y).source) ∩ ⋂ x : F, (branch x).target) ∩ (f '' C)ᶜ
  have hyW : y ∈ W := ⟨⟨⟨hyU, mem_chart_source X y⟩, mem_iInter.mpr hyBranch⟩, hAvoid⟩
  have hW : IsOpen W := ((hU.inter (chartAt X y).open_source).inter
    (isOpen_iInter_of_finite fun x : F => (branch x).open_target)).inter hClosed.isOpen_compl
  have hWBranch (x : F) : W ⊆ (branch x).target :=
    fun _ hz => mem_iInter.mp hz.1.2 x
  run_tac do liftM (recordBoundary "COMPACT_COMPLEMENT_AND_COMMON_TARGET")
  let sheet (x : F) : OpenPartialHomeomorph S S := ((branch x).symm.restrOpen W hW).symm
  have hSheetTarget (x : F) : (sheet x).target = W := inter_eq_right.mpr (hWBranch x)
  have hSheetSource (x : F) : (sheet x).source = (branch x).source ∩ f ⁻¹' W := by
    change (branch x).source ∩ (branch x) ⁻¹' W = _
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, ?_⟩
      change f z ∈ W
      rw [← hBranch x hz.1]
      exact hz.2
    · intro hz
      refine ⟨hz.1, ?_⟩
      change branch x z ∈ W
      rw [hBranch x hz.1]
      exact hz.2
  have hSheetBranch (x : F) : (sheet x).source ⊆ (branch x).source :=
    hSheetSource x ▸ inter_subset_left
  refine ⟨y, W, hyW, hW, fun _ hz => hz.1.1.1, fun _ hz => hz.1.1.2, hFinite, sheet, ?_, ?_, ?_⟩
  · intro x
    have hxSheet : (x : S) ∈ (sheet x).source := by
      rw [hSheetSource]
      refine ⟨hxBranch x, ?_⟩
      change f (x : S) ∈ W
      rw [hFiber x]
      exact hyW
    have hEq : EqOn (sheet x) f (sheet x).source :=
      fun _ hz => hBranch x (hSheetBranch x hz)
    exact ⟨(hRegular x (hFiber x)).1, hxSheet, hSheetTarget x,
      (hEq hxSheet).trans (hFiber x), hEq, (hSheetBranch x).trans (hSourceChart x)⟩
  · intro a b hab
    have hab' : (a : S) ≠ (b : S) := fun h => hab (Subtype.ext h)
    exact (hDisjoint a.property b.property hab').mono
      ((hSheetBranch a).trans (hSourceV a)) ((hSheetBranch b).trans (hSourceV b))
  · apply le_antisymm
    · intro z hz
      have hzUnion : z ∈ ⋃ x : F, (branch x).source := by
        by_contra hn
        exact (show f z ∉ f '' C from hz.2) ⟨z, hn, rfl⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp hzUnion
      exact mem_iUnion.mpr ⟨x, (hSheetSource x).symm ▸ ⟨hx, hz⟩⟩
    · intro z hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      rw [hSheetSource] at hx
      exact hx.2

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereRegularFiberHasCommonInverseSheets
