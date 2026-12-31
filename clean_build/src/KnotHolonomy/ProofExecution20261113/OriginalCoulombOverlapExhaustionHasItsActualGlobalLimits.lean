import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixRep MatrixOverlapJet onAmbient)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)

def IsActualOverlapCompactExhaustion (W : Set E4) (K : ℕ → Set E4) : Prop :=
  (∀ n, IsCompact (K n) ∧ K n ⊆ W ∧ K n ⊆ interior (K (n + 1))) ∧
  ∀ x ∈ W, ∃ n, x ∈ interior (K n)

def ExpectedActualOpenOverlapHasItsOwnCompactExhaustion : Prop :=
  ∀ (W : Set E4), IsOpen W → ∃ K : ℕ → Set E4, IsActualOverlapCompactExhaustion W K

def ExhaustedOverlapRowsOf {I : Type u} (W : I → Set E4) (K : I → ℕ → Set E4)
    (h : I → ℕ → E4 → Matrix2) (D : I → ℕ → Fin 4 → E4 → Matrix2)
    (L : (i : I) → (j : ℕ) → OverlapWindowLimit (K i j))
    (hLim : I → E4 → Matrix2) (DLim : I → Fin 4 → E4 → Matrix2) : Prop :=
  (∀ i j, OverlapWindowLimitOf (h i) (D i) (L i j)) ∧
  (∀ i, ContinuousOn (hLim i) (W i)) ∧
  (∀ i k, ContinuousOn (DLim i k) (W i)) ∧
  (∀ i j, EqOn (onAmbient (L i j).value) (hLim i) (interior (K i j))) ∧
  ∀ i j k, EqOn (onAmbient ((L i j).firstValue k)) (DLim i k) (interior (K i j))

def ExpectedActualOverlapJetsHaveOneSubsequenceOnTheirWholeExhaustions : Prop :=
  ∀ (I : Type u) [Fintype I] (W : I → Set E4) (K : I → ℕ → Set E4),
    (∀ i, IsOpen (W i) ∧ IsActualOverlapCompactExhaustion (W i) (K i)) →
    ∀ (h : I → ℕ → E4 → Matrix2)
      (D : I → ℕ → Fin 4 → E4 → Matrix2) (Q : I → ℕ → Fin 4 → Fin 4 → E4 → Matrix2)
      (M : ℝ),
    0 ≤ M →
    (∀ i n, MatrixOverlapJet (W i) (h i n) (D i n) (Q i n)) →
    (∀ i n, (eLpNorm (h i n) 6 ((volume : Measure E4).restrict (W i))).toReal ≤ M) →
    (∀ i n k, (eLpNorm (D i n k) 6 ((volume : Measure E4).restrict (W i))).toReal ≤ M) →
    (∀ i n j k, (eLpNorm (Q i n j k) 6 ((volume : Measure E4).restrict (W i))).toReal ≤ M) →
    ∀ (t : ℕ → ℕ), StrictMono t →
    ∃ (r : ℕ → ℕ) (L : (i : I) → (j : ℕ) → OverlapWindowLimit (K i j))
      (hLim : I → E4 → Matrix2) (DLim : I → Fin 4 → E4 → Matrix2),
      StrictMono r ∧
      ExhaustedOverlapRowsOf W K (fun i => h i ∘ t ∘ r) (fun i => D i ∘ t ∘ r) L hLim DLim

def ExpectedActualExhaustedOverlapLimitsKeepTheWholeLiteralAffineCocycle : Prop :=
  ∀ (I : Type u) (W : I × I → Set E4)
    (K : I × I → ℕ → Set E4) (z : I → I → E4) (a : I → I → ℝ),
    let T := fun i j (x : E4) => z i j + a i j • x
    (∀ i j, IsOpen (W (i,j)) ∧ IsActualOverlapCompactExhaustion (W (i,j)) (K (i,j))) →
    (∀ i j, 0 < a i j) →
    ∀ (h : (I × I) → ℕ → E4 → Matrix2)
      (D : (I × I) → ℕ → Fin 4 → E4 → Matrix2)
      (L : (ij : I × I) → (n : ℕ) → OverlapWindowLimit (K ij n))
      (hLim : (I × I) → E4 → Matrix2) (DLim : (I × I) → Fin 4 → E4 → Matrix2),
    ExhaustedOverlapRowsOf W K h D L hLim DLim →
    (∀ n i j x, x ∈ W (i,j) → h (i,j) n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n i x, x ∈ W (i,i) → h (i,i) n x = 1) →
    (∀ n i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
      h (i,j) n x * h (j,k) n (T i j x) = h (i,k) n x) →
    (∀ i j x, x ∈ W (i,j) → hLim (i,j) x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i x, x ∈ W (i,i) → hLim (i,i) x = 1) ∧
    ∀ i j k x, x ∈ W (i,j) → T i j x ∈ W (j,k) → x ∈ W (i,k) →
      hLim (i,j) x * hLim (j,k) (T i j x) = hLim (i,k) x


open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
  (the_same_actual_overlap_jets_have_one_subsequence_on_their_separate_windows
   the_same_actual_overlap_window_limits_agree_on_their_common_open_part
   the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
   the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence
   the_same_actual_uniform_overlap_values_converge_in_their_local_l6
   the_actual_window_matrix_representatives_restrict_to_the_same_values
   the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values)

theorem the_actual_open_overlap_has_its_own_compact_exhaustion :
    ExpectedActualOpenOverlapHasItsOwnCompactExhaustion := by
  intro W hW
  let _ : LocallyCompactSpace W := hW.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let C := CompactExhaustion.choice W
  let K (n : ℕ) : Set E4 := Subtype.val '' C n
  have hOpenImage (n : ℕ) : (Subtype.val : W → E4) '' interior (C n) ⊆ interior (K n) :=
    interior_maximal (image_mono interior_subset) (hW.isOpenMap_subtype_val _ isOpen_interior)
  refine ⟨K, fun n => ⟨(C.isCompact n).image continuous_subtype_val, ?_, ?_⟩, ?_⟩
  · rintro x ⟨y, _, rfl⟩
    exact y.property
  · exact (image_mono (C.subset_interior_succ n)).trans (hOpenImage (n + 1))
  · intro x hx
    obtain ⟨n, hn⟩ := C.exists_mem ⟨x, hx⟩
    exact ⟨n + 1, hOpenImage (n + 1) ⟨⟨x, hx⟩, C.subset_interior_succ n hn, rfl⟩⟩

private theorem nested_subsequence_diagonal
    (s q : ℕ → ℕ → ℕ) (hs : ∀ j, StrictMono (s j)) (hq : ∀ j, StrictMono (q j))
    (hNested : ∀ j, s (j + 1) = s j ∘ q j) :
    StrictMono (fun n => s (n + 1) n) ∧
      ∀ j, ∃ ρ : ℕ → ℕ, Tendsto ρ atTop atTop ∧
        ∀ n, j ≤ n → s (n + 1) n = s (j + 1) (ρ n) := by
  refine ⟨strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    rw [hNested (n + 1)]
    exact hs (n + 1) (lt_of_lt_of_le n.lt_succ_self ((hq (n + 1)).id_le (n + 1)))
  · classical
    intro j
    have hFactor (k : ℕ) (hjk : j ≤ k) :
        ∃ p : ℕ → ℕ, StrictMono p ∧ s (k + 1) = s (j + 1) ∘ p := by
      induction k, hjk using Nat.le_induction with
      | base => exact ⟨id, strictMono_id, rfl⟩
      | succ k _ ih =>
        obtain ⟨p, hp, heq⟩ := ih
        rw [hNested (k + 1), heq]
        exact ⟨p ∘ q (k + 1), hp.comp (hq (k + 1)), rfl⟩
    choose p hp heq using hFactor
    let ρ (n : ℕ) := if hjn : j ≤ n then p n hjn n else 0
    have hLe (n : ℕ) (hjn : j ≤ n) : n ≤ ρ n := by
      rw [show ρ n = p n hjn n from dite_eq_left hjn]
      exact (hp n hjn).id_le n
    refine ⟨ρ, tendsto_atTop_atTop.mpr ?_, ?_⟩
    · intro m
      exact ⟨max j m, fun n hn => (le_max_right j m).trans
        (hn.trans (hLe n ((le_max_left j m).trans hn)))⟩
    · intro n hn
      rw [show ρ n = p n hn n from dite_eq_left hn]
      exact congrFun (heq n hn) n

private theorem all_overlap_window_representatives {K O : Set E4}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (Q : ℕ → Fin 4 → Fin 4 → E4 → Matrix2) (M : ℝ) (hM : 0 ≤ M)
    (hJet : ∀ n, MatrixOverlapJet O (h n) (D n) (Q n))
    (hBound : ∀ n, (eLpNorm (h n) 6 ((volume : Measure E4).restrict O)).toReal ≤ M)
    (hFirstBound : ∀ n k, (eLpNorm (D n k) 6 ((volume : Measure E4).restrict O)).toReal ≤ M)
    (hSecondBound : ∀ n j k, (eLpNorm (Q n j k) 6 ((volume : Measure E4).restrict O)).toReal ≤ M) :
    ∃ (rep : ℕ → (K →ᵇ Matrix2)) (firstRep : ℕ → Fin 4 → (K →ᵇ Matrix2)),
      (∀ n, MatrixRep K (h n) (rep n)) ∧ (∀ n k, MatrixRep K (D n k) (firstRep n k)) := by
  obtain ⟨rep, firstRep, _, _, _, _, hRep, hFirstRep, _⟩ :=
    the_same_actual_matrix_overlap_jets_have_one_uniform_subsequence.{0} Unit K O hK hO hKO
      (fun n _ => h n) (fun n _ => D n) (fun n _ => Q n) M hM
      (fun n _ => hJet n) (fun n _ => hBound n)
      (fun n _ k => hFirstBound n k) (fun n _ j k => hSecondBound n j k)
  exact ⟨fun n => rep n (), fun n => firstRep n (), fun n => hRep n (),
    fun n k => hFirstRep n () k⟩

private theorem diagonal_window_limit {K : Set E4} (hK : IsCompact K)
    {h g : ℕ → E4 → Matrix2} {D F : ℕ → Fin 4 → E4 → Matrix2}
    (L : OverlapWindowLimit K) (hL : OverlapWindowLimitOf g F L)
    (rep : ℕ → (K →ᵇ Matrix2)) (firstRep : ℕ → Fin 4 → (K →ᵇ Matrix2))
    (hRep : ∀ n, MatrixRep K (h n) (rep n))
    (hFirstRep : ∀ n k, MatrixRep K (D n k) (firstRep n k))
    (j : ℕ) (ρ : ℕ → ℕ) (hTop : Tendsto ρ atTop atTop)
    (hTail : ∀ n, j ≤ n → h n = g (ρ n) ∧ D n = F (ρ n)) :
    ∃ L' : OverlapWindowLimit K, OverlapWindowLimitOf h D L' := by
  rcases hL with ⟨hLocalRep, hLocalFirstRep, hValue, hFirstValue, hHolder, _⟩
  let L' : OverlapWindowLimit K :=
    ⟨fun n => if j ≤ n then L.rep (ρ n) else rep n,
     fun n => if j ≤ n then L.firstRep (ρ n) else firstRep n, L.value, L.firstValue⟩
  have hAll (n : ℕ) : MatrixRep K (h n) (L'.rep n) := by
    by_cases hn : j ≤ n
    · simpa [L', hn, (hTail n hn).1] using hLocalRep (ρ n)
    · simpa [L', hn] using hRep n
  have hFirstAll (n : ℕ) (k : Fin 4) : MatrixRep K (D n k) (L'.firstRep n k) := by
    by_cases hn : j ≤ n
    · simpa [L', hn, (hTail n hn).2] using hLocalFirstRep (ρ n) k
    · simpa [L', hn] using hFirstRep n k
  have hLimit : Tendsto L'.rep atTop (𝓝 L'.value) := by
    apply (hValue.comp hTop).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [L', hn, Function.comp_apply]
  have hFirstLimit (k : Fin 4) : Tendsto (fun n => L'.firstRep n k) atTop (𝓝 (L'.firstValue k)) := by
    apply ((hFirstValue k).comp hTop).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [L', hn, Function.comp_apply]
  obtain ⟨hMem, hValueMem, hLp⟩ :=
    the_same_actual_uniform_overlap_values_converge_in_their_local_l6 K hK h
      L'.rep L'.value hAll hLimit
  have hFirstLp (k : Fin 4) :=
    the_same_actual_uniform_overlap_values_converge_in_their_local_l6 K hK (fun n => D n k)
      (fun n => L'.firstRep n k) (L'.firstValue k) (fun n => hFirstAll n k) (hFirstLimit k)
  refine ⟨L', hAll, hFirstAll, hLimit, hFirstLimit, ?_, hMem, fun n k => (hFirstLp k).1 n,
    hValueMem, fun k => (hFirstLp k).2.1, hLp, fun k => (hFirstLp k).2.2⟩
  intro β ε hβ hβ' hε
  filter_upwards [eventually_ge_atTop j, hTop.eventually (hHolder β ε hβ hβ' hε)] with n hn hLocal
  simpa [L', hn] using hLocal

private theorem continuous_on_ambient_window {K : Set E4} (w : K →ᵇ Matrix2) :
    ContinuousOn (onAmbient w) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact w.continuous.congr (fun x => by simp [onAmbient, x.property])

private theorem glue_actual_window_values {W : Set E4} {K : ℕ → Set E4}
    (hK : IsActualOverlapCompactExhaustion W K) (g : (j : ℕ) → (K j →ᵇ Matrix2))
    (hAgree : ∀ j k, EqOn (onAmbient (g j)) (onAmbient (g k)) (interior (K j) ∩ interior (K k))) :
    ∃ f : E4 → Matrix2, ContinuousOn f W ∧
      ∀ j, EqOn (onAmbient (g j)) f (interior (K j)) := by
  classical
  let f (x : E4) : Matrix2 := if hx : x ∈ W then onAmbient (g ((hK.2 x hx).choose)) x else 0
  have hEq (j : ℕ) : EqOn (onAmbient (g j)) f (interior (K j)) := by
    intro x hx
    have hxW := (hK.1 j).2.1 (interior_subset hx)
    rw [show f x = onAmbient (g ((hK.2 x hxW).choose)) x from dite_eq_left hxW]
    exact hAgree j (hK.2 x hxW).choose ⟨hx, (hK.2 x hxW).choose_spec⟩
  refine ⟨f, ?_, hEq⟩
  intro x hx
  obtain ⟨j, hj⟩ := hK.2 x hx
  have hLocal := ((continuous_on_ambient_window (g j)).mono interior_subset).continuousAt
    (isOpen_interior.mem_nhds hj)
  have hEventually : f =ᶠ[𝓝 x] onAmbient (g j) :=
    mem_of_superset (isOpen_interior.mem_nhds hj) (fun y hy => (hEq j hy).symm)
  exact (hLocal.congr_of_eventuallyEq hEventually).continuousWithinAt

theorem the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions :
    ExpectedActualOverlapJetsHaveOneSubsequenceOnTheirWholeExhaustions.{u} := by
  classical
  intro I _ W K hWindows h D Q M hM hJet hBound hFirstBound hSecondBound t ht
  have hStep (j : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :
      ∃ (q : ℕ → ℕ) (L : (i : I) → OverlapWindowLimit (K i j)), StrictMono q ∧
        ∀ i, OverlapWindowLimitOf (h i ∘ (t ∘ s) ∘ q) (D i ∘ (t ∘ s) ∘ q) (L i) :=
    the_same_actual_overlap_jets_have_one_subsequence_on_their_separate_windows.{u}
      I (fun i => K i j) W
      (fun i => ⟨((hWindows i).2.1 j).1, (hWindows i).1, ((hWindows i).2.1 j).2.1⟩)
      h D Q M hM hJet hBound hFirstBound hSecondBound (t ∘ s) (ht.comp hs)
  choose q localLimits hq hLocalLimits using hStep
  let s : ℕ → {p : ℕ → ℕ // StrictMono p} :=
    fun j => Nat.rec ⟨id, strictMono_id⟩
      (fun k p => ⟨p.val ∘ q k p.val p.property, p.property.comp (hq k p.val p.property)⟩) j
  let r (n : ℕ) := (s (n + 1)).val n
  obtain ⟨hr, hTail⟩ := nested_subsequence_diagonal
    (fun j => (s j).val) (fun j => q j (s j).val (s j).property)
    (fun j => (s j).property) (fun j => hq j (s j).val (s j).property) (fun _ => rfl)
  have hEach (i : I) (j : ℕ) :
      ∃ L : OverlapWindowLimit (K i j), OverlapWindowLimitOf (h i ∘ t ∘ r) (D i ∘ t ∘ r) L := by
    have hK := ((hWindows i).2.1 j).1
    obtain ⟨rep, firstRep, hRep, hFirstRep⟩ :=
      all_overlap_window_representatives hK (hWindows i).1 ((hWindows i).2.1 j).2.1
        (h i) (D i) (Q i) M hM (hJet i) (hBound i) (hFirstBound i) (hSecondBound i)
    obtain ⟨ρ, hTop, hEq⟩ := hTail j
    exact diagonal_window_limit hK (localLimits j (s j).val (s j).property i)
      (hLocalLimits j (s j).val (s j).property i)
      (fun n => rep (t (r n))) (fun n => firstRep (t (r n)))
      (fun n => hRep (t (r n))) (fun n k => hFirstRep (t (r n)) k) j ρ hTop
      (fun n hn => ⟨congrArg (h i ∘ t) (hEq n hn), congrArg (D i ∘ t) (hEq n hn)⟩)
  choose L hL using hEach
  have hAgree (i : I) (j k : ℕ) :=
    the_same_actual_overlap_window_limits_agree_on_their_common_open_part
      (K i j) (K i k) (interior (K i j) ∩ interior (K i k))
      ((hWindows i).2.1 j).1 ((hWindows i).2.1 k).1
      (isOpen_interior.inter isOpen_interior)
      (inter_subset_left.trans interior_subset) (inter_subset_right.trans interior_subset)
      (h i ∘ t ∘ r) (D i ∘ t ∘ r) (L i j) (L i k) (hL i j) (hL i k)
  choose hLim hCont hEq using fun i =>
    glue_actual_window_values (hWindows i).2 (fun j => (L i j).value) (fun j k => (hAgree i j k).1)
  choose DLim hFirstCont hFirstEq using fun i p =>
    glue_actual_window_values (hWindows i).2 (fun j => (L i j).firstValue p)
      (fun j k => (hAgree i j k).2 p)
  exact ⟨r, L, hLim, DLim, hr, hL, hCont, hFirstCont, hEq, fun i j p => hFirstEq i p j⟩

private theorem diagonal_window_limit_eq_one {K U : Set E4} (hK : IsCompact K)
    (hU : IsOpen U) (hUK : U ⊆ K)
    {h : ℕ → E4 → Matrix2} {D : ℕ → Fin 4 → E4 → Matrix2}
    {L : OverlapWindowLimit K} (hL : OverlapWindowLimitOf h D L)
    (hStage : ∀ n x, x ∈ U → h n x = 1) :
    EqOn (onAmbient L.value) (fun _ => 1) U := by
  obtain ⟨hRep, _, hLim, _⟩ := hL
  have hRepOne (n : ℕ) : EqOn (onAmbient (L.rep n)) (fun _ => 1) U := by
    obtain ⟨hAE, hCont⟩ :=
      the_actual_window_matrix_representatives_restrict_to_the_same_values K U
        (h n) (L.rep n) hK.isClosed.measurableSet.nullMeasurableSet hUK (hRep n)
    apply the_actual_open_overlap_matrix_values_are_determined_by_their_ae_values U _ _ hU
      hCont continuousOn_const
    filter_upwards [hAE, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact hx.trans (hStage n x hxU)
  intro x hx
  classical
  have hxK := hUK hx
  have hEval : Tendsto (fun n => L.rep n ⟨x, hxK⟩) atTop (𝓝 (L.value ⟨x, hxK⟩)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const (⟨x, hxK⟩ : K)).continuous.continuousAt.tendsto).comp hLim
  have hAmbient : Tendsto (fun n => onAmbient (L.rep n) x) atTop (𝓝 (onAmbient L.value x)) := by
    simpa [onAmbient, hxK] using hEval
  exact tendsto_nhds_unique_of_forall hAmbient tendsto_const_nhds (fun n => hRepOne n hx)

theorem the_actual_exhausted_overlap_limits_keep_the_whole_literal_affine_cocycle :
    ExpectedActualExhaustedOverlapLimitsKeepTheWholeLiteralAffineCocycle.{u} := by
  intro I W K z a T hW ha h D L hLim DLim hRows hSU hOne hTriple
  obtain ⟨hLocal, _, _, hEq, _⟩ := hRows
  have hSubset (ij : I × I) (n : ℕ) : interior (K ij n) ⊆ W ij :=
    interior_subset.trans (((hW ij.1 ij.2).2.1 n).2.1)
  refine ⟨?_, ?_, ?_⟩
  · intro i j x hx
    obtain ⟨n, hn⟩ := (hW i j).2.2 x hx
    rw [← hEq (i, j) n hn]
    exact the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
      (K (i, j) n) (interior (K (i, j) n)) ((hW i j).2.1 n).1 isOpen_interior interior_subset
      (h (i, j)) (D (i, j)) (L (i, j) n) (hLocal (i, j) n)
      (fun m y hy => hSU m i j y (hSubset (i, j) n hy)) x hn
  · intro i x hx
    obtain ⟨n, hn⟩ := (hW i i).2.2 x hx
    rw [← hEq (i, i) n hn]
    exact diagonal_window_limit_eq_one ((hW i i).2.1 n).1 isOpen_interior interior_subset
      (hLocal (i, i) n) (fun m y hy => hOne m i y (hSubset (i, i) n hy)) hn
  · intro i j k x hx hy hz
    obtain ⟨n₁, hx₁⟩ := (hW i j).2.2 x hx
    obtain ⟨n₂, hx₂⟩ := (hW j k).2.2 (T i j x) hy
    obtain ⟨n₃, hx₃⟩ := (hW i k).2.2 x hz
    let U := (interior (K (i, j) n₁) ∩ (T i j) ⁻¹' interior (K (j, k) n₂)) ∩ interior (K (i, k) n₃)
    have hT : Continuous (T i j) := by
      dsimp only [T]
      fun_prop
    have hU : IsOpen U := (isOpen_interior.inter (isOpen_interior.preimage hT)).inter isOpen_interior
    have hU₁ : U ⊆ K (i, j) n₁ := fun _ hyU => interior_subset hyU.1.1
    have hU₂ : (T i j) '' U ⊆ K (j, k) n₂ := by
      rintro y ⟨w, hw, rfl⟩
      exact interior_subset hw.1.2
    have hU₃ : U ⊆ K (i, k) n₃ := fun _ hyU => interior_subset hyU.2
    have hLaw := (the_same_actual_overlap_window_limits_keep_their_same_affine_triple_law
      (K (i, j) n₁) (K (j, k) n₂) (K (i, k) n₃) U (z i j) (a i j)
      ((hW i j).2.1 n₁).1 ((hW j k).2.1 n₂).1 ((hW i k).2.1 n₃).1 hU (ha i j)
      hU₁ hU₂ hU₃ (h (i, j)) (h (j, k)) (h (i, k)) (D (i, j)) (D (j, k)) (D (i, k))
      (L (i, j) n₁) (L (j, k) n₂) (L (i, k) n₃) (hLocal (i, j) n₁) (hLocal (j, k) n₂)
      (hLocal (i, k) n₃)
      (fun m y hyU => hTriple m i j k y (hSubset (i, j) n₁ hyU.1.1)
        (hSubset (j, k) n₂ hyU.1.2) (hSubset (i, k) n₃ hyU.2))).2 x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    rw [← hEq (i, j) n₁ hx₁, ← hEq (j, k) n₂ hx₂, ← hEq (i, k) n₃ hx₃]
    exact hLaw

end KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
