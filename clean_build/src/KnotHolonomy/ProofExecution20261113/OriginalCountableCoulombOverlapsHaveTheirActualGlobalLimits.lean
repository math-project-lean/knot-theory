import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)

def ExpectedActualCountableCoulombOverlapsHaveTheirSameGlobalLimits : Prop :=
  ∀ (I : Type u) [Countable I] (W : I → Set E4) (K : I → ℕ → Set E4),
    (∀ i, IsOpen (W i) ∧ IsActualOverlapCompactExhaustion (W i) (K i)) →
    ∀ (h : I → ℕ → E4 → Matrix2)
      (D : I → ℕ → Fin 4 → E4 → Matrix2)
      (Q : I → ℕ → Fin 4 → Fin 4 → E4 → Matrix2) (M : I → ℝ),
      (∀ i, 0 ≤ M i) →
      (∀ i, ∀ᶠ n in atTop,
        MatrixOverlapJet (W i) (h i n) (D i n) (Q i n) ∧
        (eLpNorm (h i n) 6 ((volume : Measure E4).restrict (W i))).toReal ≤ M i ∧
        (∀ k, (eLpNorm (D i n k) 6 ((volume : Measure E4).restrict (W i))).toReal ≤ M i) ∧
        (∀ j k, (eLpNorm (Q i n j k) 6 ((volume : Measure E4).restrict (W i))).toReal ≤ M i)) →
      ∀ (t : ℕ → ℕ), StrictMono t →
        ∃ (r : ℕ → ℕ) (start : I → ℕ)
          (L : (i : I) → (j : ℕ) → OverlapWindowLimit (K i j))
          (hLim : I → E4 → Matrix2) (DLim : I → Fin 4 → E4 → Matrix2),
          StrictMono r ∧
          ExhaustedOverlapRowsOf W K
            (fun i n => h i (t (r (start i + n))))
            (fun i n => D i (t (r (start i + n)))) L hLim DLim


open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions)

open private nested_subsequence_diagonal from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

/-- Each countable requirement contributes a subsequence. The final tail for that
requirement factors through its contribution by a cofinal map. -/
private theorem countable_subsequence_tails
    (I : Type u) [Countable I] (P : I → (ℕ → ℕ) → Prop)
    (hStep : ∀ i (s : ℕ → ℕ), StrictMono s →
      ∃ q : ℕ → ℕ, StrictMono q ∧ P i (s ∘ q)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i,
      ∃ (s ρ : ℕ → ℕ) (start : ℕ), P i s ∧ Tendsto ρ atTop atTop ∧
        ∀ n, r (start + n) = s (ρ n) := by
  classical
  let _ : Encodable I := Encodable.ofCountable I
  have hSelect (j : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :
      ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ i : I, Encodable.decode (α := I) j = some i → P i (s ∘ q) := by
    cases Encodable.decode (α := I) j with
    | none =>
        refine ⟨id, strictMono_id, ?_⟩
        intro i hi
        cases hi
    | some i =>
        obtain ⟨q, hq, hP⟩ := hStep i s hs
        refine ⟨q, hq, ?_⟩
        intro i' hi
        exact Option.some.inj hi ▸ hP
  choose q hq hChosen using hSelect
  let s : ℕ → {p : ℕ → ℕ // StrictMono p} :=
    fun j => Nat.rec ⟨id, strictMono_id⟩
      (fun k p => ⟨p.val ∘ q k p.val p.property, p.property.comp (hq k p.val p.property)⟩) j
  obtain ⟨hMono, hTail⟩ := nested_subsequence_diagonal
    (fun j => (s j).val) (fun j => q j (s j).val (s j).property)
    (fun j => (s j).property) (fun j => hq j (s j).val (s j).property) (fun _ => rfl)
  refine ⟨fun n => (s (n + 1)).val n, hMono, ?_⟩
  intro i
  let j := Encodable.encode i
  obtain ⟨ρ, hρ, hEq⟩ := hTail j
  have hShift : StrictMono (fun n : ℕ => j + n) :=
    fun _ _ hlt => Nat.add_lt_add_left hlt j
  exact ⟨(s (j + 1)).val, ρ ∘ (fun n => j + n), j,
    hChosen j (s j).val (s j).property i (Encodable.encodek i),
    hρ.comp hShift.tendsto_atTop, fun n => hEq (j + n) (Nat.le_add_right j n)⟩

private theorem reindex_overlap_window_limit {K : Set E4}
    {h : ℕ → E4 → Matrix2} {D : ℕ → Fin 4 → E4 → Matrix2}
    {L : OverlapWindowLimit K} (hL : OverlapWindowLimitOf h D L)
    (ρ : ℕ → ℕ) (hρ : Tendsto ρ atTop atTop) :
    OverlapWindowLimitOf (h ∘ ρ) (D ∘ ρ)
      ⟨L.rep ∘ ρ, L.firstRep ∘ ρ, L.value, L.firstValue⟩ := by
  rcases hL with ⟨hRep, hFirstRep, hValue, hFirstValue, hHolder, hMem, hFirstMem,
    hValueMem, hFirstValueMem, hLp, hFirstLp⟩
  exact ⟨fun n => hRep (ρ n), fun n k => hFirstRep (ρ n) k,
    hValue.comp hρ, fun k => (hFirstValue k).comp hρ,
    fun β ε hβ hβ' hε => hρ.eventually (hHolder β ε hβ hβ' hε),
    fun n => hMem (ρ n), fun n k => hFirstMem (ρ n) k, hValueMem, hFirstValueMem,
    hLp.comp hρ, fun k => (hFirstLp k).comp hρ⟩

theorem the_actual_countable_coulomb_overlaps_have_their_same_global_limits :
    ExpectedActualCountableCoulombOverlapsHaveTheirSameGlobalLimits.{u} := by
  classical
  intro I _ W K hWindows h D Q M hM hEventually t ht
  choose threshold hValid using fun i => eventually_atTop.mp (hEventually i)
  let P (i : I) (s : ℕ → ℕ) : Prop :=
    ∃ (L : (_ : Unit) → (j : ℕ) → OverlapWindowLimit (K i j))
      (hLim : Unit → E4 → Matrix2) (DLim : Unit → Fin 4 → E4 → Matrix2),
      ExhaustedOverlapRowsOf (fun _ => W i) (fun _ => K i)
        (fun _ n => h i (t (s n))) (fun _ n => D i (t (s n))) L hLim DLim
  have hStep (i : I) (s : ℕ → ℕ) (hs : StrictMono s) :
      ∃ q : ℕ → ℕ, StrictMono q ∧ P i (s ∘ q) := by
    let tailStage (n : ℕ) := t (s (threshold i + n))
    have hAtTail (n : ℕ) : threshold i ≤ tailStage n :=
      (Nat.le_add_right (threshold i) n).trans ((ht.comp hs).id_le (threshold i + n))
    obtain ⟨q, L, hLim, DLim, hq, hRows⟩ :=
      the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions.{0}
        Unit (fun _ => W i) (fun _ => K i) (fun _ => hWindows i)
        (fun _ n => h i (tailStage n)) (fun _ n => D i (tailStage n))
        (fun _ n => Q i (tailStage n)) (M i) (hM i)
        (fun _ n => (hValid i (tailStage n) (hAtTail n)).1)
        (fun _ n => (hValid i (tailStage n) (hAtTail n)).2.1)
        (fun _ n k => (hValid i (tailStage n) (hAtTail n)).2.2.1 k)
        (fun _ n j k => (hValid i (tailStage n) (hAtTail n)).2.2.2 j k)
        id strictMono_id
    exact ⟨fun n => threshold i + q n, fun _ _ hlt => Nat.add_lt_add_left (hq hlt) _,
      L, hLim, DLim, hRows⟩
  obtain ⟨r, hr, hTails⟩ := countable_subsequence_tails I P hStep
  choose s ρ start hP hρ hFactor using hTails
  choose localL hLim DLim hRows using hP
  let L (i : I) (j : ℕ) : OverlapWindowLimit (K i j) :=
    ⟨(localL i () j).rep ∘ ρ i, (localL i () j).firstRep ∘ ρ i,
      (localL i () j).value, (localL i () j).firstValue⟩
  refine ⟨r, start, L, fun i => hLim i (), fun i => DLim i (), hr, ?_,
    fun i => (hRows i).2.1 (), fun i => (hRows i).2.2.1 (),
    fun i j => (hRows i).2.2.2.1 () j, fun i j k => (hRows i).2.2.2.2 () j k⟩
  intro i j
  have hStage : (fun n => r (start i + n)) = s i ∘ ρ i := funext (hFactor i)
  change OverlapWindowLimitOf
    (h i ∘ t ∘ (fun n => r (start i + n)))
    (D i ∘ t ∘ (fun n => r (start i + n))) (L i j)
  rw [hStage]
  exact reindex_overlap_window_limit ((hRows i).1 () j) (ρ i) (hρ i)

end KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits
