import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedWeakFirstOrderLiftsItsActualOrderedJets

open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder actualFirstOrder)

def ExpectedActualBufferedWeakFirstOrderLiftsItsSameOrderedJets : Prop :=
  ∀ (n : ℕ) (A : Fin 4 → E4 → C4 →L[ℂ] C4) (K : Set E4)
    (v : E4 → C4) (F : List (Fin 4) → E4 → C4) (C ε : ℝ),
    let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    IsCompact K → (∀ i x, x ∈ K → fderiv ℝ (A i) x = 0) →
    Function.support v ⊆ K → MemLp v 2 volume → weakFirstOrder A B v (F []) →
    (∀ w, w.length ≤ n → Function.support (F w) ⊆ K ∧ MemLp (F w) 2 volume) →
    (∀ w i, w.length < n → firstWeakJet (F w) (F (i :: w)) i) →
    0 ≤ C → 0 < ε →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : E4) ε →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A B f) 2 volume),
        ‖hD.toLp _‖ ≤ C * ‖hg.toLp _‖) →
    ∃ U : List (Fin 4) → E4 → C4,
      U [] = v ∧
      (∀ w, w.length ≤ n + 1 → Function.support (U w) ⊆ K ∧ MemLp (U w) 2 volume) ∧
      (∀ w i, w.length ≤ n → firstWeakJet (U w) (U (i :: w)) i) ∧
      ∀ w, w.length ≤ n → weakFirstOrder A B (U w) (F w)


open Filter
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (the_same_compact_weak_field_has_its_actual_first_jet
    the_same_weak_row_has_its_actual_differentiated_commutator)
open private literal_jet_on_buffer firstWeakJet_congr from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

theorem the_actual_buffered_weak_first_order_lifts_its_same_ordered_jets :
    ExpectedActualBufferedWeakFirstOrderLiftsItsSameOrderedJets := by
  classical
  intro n A K v F C ε B hA hK hDA hv hVL hBase hF hDF hC hε hEstimate
  have hB : ContDiff ℝ ∞ B := contDiff_const
  have hBc : HasCompactSupport B := HasCompactSupport.zero
  have gain (f g : E4 → C4)
      (hf : Function.support f ⊆ K ∧ MemLp f 2 volume)
      (hg : Function.support g ⊆ K ∧ MemLp g 2 volume)
      (hrow : weakFirstOrder A B f g) :
      ∃ D : Fin 4 → E4 → C4,
        (∀ i, Function.support (D i) ⊆ K ∧ MemLp (D i) 2 volume) ∧
        ∀ i, firstWeakJet f (D i) i := by
    obtain ⟨J, hJ, _, hJK⟩ := the_same_compact_weak_field_has_its_actual_first_jet
      A B K f g C ε hA hB hBc hK hf.1 hg.1 hf.2 hg.2 hrow hC hε hEstimate
    have hLiteral (i : Fin 4) := literal_jet_on_buffer hK (J i) (hJK i)
    exact ⟨fun i => K.indicator (J i), fun i => ⟨(hLiteral i).2.1, (hLiteral i).1⟩,
      fun i => firstWeakJet_congr (hJ i) EventuallyEq.rfl (hLiteral i).2.2⟩
  have differentiate (f g gj : E4 → C4) (D : Fin 4 → E4 → C4) (j : Fin 4)
      (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hgj : MemLp gj 2 volume)
      (hD : ∀ i, Function.support (D i) ⊆ K ∧ MemLp (D i) 2 volume)
      (hJet : ∀ i, firstWeakJet f (D i) i) (hGJet : firstWeakJet g gj j)
      (hrow : weakFirstOrder A B f g) :
      weakFirstOrder A B (D j) gj := by
    let d := S4StereographicMetric.basis j
    let r := fun x => gj x -
      (∑ i : Fin 4, (fderiv ℝ (A i) x d) (D i x)) - (fderiv ℝ B x d) (f x)
    have hCorrected : weakFirstOrder A B (D j) r :=
      (the_same_weak_row_has_its_actual_differentiated_commutator A B f g D j gj
        hA hB hBc hf hg hgj (fun i => ⟨(hD i).2, hJet i⟩) hGJet hrow).2
    have hZero (i : Fin 4) (x : E4) : (fderiv ℝ (A i) x d) (D i x) = 0 := by
      by_cases hx : x ∈ K
      · simp only [hDA i x hx, zero_apply]
      · have hDx : D i x = 0 := by
          by_contra hn
          exact hx ((hD i).1 hn)
        rw [hDx, map_zero]
    have hr : r = gj := by
      funext x
      have hB' : fderiv ℝ B x = 0 := fderiv_const_apply _
      simp only [r, hZero, Finset.sum_const_zero, sub_zero, hB', zero_apply]
    rwa [hr] at hCorrected
  have levels (m : ℕ) (hm : m ≤ n) :
      ∃ U : List (Fin 4) → E4 → C4,
        U [] = v ∧
        (∀ w, w.length ≤ m + 1 → Function.support (U w) ⊆ K ∧ MemLp (U w) 2 volume) ∧
        (∀ w i, w.length ≤ m → firstWeakJet (U w) (U (i :: w)) i) ∧
        ∀ w, w.length ≤ m → weakFirstOrder A B (U w) (F w) := by
    induction m with
    | zero =>
      obtain ⟨D, hD, hJet⟩ := gain v (F []) ⟨hv, hVL⟩ (hF [] (by simp)) hBase
      let U : List (Fin 4) → E4 → C4
        | [] => v
        | i :: _ => D i
      refine ⟨U, rfl, ?_, ?_, ?_⟩
      · intro w _
        cases w with
        | nil => exact ⟨hv, hVL⟩
        | cons i _ => exact hD i
      · intro w i hw
        cases w with
        | nil => exact hJet i
        | cons j w => simp at hw
      · intro w hw
        cases w with
        | nil => exact hBase
        | cons j w => simp at hw
    | succ m ih =>
      obtain ⟨U, hU0, hU, hUJet, hURow⟩ := ih (Nat.le_trans (Nat.le_succ m) hm)
      have nextRow (w : List (Fin 4)) (hw : w.length ≤ m + 1) :
          weakFirstOrder A B (U w) (F w) := by
        cases w with
        | nil => simpa using hURow [] (by simp)
        | cons j w =>
          have hTail : w.length ≤ m := by
            simp only [List.length_cons] at hw
            omega
          have hTailN : w.length < n := by omega
          have hChild (i : Fin 4) : (i :: w).length ≤ m + 1 := by
            simp only [List.length_cons]
            omega
          exact differentiate (U w) (F w) (F (j :: w)) (fun i => U (i :: w)) j
            (hU w (by omega)).2 (hF w hTailN.le).2 (hF (j :: w) (hw.trans hm)).2
            (fun i => hU (i :: w) (hChild i)) (hUJet w · hTail) (hDF w j hTailN) (hURow w hTail)
      have newRows (w : List (Fin 4)) (hw : w.length = m + 1) :
          ∃ D : Fin 4 → E4 → C4,
            (∀ i, Function.support (D i) ⊆ K ∧ MemLp (D i) 2 volume) ∧
            ∀ i, firstWeakJet (U w) (D i) i :=
        gain (U w) (F w) (hU w hw.le) (hF w (hw.le.trans hm)) (nextRow w hw.le)
      let D (w : List (Fin 4)) (hw : w.length = m + 1) := Classical.choose (newRows w hw)
      have hD (w : List (Fin 4)) (hw : w.length = m + 1) :=
        Classical.choose_spec (newRows w hw)
      let U' : List (Fin 4) → E4 → C4
        | [] => U []
        | i :: w => if hw : w.length = m + 1 then D w hw i else U (i :: w)
      have keep (w : List (Fin 4)) (hw : w.length ≤ m + 1) : U' w = U w := by
        cases w with
        | nil => rfl
        | cons i w =>
          have hlt : w.length < m + 1 := by
            simp only [List.length_cons] at hw
            omega
          simp only [U', dite_eq_right hlt.ne]
      have newValue (w : List (Fin 4)) (i : Fin 4) (hw : w.length = m + 1) :
          U' (i :: w) = D w hw i := by
        simp only [U', dite_eq_left hw]
      refine ⟨U', (keep [] (by simp)).trans hU0, ?_, ?_, ?_⟩
      · intro w hw
        by_cases hOld : w.length ≤ m + 1
        · rw [keep w hOld]
          exact hU w hOld
        · cases w with
          | nil => simp at hOld
          | cons i w =>
            have hNew : w.length = m + 1 := by
              simp only [List.length_cons] at hw hOld
              omega
            rw [newValue w i hNew]
            exact (hD w hNew).1 i
      · intro w i hw
        rw [keep w hw]
        by_cases hNew : w.length = m + 1
        · rw [newValue w i hNew]
          exact (hD w hNew).2 i
        · have hOld : w.length ≤ m := by omega
          rw [keep (i :: w) (by simp only [List.length_cons]; omega)]
          exact hUJet w i hOld
      · intro w hw
        rw [keep w hw]
        exact nextRow w hw
  exact levels n le_rfl

end KnotHolonomy.ProofExecution20261113.OriginalBufferedWeakFirstOrderLiftsItsActualOrderedJets
