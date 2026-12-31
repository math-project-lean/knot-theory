import KnotHolonomy.ProofExecution20261113.OriginalWeakHessianGluingOverActualFiniteOpenCover

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteCartesianWeakJetsGlueOnTheActualBall

#eval IO.eprintln "B1010:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev B := Metric.ball (0 : X) 1
private abbrev m : Measure X := volume
private abbrev μ := m.restrict B
private abbrev F := Lp ℝ 2 μ
private abbrev L (O : Set X) := Lp ℝ 2 (m.restrict O)
private abbrev Word := List (Fin 4)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private def W (O : Set X) (v : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ k : Fin 4, (∫ x : X, g k x * φ x ∂(m.restrict O)) =
      -(∫ x : X, v x * d φ k x ∂(m.restrict O))

private theorem glue_next_columns {M : ℕ} {O : Fin M → Set X}
    (hOpen : ∀ i, IsOpen (O i)) (hCover : (⋃ i, O i) = B)
    (v : F) (h : ∀ i : Fin M, Fin 4 → L (O i))
    (hLocal : ∀ i, W (O i) v (fun j x => h i j x)) :
    ∃ V : Fin 4 → F,
      (∀ i j, (fun x => V j x) =ᵐ[m.restrict (O i)] fun x => h i j x) ∧
      W B v (fun j x => V j x) ∧
      (∀ j, ‖V j‖ ≤ ∑ i : Fin M, ‖h i j‖) := by
  obtain ⟨H, hRead, hWeak, hBound, _⟩ :=
    OriginalWeakHessianGluingOverActualFiniteOpenCover.the_same_local_weak_hessians_glue_with_exact_overlap_values_and_norm
      M O hOpen hCover (fun _ => v) (fun i k _ => h i k) (fun i _ => hLocal i)
  exact ⟨fun j => H j 0, fun i j => hRead i j 0, hWeak 0, fun j => hBound j 0⟩

#eval IO.eprintln "B1010:SAME_B974_FIRST_COLUMN_WITH_EXACT_NORM:NOT_PASS"

private theorem glue_through_depth {N M : ℕ} {O : Fin M → Set X}
    (hOpen : ∀ i, IsOpen (O i)) (hCover : (⋃ i, O i) = B)
    (v : F) (A : ∀ i : Fin M, Word → L (O i))
    (hBase : ∀ i, (fun x => A i [] x) =ᵐ[m.restrict (O i)] fun x => v x)
    (hLocal : ∀ i w, w.length ≤ N → W (O i) (A i w) (fun j x => A i (w ++ [j]) x)) :
    ∀ depth : ℕ, depth ≤ N+1 →
      ∃ Z : Word → F,
        Z [] = v ∧
        (∀ i w, w.length ≤ depth →
          (fun x => Z w x) =ᵐ[m.restrict (O i)] fun x => A i w x) ∧
        (∀ w, w.length < depth → W B (Z w) (fun j x => Z (w ++ [j]) x)) ∧
        (∀ w, w.length < depth → ∀ j : Fin 4, ‖Z (w ++ [j])‖ ≤ ∑ i : Fin M, ‖A i (w ++ [j])‖) := by
  intro depth
  induction depth with
  | zero =>
    intro _hDepth
    refine ⟨fun _ => v, rfl, ?_, ?_, ?_⟩
    · intro i w hw
      have hz : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      exact (hBase i).symm
    · intro w hw
      exact (Nat.not_lt_zero w.length hw).elim
    · intro w hw
      exact (Nat.not_lt_zero w.length hw).elim
  | succ depth ih =>
    intro hDepth
    have hDo : depth ≤ N := Nat.le_of_succ_le_succ hDepth
    obtain ⟨Z, hZero, hZread, hZweak, hZbound⟩ := ih (Nat.le_of_lt (Nat.lt_of_succ_le hDepth))
    let Layer := {w : Word // w.length = depth}
    have hStep (w : Layer) :
        ∃ V : Fin 4 → F,
          (∀ i j, (fun x => V j x) =ᵐ[m.restrict (O i)] fun x => A i (w.val ++ [j]) x) ∧
          W B (Z w.val) (fun j x => V j x) ∧
          (∀ j, ‖V j‖ ≤ ∑ i : Fin M, ‖A i (w.val ++ [j])‖) := by
      apply glue_next_columns hOpen hCover (Z w.val) (fun i j => A i (w.val ++ [j]))
      intro i φ hφ hφC hφO j
      have hwN : w.val.length ≤ N := w.property.le.trans hDo
      have hRead := (hZread i w.val w.property.le).symm
      calc
        _ = -(∫ x, A i w.val x * d φ j x ∂(m.restrict (O i))) :=
          hLocal i w.val hwN φ hφ hφC hφO j
        _ = _ := congrArg Neg.neg (integral_congr_ae (hRead.mul EventuallyEq.rfl))
    choose V hVread hVweak hVbound using hStep
    have hNonempty {w : Word} (hw : w.length = depth + 1) : w ≠ [] := by
      intro h
      simp [h] at hw
    have hPrefix {w : Word} (hw : w.length = depth + 1) : w.dropLast.length = depth := by
      rw [List.length_dropLast, hw, Nat.add_sub_cancel]
    let Z' (w : Word) : F :=
      if hw : w.length = depth+1 then V ⟨w.dropLast, hPrefix hw⟩ (w.getLast (hNonempty hw))
      else Z w
    have hEarlier (w : Word) (hw : w.length ≤ depth) : Z' w = Z w := by
      have hne : w.length ≠ depth + 1 := by omega
      exact dite_eq_right hne
    have hNew (w : Layer) (j : Fin 4) : Z' (w.val ++ [j]) = V w j := by
      have hLen : (w.val ++ [j]).length = depth + 1 := by
        simp only [List.length_append, List.length_singleton, w.property]
      rw [show Z' (w.val ++ [j]) =
        V ⟨(w.val ++ [j]).dropLast, hPrefix hLen⟩ ((w.val ++ [j]).getLast (hNonempty hLen))
        from dite_eq_left hLen]
      exact congrArg₂ V (Subtype.ext List.dropLast_concat) (List.getLast_append_singleton w.val)
    have hLength (w : Word) (j : Fin 4) : (w ++ [j]).length = w.length + 1 := by simp
    refine ⟨Z', (hEarlier [] (Nat.zero_le _)).trans hZero, ?_, ?_, ?_⟩
    · intro i w hw
      by_cases hOld : w.length ≤ depth
      · simpa only [hEarlier w hOld] using hZread i w hOld
      · have hLen : w.length = depth+1 := by omega
        let p : Layer := ⟨w.dropLast, hPrefix hLen⟩
        let j := w.getLast (hNonempty hLen)
        have hWord : p.val ++ [j] = w := List.dropLast_append_getLast (hNonempty hLen)
        rw [← hWord, hNew p j]
        exact hVread p i j
    · intro w hw
      have hw₀ : w.length ≤ depth := Nat.le_of_lt_succ hw
      by_cases hOld : w.length < depth
      · have hw₁ (j : Fin 4) : (w ++ [j]).length ≤ depth := by rw [hLength]; omega
        simpa only [hEarlier w hw₀, fun j => hEarlier (w ++ [j]) (hw₁ j)] using hZweak w hOld
      · have heq : w.length = depth := by omega
        let p : Layer := ⟨w, heq⟩
        have hColumn (j : Fin 4) : Z' (w ++ [j]) = V p j := hNew p j
        have hFunction : (fun j x => Z' (w ++ [j]) x) = (fun j x => V p j x) := by
          funext j x
          exact congrArg (fun f : F => f x) (hColumn j)
        rw [hEarlier w hw₀, hFunction]
        exact hVweak p
    · intro w hw j
      by_cases hOld : w.length < depth
      · have hw₁ : (w ++ [j]).length ≤ depth := by rw [hLength]; omega
        simpa only [hEarlier (w ++ [j]) hw₁] using hZbound w hOld j
      · have heq : w.length = depth := by omega
        let p : Layer := ⟨w, heq⟩
        have hColumn : Z' (w ++ [j]) = V p j := hNew p j
        rw [hColumn]
        exact hVbound p j

#eval IO.eprintln "B1010:ALL_OLD_WORDS_PRESERVED_BY_APPENDING_ONE_INDEX:NOT_PASS"

theorem same_finite_local_cartesian_derivative_words_glue_with_actual_values :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let W := fun (O : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ k : Fin 4, (∫ x : E4, g k x * φ x ∂(m.restrict O)) =
        -(∫ x : E4, v x * d φ k x ∂(m.restrict O));
  ∀ (N M : ℕ) (O : Fin M → Set E4),
    (∀ i, IsOpen (O i)) → (⋃ i, O i) = B →
    let F := Lp ℝ 2 μ;
    let L := fun i : Fin M => Lp ℝ 2 (m.restrict (O i));
    ∀ (v : F) (A : ∀ i : Fin M, List (Fin 4) → L i),
      (∀ i : Fin M, (fun x => A i [] x) =ᵐ[m.restrict (O i)] fun x => v x) →
      (∀ (i : Fin M) (w : List (Fin 4)), w.length ≤ N →
        W (O i) (A i w) (fun j x => A i (w ++ [j]) x)) →
      ∃ Z : List (Fin 4) → F,
        Z [] = v ∧
        (∀ (i : Fin M) (w : List (Fin 4)), w.length ≤ N+1 →
          (fun x => Z w x) =ᵐ[m.restrict (O i)] fun x => A i w x) ∧
        (∀ (w : List (Fin 4)), w.length ≤ N →
          W B (Z w) (fun j x => Z (w ++ [j]) x)) ∧
        (∀ (w : List (Fin 4)), w.length ≤ N → ∀ j : Fin 4,
          ‖Z (w ++ [j])‖ ≤ ∑ i : Fin M, ‖A i (w ++ [j])‖)
:= by
  intro E4 B₀ m₀ μ₀ b₀ d₀ W₀ N M O hO hCover F₀ L₀ v A hBase hLocal
  obtain ⟨Z, hZero, hRead, hWeak, hBound⟩ :=
    glue_through_depth hO hCover v A hBase hLocal (N+1) le_rfl
  exact ⟨Z, hZero, hRead, fun w hw => hWeak w (Nat.lt_succ_of_le hw),
    fun w hw => hBound w (Nat.lt_succ_of_le hw)⟩

#eval IO.eprintln "B1010:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalFiniteCartesianWeakJetsGlueOnTheActualBall
