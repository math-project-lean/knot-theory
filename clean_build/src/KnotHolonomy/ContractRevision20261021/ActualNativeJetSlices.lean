import KnotHolonomy.ContractRevision20261021.ActualNativeJetSlotAlgebra

/-!
SOURCE ONLY. Freeze the actual ordered derivative arguments by repeated
continuous left currying. The remaining continuous multilinear map is the
original tensor on its original last slots, with no new tensor witness.

A finite linear relation known for all tuples of one genuine tangent basis
then holds for arbitrary derivative arguments. The proof only uses linear
extensionality in one leading argument at a time. It does not exchange
derivative order, differentiate a preferred selector, or assert a Hodge,
norm, measurable-space, core, or completion result.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualNativeJetSlices
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open ActualNativeJetSlotAlgebra

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Functoriality of the literal ordered argument concatenation. -/
theorem nativeJetConcat_map {A B : Type*} (f : A → B) (p j : ℕ)
    (leading : Fin j → A) (tail : Fin p → A) :
    (fun i => f (nativeJetConcat p j leading tail i)) =
      nativeJetConcat p j (fun i => f (leading i)) (fun i => f (tail i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · exact congrFun (ih (fun i => leading i.succ)) i

/-- The SAME tensor with its actual ordered leading arguments fixed. -/
def nativeJetSlice (p : ℕ) :
    (j : ℕ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V →
      (Fin j → E) → ContinuousMultilinearMap ℝ (fun _ : Fin p => E) V :=
  Nat.rec (motive := fun j =>
    ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V →
      (Fin j → E) → ContinuousMultilinearMap ℝ (fun _ : Fin p => E) V)
    (fun T _ => T)
    (fun _ slice T leading =>
      slice (T.curryLeft (leading 0)) (fun i => leading i.succ))

@[simp] theorem nativeJetSlice_zero (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) V)
    (leading : Fin 0 → E) : nativeJetSlice p 0 T leading = T := rfl

@[simp] theorem nativeJetSlice_succ (p j : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p (j+1)) => E) V)
    (leading : Fin (j+1) → E) :
    nativeJetSlice p (j+1) T leading =
      nativeJetSlice p j (T.curryLeft (leading 0)) (fun i => leading i.succ) := rfl

theorem nativeJetSlice_apply (p : ℕ) :
    ∀ (j : ℕ)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V)
      (leading : Fin j → E) (tail : Fin p → E),
      nativeJetSlice p j T leading tail = T (nativeJetConcat p j leading tail) := by
  intro j
  induction j with
  | zero => intro T leading tail; rfl
  | succ j ih =>
      intro T leading tail
      change nativeJetSlice p j (T.curryLeft (leading 0))
        (fun i => leading i.succ) tail =
          T.curryLeft (leading 0)
            (nativeJetConcat p j (fun i => leading i.succ) tail)
      exact ih (T.curryLeft (leading 0)) (fun i => leading i.succ) tail

/-- A fixed finite linear relation on all basis tuples extends to every
ordered leading tuple. `L` is later the SAME actual fiber-coordinate map;
the scalar coefficients and original-slot arguments are fixed throughout.
No derivative or regularity hypothesis is hidden in this linear step. -/
theorem nativeJetPrefix_linearImage_relation {ι κ : Type*} [Fintype κ]
    (basis : Module.Basis ι ℝ E) (L : V →ₗ[ℝ] W) (p : ℕ)
    (tail : Fin p → E) (tails : κ → Fin p → E) (c : κ → ℝ) :
    ∀ (j : ℕ)
      (T U : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V),
      (∀ index : Fin j → ι,
        L (U (nativeJetConcat p j (fun i => basis (index i)) tail)) =
          ∑ k : κ, c k • L (T (nativeJetConcat p j
            (fun i => basis (index i)) (tails k)))) →
      ∀ leading : Fin j → E,
        L (U (nativeJetConcat p j leading tail)) =
          ∑ k : κ, c k • L (T (nativeJetConcat p j leading (tails k))) := by
  intro j
  induction j with
  | zero =>
      intro T U hbasis leading
      simpa only [nativeJetConcat_zero] using hbasis (fun i => Fin.elim0 i)
  | succ j ih =>
      intro T U hbasis leading
      let rest : Fin j → E := fun i => leading i.succ
      let gap : E →ₗ[ℝ] W :=
        { toFun := fun x =>
            L (U.curryLeft x (nativeJetConcat p j rest tail)) -
              ∑ k : κ, c k • L (T.curryLeft x (nativeJetConcat p j rest (tails k)))
          map_add' := by
            intro x y
            simp only [map_add, ContinuousMultilinearMap.add_apply,
              smul_add, Finset.sum_add_distrib]
            abel
          map_smul' := by
            intro r x
            simp only [map_smul, ContinuousMultilinearMap.smul_apply,
              smul_sub, Finset.smul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            exact smul_comm (c k) r _ }
      have hgap : gap = 0 := by
        apply basis.ext
        intro i
        change L (U.curryLeft (basis i) (nativeJetConcat p j rest tail)) -
          (∑ k : κ, c k • L (T.curryLeft (basis i)
            (nativeJetConcat p j rest (tails k)))) = 0
        apply sub_eq_zero.mpr
        apply ih (T.curryLeft (basis i)) (U.curryLeft (basis i)) ?_ rest
        intro index
        exact hbasis (Fin.cons i index)
      have hz := congrArg (fun A : E →ₗ[ℝ] W => A (leading 0)) hgap
      change L (U.curryLeft (leading 0) (nativeJetConcat p j rest tail)) -
        (∑ k : κ, c k • L (T.curryLeft (leading 0)
          (nativeJetConcat p j rest (tails k)))) = 0 at hz
      exact sub_eq_zero.mp hz

#print axioms nativeJetConcat_map
#print axioms nativeJetSlice_apply
#print axioms nativeJetPrefix_linearImage_relation
end KnotHolonomy.ContractRevision20261021.ActualNativeJetSlices
