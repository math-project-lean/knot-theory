import KnotHolonomy.ContractRevision20261021.ActualNativeJetSlices
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
Actual tangent fibers carry their original topological real-module structure.
Fixing ordered derivative arguments needs only algebraic multilinear currying
and the continuity of inserting fixed entries into a finite product. No norm
on a tangent fiber is selected, and no derivative or metric identity is assumed.

The previously qualified normed-space helper remains unchanged. This adapter
provides the version needed for the literal physical tangent fibers.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualNativeJetTopologicalSlices
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open ActualNativeJetSlotAlgebra

variable {E V W : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- Partial evaluation of one actual continuous multilinear map. Continuity
comes from the original product topology, without a norm on the input fiber. -/
def topologicalNativeCurryLeft {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => E) V) (x : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => E) V where
  toMultilinearMap := T.toMultilinearMap.curryLeft x
  cont := by
    change Continuous (fun v : Fin p → E => T (Fin.cons x v))
    apply T.cont.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact continuous_apply j

theorem topologicalNativeCurryLeft_apply {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => E) V)
    (x : E) (v : Fin p → E) :
    topologicalNativeCurryLeft T x v = T (Fin.cons x v) := rfl

/-- The same tensor with the actual ordered derivative prefix fixed. -/
def topologicalNativeJetSlice (p : ℕ) :
    (j : ℕ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V →
      (Fin j → E) → ContinuousMultilinearMap ℝ (fun _ : Fin p => E) V :=
  Nat.rec (motive := fun j =>
    ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V →
      (Fin j → E) → ContinuousMultilinearMap ℝ (fun _ : Fin p => E) V)
    (fun T _ => T)
    (fun _ slice T leading =>
      slice (topologicalNativeCurryLeft T (leading 0)) (fun i => leading i.succ))

theorem topologicalNativeJetSlice_apply (p : ℕ) :
    ∀ (j : ℕ)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V)
      (leading : Fin j → E) (tail : Fin p → E),
      topologicalNativeJetSlice p j T leading tail =
        T (nativeJetConcat p j leading tail) := by
  intro j
  induction j with
  | zero => intro T leading tail; rfl
  | succ j ih =>
      intro T leading tail
      exact ih (topologicalNativeCurryLeft T (leading 0))
        (fun i => leading i.succ) tail

/-- Finite-basis extension is purely multilinear algebra. The derivative
prefix retains its original order at every induction step. -/
theorem nativeMultilinearPrefix_linearImage_relation {ι κ : Type*} [Fintype κ]
    (basis : Module.Basis ι ℝ E) (L : V →ₗ[ℝ] W) (p : ℕ)
    (tail : Fin p → E) (tails : κ → Fin p → E) (c : κ → ℝ) :
    ∀ (j : ℕ)
      (T U : MultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V),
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
      exact hbasis (fun i => Fin.elim0 i)
  | succ j ih =>
      intro T U hbasis leading
      let rest : Fin j → E := fun i => leading i.succ
      let gap : E →ₗ[ℝ] W :=
        { toFun := fun x =>
            L (U.curryLeft x (nativeJetConcat p j rest tail)) -
              ∑ k : κ, c k • L (T.curryLeft x (nativeJetConcat p j rest (tails k)))
          map_add' := by
            intro x y
            simp only [map_add, MultilinearMap.add_apply,
              smul_add, Finset.sum_add_distrib]
            abel
          map_smul' := by
            intro r x
            simp only [map_smul, MultilinearMap.smul_apply,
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

/-- The same finite relation for actual continuous multilinear tensors,
with no auxiliary norm on their input fibers. -/
theorem topologicalNativeJetPrefix_linearImage_relation {ι κ : Type*} [Fintype κ]
    (basis : Module.Basis ι ℝ E) (L : V →ₗ[ℝ] W) (p : ℕ)
    (tail : Fin p → E) (tails : κ → Fin p → E) (c : κ → ℝ)
    (j : ℕ)
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p j) => E) V)
    (hbasis : ∀ index : Fin j → ι,
      L (U (nativeJetConcat p j (fun i => basis (index i)) tail)) =
        ∑ k : κ, c k • L (T (nativeJetConcat p j
          (fun i => basis (index i)) (tails k))))
    (leading : Fin j → E) :
    L (U (nativeJetConcat p j leading tail)) =
      ∑ k : κ, c k • L (T (nativeJetConcat p j leading (tails k))) :=
  nativeMultilinearPrefix_linearImage_relation basis L p tail tails c j
    T.toMultilinearMap U.toMultilinearMap hbasis leading

#print axioms topologicalNativeCurryLeft
#print axioms topologicalNativeCurryLeft_apply
#print axioms topologicalNativeJetSlice_apply
#print axioms nativeMultilinearPrefix_linearImage_relation
#print axioms topologicalNativeJetPrefix_linearImage_relation
end KnotHolonomy.ContractRevision20261021.ActualNativeJetTopologicalSlices
