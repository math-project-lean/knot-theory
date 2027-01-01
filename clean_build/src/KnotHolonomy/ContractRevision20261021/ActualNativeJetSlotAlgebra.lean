import KnotHolonomy.ContractRevision20261021.ActualTwoFormJetAlternation

/-!
SOURCE ONLY. Finite index bookkeeping for the literal original tensorRank,
whose new derivative argument is prepended at every step. The concatenation
below inserts one prescribed ordered list of derivative arguments before
the original arguments; it does not permute derivative order or change a
physical tensor.

The LC sum is split into derivative arguments and original arguments. This
is the finite identity needed to apply the same six-pair Hodge calculation
at every actual native jet order. No Hodge commutation, norm estimate,
measurability, core admission, or completion result is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualNativeJetSlotAlgebra
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualTwoFormJetAlternation

/-- Prepend the prescribed derivative arguments in their original order.
An explicit Nat.rec keeps the definition independent of generated recursive
implementation helpers. The result has the literal original tensorRank. -/
def nativeJetConcat {A : Type*} (p : ℕ) :
    (j : ℕ) → (Fin j → A) → (Fin p → A) → (Fin (tensorRank p j) → A) :=
  Nat.rec (motive := fun j =>
    (Fin j → A) → (Fin p → A) → (Fin (tensorRank p j) → A))
    (fun _ tail => tail)
    (fun _ concatenate leading tail =>
      Fin.cons (leading 0) (concatenate (fun i => leading i.succ) tail))

@[simp] theorem nativeJetConcat_zero {A : Type*} (p : ℕ)
    (leading : Fin 0 → A) (tail : Fin p → A) :
    nativeJetConcat p 0 leading tail = tail := rfl

@[simp] theorem nativeJetConcat_succ {A : Type*} (p j : ℕ)
    (leading : Fin (j+1) → A) (tail : Fin p → A) :
    nativeJetConcat p (j+1) leading tail =
      Fin.cons (leading 0)
        (nativeJetConcat p j (fun i => leading i.succ) tail) := rfl

/-- Reindexing the original arguments leaves every leading derivative
argument untouched, including its order. -/
theorem nativeJetConcat_reindex {A : Type*} {p r : ℕ} (e : Fin p ≃ Fin r)
    (j : ℕ) (leading : Fin j → A) (tail : Fin r → A) :
    (fun i => nativeJetConcat r j leading tail (nativeJetReindex e j i)) =
      nativeJetConcat p j leading (fun i => tail (e i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      funext i
      refine Fin.cases ?_ (fun t => ?_) i
      · rfl
      · change nativeJetConcat r j (fun i => leading i.succ) tail
          (nativeJetReindex e j t) =
          nativeJetConcat p j (fun i => leading i.succ) (fun i => tail (e i)) t
        exact congrFun (ih (fun i => leading i.succ)) t

/-- The entire original LC slot sum is partitioned exactly once. The first
sum corrects the leading derivative arguments; the second corrects the
original tensor arguments. C is later the SAME actual Christoffel matrix. -/
theorem nativeJetConcat_slotSum {n p : ℕ} (C : Fin n → Fin n → ℝ) (j : ℕ)
    (f : (Fin (tensorRank p j) → Fin n) → ℝ)
    (leading : Fin j → Fin n) (tail : Fin p → Fin n) :
    (∑ slot : Fin (tensorRank p j), ∑ v : Fin n,
      C v (nativeJetConcat p j leading tail slot) *
        f (Function.update (nativeJetConcat p j leading tail) slot v)) =
      (∑ slot : Fin j, ∑ v : Fin n,
        C v (leading slot) *
          f (nativeJetConcat p j (Function.update leading slot v) tail)) +
      ∑ slot : Fin p, ∑ v : Fin n,
        C v (tail slot) *
          f (nativeJetConcat p j leading (Function.update tail slot v)) := by
  induction j with
  | zero => simp only [tensorRank, nativeJetConcat_zero, Fin.sum_univ_zero, zero_add]
  | succ j ih =>
      let rest : Fin j → Fin n := fun i => leading i.succ
      have hleading : leading = Fin.cons (leading 0) rest := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      rw [hleading]
      have h := ih (fun index => f (Fin.cons (leading 0) index)) rest
      have h' := congrArg (fun value : ℝ =>
        (∑ v : Fin n, C v (leading 0) *
          f (Fin.cons v (nativeJetConcat p j rest tail))) + value) h
      simpa only [tensorRank, nativeJetConcat_succ, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
        ← Fin.cons_update, add_assoc] using h'

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- In every SAME physical native jet, fix all derivative arguments before
swapping the two original arguments. No alternative jet witness is used. -/
theorem actualTwoForm_jetAt_concat_swap (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hF : SmoothTensor ASDAdjoint.AdjointModel
        (fun x => (F x).toContinuousMultilinearMap)) (j : ℕ)
      (q : ASDGeometry.Complement G)
      (leading : Fin j → TangentSpace (𝓡 4) q)
      (tail : Fin 2 → TangentSpace (𝓡 4) q),
      jetAt ASDAdjoint.AdjointModel g Dref.val
        (fun x => (F x).toContinuousMultilinearMap) j q
        (nativeJetConcat 2 j leading (fun i => tail (Equiv.swap (0 : Fin 2) 1 i))) =
      -jetAt ASDAdjoint.AdjointModel g Dref.val
        (fun x => (F x).toContinuousMultilinearMap) j q
        (nativeJetConcat 2 j leading tail) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hF j q leading tail
  rw [← nativeJetConcat_reindex (Equiv.swap (0 : Fin 2) 1) j leading tail]
  exact actualTwoForm_jetAt_swap E J g Aref Dref F hF j q
    (nativeJetConcat 2 j leading tail)

#print axioms nativeJetConcat_reindex
#print axioms nativeJetConcat_slotSum
#print axioms actualTwoForm_jetAt_concat_swap
end KnotHolonomy.ContractRevision20261021.ActualNativeJetSlotAlgebra
