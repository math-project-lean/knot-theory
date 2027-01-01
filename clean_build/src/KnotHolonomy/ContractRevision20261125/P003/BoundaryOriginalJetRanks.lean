import KnotHolonomy.FullContracts20261013.CovariantSobolev

/-! Rank normalization for the literal original covariant-jet recursion.
The only change is the proved equality tensorRank p k = p+k. Every step is
the original covariantStep, and heterogeneous equality to the original
iteratedCovariantJet is proved before using this adapter. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOriginalJetRanks
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem tensorRank_eq_add (p k : ℕ) : tensorRank p k = p+k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [tensorRank, Nat.add_succ] using congrArg Nat.succ ih

def nativeJet (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) :
    (k : ℕ) → TensorOnFields (n := n) (V := fun _ : M => H) (p+k)
  | 0 => fun X q => a q (fun j => X j q)
  | k+1 => covariantStep H g A (p+k) (nativeJet g A a k)

theorem covariantStep_heq (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {r s : ℕ} (hrs : r = s)
    {T : TensorOnFields (n := n) (V := fun _ : M => H) r}
    {Q : TensorOnFields (n := n) (V := fun _ : M => H) s}
    (hT : HEq T Q) : HEq (covariantStep H g A r T) (covariantStep H g A s Q) := by
  cases hrs
  cases hT
  rfl

theorem nativeJet_heq_original (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) (k : ℕ) :
    HEq (nativeJet g A a k) (iteratedCovariantJet H g A a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact covariantStep_heq g A (tensorRank_eq_add p k).symm ih

theorem fields_heq_apply {r s : ℕ} (hrs : r = s)
    {T : TensorOnFields (n := n) (V := fun _ : M => H) r}
    {Q : TensorOnFields (n := n) (V := fun _ : M => H) s}
    (hT : HEq T Q) (X : Fin s → VectorField (n := n) (M := M)) (q : M) :
    T (fun j => X (Fin.cast hrs j)) q = Q X q := by
  cases hrs
  cases hT
  rfl

/-- Exact original jet evaluation after the sole, order-preserving rank cast. -/
theorem nativeJet_eq_original (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) (k : ℕ)
    (X : Fin (tensorRank p k) → VectorField (n := n) (M := M)) (q : M) :
    nativeJet g A a k (fun j => X (Fin.cast (tensorRank_eq_add p k).symm j)) q =
      iteratedCovariantJet H g A a k X q :=
  fields_heq_apply (tensorRank_eq_add p k).symm (nativeJet_heq_original g A a k) X q

@[simp] theorem nativeJet_zero (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p)
    (X : Fin p → VectorField (n := n) (M := M)) (q : M) :
    nativeJet g A a 0 X q = a q (fun j => X j q) := rfl

@[simp] theorem nativeJet_succ (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) (k : ℕ)
    (X : Fin (p+(k+1)) → VectorField (n := n) (M := M)) (q : M) :
    nativeJet g A a (k+1) X q =
      A (nativeJet g A a k (Fin.tail X)) q (X 0 q) -
        ∑ j : Fin (p+k), nativeJet g A a k
          (Function.update (Fin.tail X) j (leviCivitaFormula g (X j.succ) (X 0))) q := rfl

#print axioms nativeJet_eq_original

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOriginalJetRanks
