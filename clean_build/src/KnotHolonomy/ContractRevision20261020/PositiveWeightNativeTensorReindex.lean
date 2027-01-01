import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import KnotHolonomy.ContractRevision20261020.NativeCovariantTensor

/-!
Permutation of the actual tangent arguments commutes with every original
native covariant jet. The recursive index map fixes each new derivative slot;
it never exchanges derivative order. This proof uses the literal original
connection and its literal LC correction sum. The resulting original metric
coefficient norm is unchanged at every order.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeMetricCoordinates

/-- Extend a slot equivalence by retaining the new first derivative slot. -/
def nativeFinSuccReindex {p r : ℕ} (e : Fin p ≃ Fin r) :
    Fin (p+1) ≃ Fin (r+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cases_succ,Equiv.symm_apply_apply]
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Fin.cases_succ,Equiv.apply_symm_apply]

@[simp] theorem nativeFinSuccReindex_zero {p r : ℕ} (e : Fin p ≃ Fin r) :
    nativeFinSuccReindex e 0 = 0 := rfl

@[simp] theorem nativeFinSuccReindex_succ {p r : ℕ}
    (e : Fin p ≃ Fin r) (i : Fin p) :
    nativeFinSuccReindex e i.succ = (e i).succ := rfl

/-- Every newly prepended derivative index stays in its original position. -/
def nativeJetReindex {p r : ℕ} (e : Fin p ≃ Fin r) :
    (j : ℕ) → Fin (tensorRank p j) ≃ Fin (tensorRank r j)
  | 0 => e
  | j+1 => nativeFinSuccReindex (nativeJetReindex e j)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- This changes only the positions of the arguments of the same tensor. -/
def nativeTensorReindex {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) : Tensor (n := n) (V := V) r :=
  fun q => ContinuousMultilinearMap.domDomCongr e (a q)

@[simp] theorem nativeTensorReindex_apply {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) (q : M)
    (v : Fin r → TangentSpace (𝓡 n) q) :
    nativeTensorReindex e a q v = a q (fun i => v (e i)) := rfl

theorem nativeTensorReindex_smooth {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) :
    SmoothTensor F (nativeTensorReindex e a) := by
  intro q index
  exact ha q (fun i => index (e i))

/-- Literal connection/LC algebra, before any norm estimate. No differentiability
hypothesis is needed for reindexing a fixed original formula. -/
theorem nativeIteratedCovariantJet_reindex {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) (j : ℕ) :
    ∀ (X : Fin (tensorRank r j) → VectorField (n := n) (M := M)) (q : M),
    iteratedCovariantJet F g A (nativeTensorReindex e a) j X q =
      iteratedCovariantJet F g A a j (fun i => X (nativeJetReindex e j i)) q := by
  induction j with
  | zero =>
      intro X q
      rfl
  | succ j ih =>
      intro X q
      dsimp only [tensorRank] at X
      classical
      let sigma := nativeJetReindex e j
      let tail : Fin (tensorRank r j) → VectorField (n := n) (M := M) :=
        fun i => X i.succ
      have hsection :
          iteratedCovariantJet F g A (nativeTensorReindex e a) j tail =
          iteratedCovariantJet F g A a j (fun i => tail (sigma i)) := by
        funext x
        exact ih tail x
      have hsum :
          (∑ i : Fin (tensorRank r j),
            iteratedCovariantJet F g A (nativeTensorReindex e a) j
              (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q) =
          ∑ i : Fin (tensorRank p j),
            iteratedCovariantJet F g A a j
              (Function.update (fun l => tail (sigma l)) i
                (leviCivitaFormula g (tail (sigma i)) (X 0))) q := by
        symm
        apply Fintype.sum_equiv sigma
        intro i
        rw [ih]
        have hu := Function.update_comp_eq_of_injective tail sigma.injective i
          (leviCivitaFormula g (tail (sigma i)) (X 0))
        exact congrArg (fun Y => iteratedCovariantJet F g A a j Y q) hu.symm
      change A (iteratedCovariantJet F g A (nativeTensorReindex e a) j tail) q (X 0 q) -
          (∑ i : Fin (tensorRank r j),
            iteratedCovariantJet F g A (nativeTensorReindex e a) j
              (Function.update tail i (leviCivitaFormula g (tail i) (X 0))) q) =
        A (iteratedCovariantJet F g A a j (fun i => tail (sigma i))) q (X 0 q) -
          (∑ i : Fin (tensorRank p j),
            iteratedCovariantJet F g A a j
              (Function.update (fun l => tail (sigma l)) i
                (leviCivitaFormula g (tail (sigma i)) (X 0))) q)
      rw [hsection,hsum]

theorem nativeJetAt_reindex {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) (j : ℕ) (q : M)
    (v : Fin (tensorRank r j) → TangentSpace (𝓡 n) q) :
    jetAt F g A (nativeTensorReindex e a) j q v =
      jetAt F g A a j q (fun i => v (nativeJetReindex e j i)) :=
  nativeIteratedCovariantJet_reindex F g A e a j
    (fun i => FiberBundle.extend (Model n) (v i)) q

variable {s : ℕ} (basis : Module.Basis (Fin s) ℝ F) (weight : M → ℝ)

/-- The identical actual metric coefficient norm at every original jet order.
No norm or metric is introduced on the tangent-space model. -/
theorem nativeWeightedJet_reindex_norm_sq {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) (j : ℕ) (q : M) :
    ‖weightedJet F g A basis weight (nativeTensorReindex e a) j q‖^2 =
      ‖weightedJet F g A basis weight a j q‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [weightedJet,PiLp.toLp_apply,Fintype.sum_prod_type,nativeJetAt_reindex]
  apply Fintype.sum_equiv ((nativeJetReindex e j).symm.arrowCongr (Equiv.refl (Fin n)))
  intro index
  rfl

theorem nativeWeightedJet_reindex_norm {p r : ℕ} (e : Fin p ≃ Fin r)
    (a : Tensor (n := n) (V := V) p) (j : ℕ) (q : M) :
    ‖weightedJet F g A basis weight (nativeTensorReindex e a) j q‖ =
      ‖weightedJet F g A basis weight a j q‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (nativeWeightedJet_reindex_norm_sq F g A basis weight e a j q)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
