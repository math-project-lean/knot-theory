import KnotHolonomy.ContractRevision20261020.NativeSmoothCoreWeakAdmission
import Mathlib.Logic.Function.Iterate

/-!
Iterating the first actual native covariant tensor gives exactly the later
members of the same original jet family. A dependent pair records the actual
rank together with its actual smooth tensor solely to express iteration without
erasing rank transports. The final identities concern the literal original
weighted jets, including arbitrary original weights.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)

/-- A rank label paired with an original tensor and its original smoothness. -/
abbrev NativeSmoothTensorRanks :=
  (p : ℕ) × {T : Tensor (n := n) (V := V) p // SmoothTensor F T}

/-- The literal same-reference native derivative, retaining its actual rank. -/
def nativeSmoothTensorRankStep
    (T : NativeSmoothTensorRanks (n := n) F (V := V)) : NativeSmoothTensorRanks (n := n) F (V := V) :=
  ⟨T.1+1, ⟨nativeCovariantTensor F g A T.2.val T.2.property,
    nativeCovariantTensor_smooth F basis g A hA T.2.val T.2.property⟩⟩

theorem nativeSmoothTensorJet_rank_iteration {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) :
    (⟨tensorRank p j,nativeSmoothTensorJet F basis g A hA a ha j⟩ :
      NativeSmoothTensorRanks (n := n) F (V := V)) =
      (nativeSmoothTensorRankStep F basis g A hA)^[j] ⟨p,⟨a,ha⟩⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [← ih]
      rfl

/-- An equality of the actual rank/tensor pairs. The tensor witness on both
sides is the SAME recursively specified native family. -/
theorem nativeSmoothTensorJet_shift_rank {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (j : ℕ) :
    (⟨tensorRank (p+1) j,
      nativeSmoothTensorJet F basis g A hA (nativeCovariantTensor F g A a ha)
        (nativeCovariantTensor_smooth F basis g A hA a ha) j⟩ :
      NativeSmoothTensorRanks (n := n) F (V := V)) =
    ⟨tensorRank p (j+1),nativeSmoothTensorJet F basis g A hA a ha (j+1)⟩ := by
  rw [nativeSmoothTensorJet_rank_iteration,nativeSmoothTensorJet_rank_iteration]
  rw [Function.iterate_succ_apply]
  rfl

include hA

/-- Exact norm identity for every original jet of the original first native
derivative. It is valid for the identical arbitrary original weight. -/
theorem nativeWeightedJet_nativeCovariantTensor_norm {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (weight : M → ℝ) (j : ℕ) (q : M) :
    ‖weightedJet F g A basis weight (nativeCovariantTensor F g A a ha) j q‖ =
      ‖weightedJet F g A basis weight a (j+1) q‖ := by
  have h := congrArg
    (fun T : NativeSmoothTensorRanks (n := n) F (V := V) =>
      ‖weightedTensor F g basis weight T.2.val q‖)
    (nativeSmoothTensorJet_shift_rank F basis g A hA a ha j)
  simpa only [nativeSmoothTensorJet_weighted_eq] using h

theorem nativeWeightedJet_nativeCovariantTensor_norm_sq {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (weight : M → ℝ) (j : ℕ) (q : M) :
    ‖weightedJet F g A basis weight (nativeCovariantTensor F g A a ha) j q‖^2 =
      ‖weightedJet F g A basis weight a (j+1) q‖^2 := by
  rw [nativeWeightedJet_nativeCovariantTensor_norm F basis g A hA a ha weight j q]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
