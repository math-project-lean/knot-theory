import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Testing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
open NativeCompactTestStages NativeEuclideanL2
variable {d r : ℕ} {K : Set (NativeE d)} (W : NativeE d → ℝ) (hW : ContDiff ℝ ∞ W)

def testWeight : compactTests d r →ₗ[ℝ] compactTests d r where
  toFun f := by
    refine ⟨fun x => W x • f.val x,hW.smul f.property.1,?_⟩
    obtain ⟨K,hK,h⟩ := f.property.2
    exact ⟨K,hK,fun x hx => by dsimp only; rw [h x hx,smul_zero]⟩
  map_add' f g := by apply Subtype.ext; funext x; exact smul_add _ _ _
  map_smul' c f := by apply Subtype.ext; funext x; exact smul_comm (W x) c (f.val x)

def stageWeight (f : testStage d r K) : testStage d r K :=
  ⟨fun x => W x • f.val x,hW.smul f.property.1,fun x hx => by dsimp only; rw [f.property.2 x hx,smul_zero]⟩

theorem stageWeightBound (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : testStage d r K, jetMax N (stageWeight W hW f) ≤ C * jetMax N f := by
  have horder (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j W x‖ ≤ C := by
    induction n with
    | zero =>
      obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hW.continuous_iteratedFDeriv (m := 0) (by simp)).continuousOn
      refine ⟨max 0 C,le_max_left _ _,?_⟩
      intro j hj x hx
      obtain rfl : j = 0 := by omega
      exact (hC x hx).trans (le_max_right _ _)
    | succ n ih =>
      obtain ⟨C,hC,hb⟩ := ih
      obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (hW.continuous_iteratedFDeriv (m := n+1) (by simp)).continuousOn
      refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
      intro j hj x hx
      by_cases h : j ≤ n
      · exact (hb j h x hx).trans (le_max_left _ _)
      · obtain rfl : j = n+1 := by omega
        exact (hD x hx).trans (le_max_right _ _)
  obtain ⟨C,hC,hb⟩ := horder N
  let B := fun n : ℕ => ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * C
  have hp (n : ℕ) : 0 ≤ B n := Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) hC)
  refine ⟨∑ n ∈ Finset.range (N+1), B n,Finset.sum_nonneg (fun _ _ => hp _),?_⟩
  intro f
  apply jetMax_le _ _ _ (mul_nonneg (Finset.sum_nonneg (fun _ _ => hp _)) (jetMax_nonneg hK _ _))
  intro n hn x hx
  apply (norm_iteratedFDeriv_smul_le hW f.property.1 x (n := n) (by simp)).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((n.choose j : ℝ) * C) * jetMax N f := by
      apply Finset.sum_le_sum; intro j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j (by have := Finset.mem_range.mp hj; omega) x hx) (Nat.cast_nonneg _))
        (norm_iteratedFDeriv_le_jetMax hK N f _ (by omega) x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = B n * jetMax N f := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (jetMax_nonneg hK _ _)

def distributionWeight (T : ChartDistribution d r) : ChartDistribution d r where
  toLinearMap := T.toLinearMap.comp (testWeight W hW)
  stagewise K hK := by
    obtain ⟨N,C,hC,hb⟩ := T.stagewise K hK
    obtain ⟨D,hD,hd⟩ := stageWeightBound (r := r) W hW hK N
    refine ⟨N,C*D,mul_nonneg hC hD,?_⟩
    intro f
    exact (hb (stageWeight W hW f)).trans ((mul_le_mul_of_nonneg_left (hd f) hC).trans_eq (mul_assoc _ _ _).symm)

theorem reciprocal_distributionWeight (T : ChartDistribution d r) (hp : ∀ x, 0 < W x) :
    distributionWeight (fun x => (W x)⁻¹) (hW.inv (fun x => ne_of_gt (hp x))) (distributionWeight W hW T) = T := by
  cases T with
  | mk L h =>
    unfold distributionWeight
    congr 1
    apply LinearMap.ext; intro f
    change L (testWeight W hW (testWeight _ _ f)) = L f
    congr 1
    apply Subtype.ext; funext x
    change W x • ((W x)⁻¹ • f.val x) = _
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (hp x)),one_smul]

theorem weightedL2Distribution_readback (u : ChartL2 d r) (f : compactTests d r) :
    (distributionWeight W hW (l2Distribution d r u)).toLinearMap f =
      ∫ x, inner ℝ (u x) (W x • f.val x) :=
  l2Distribution_readback d r u (testWeight W hW f)
#print axioms stageWeightBound
#print axioms reciprocal_distributionWeight
#print axioms weightedL2Distribution_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
