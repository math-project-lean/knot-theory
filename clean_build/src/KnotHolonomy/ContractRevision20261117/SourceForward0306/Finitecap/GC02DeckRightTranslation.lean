import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02DeckPullbackInvariant
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped BigOperators ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {G E H M : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
 [IsManifold I ∞ M] [MulAction G M]
theorem deckAverage_invariant (h : ∀ a : G, ContMDiff I I ∞ (fun p : M => a • p))
    (g : FibreTensor (M := M) I) (a : G) (q : M) (u v : TangentSpace I q) :
    deckAverage I G g (a • q) (deckTangent I a q u) (deckTangent I a q v) =
    deckAverage I G g q u v := by
  rw [deckAverage,finitePullbackAverage_apply,deckAverage,finitePullbackAverage_apply]
  congr 1
  let eval : M → E → E → ℝ := fun p u v => g p u v
  let f : G → ℝ := fun b => eval (b • q) (deckTangent I b q u) (deckTangent I b q v)
  calc
    _ = ∑ b : G, f (b*a) := by
      apply Finset.sum_congr rfl
      intro b _
      change eval (b • (a • q)) (deckTangent I b (a • q) (deckTangent I a q u))
        (deckTangent I b (a • q) (deckTangent I a q v)) =
        eval ((b*a) • q) (deckTangent I (b*a) q u) (deckTangent I (b*a) q v)
      have x := deckTangent_mul I h b a q u
      have y := deckTangent_mul I h b a q v
      exact congr (congr (congrArg eval (mul_smul b a q).symm) x) y
    _ = ∑ b : G, f b := Equiv.sum_comp (Equiv.mulRight a) f
#print axioms deckAverage_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
