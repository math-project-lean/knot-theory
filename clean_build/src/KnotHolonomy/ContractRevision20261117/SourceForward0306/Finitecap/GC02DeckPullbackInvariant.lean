import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02FinitePullbackAverage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02CollarTensorBlend
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped BigOperators ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {G E H M : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
 [IsManifold I ∞ M] [MulAction G M]

def deckTangent (a : G) (q : M) := mfderiv I I (fun p : M => a • p) q

theorem deckTangent_mul (h : ∀ a : G, ContMDiff I I ∞ (fun p : M => a • p))
    (a b : G) (q : M) (u : TangentSpace I q) :
    deckTangent I a (b • q) (deckTangent I b q u) = deckTangent I (a*b) q u := by
  have ma := ((h a).mdifferentiable (by simp)) (b • q)
  have mb := ((h b).mdifferentiable (by simp)) q
  have t := mfderiv_comp q ma mb
  have hf : (fun p : M => a • p) ∘ (fun p => b • p) = fun p : M => (a*b) • p :=
    funext fun p => (mul_smul a b p).symm
  let ev : (M → M) → E := fun f => mfderiv I I f q u
  have j := congrArg ev hf
  have k : (deckTangent I a (b • q) (deckTangent I b q u) : E) =
      ev ((fun p : M => a • p) ∘ (fun p : M => b • p)) :=
    congrArg (fun T => T u) t.symm
  exact k.trans j

theorem deckTangent_one (q : M) (v : TangentSpace I q) : (deckTangent I (1:G) q v : E) = v := by
  have eq : (fun p : M => (1:G) • p) = id := funext fun p => one_smul G p
  let ev : (M → M) → E := fun f => mfderiv I I f q v
  have j := congrArg ev eq
  have k : ev id = v := by simp [ev]; rfl
  exact j.trans k


theorem deckTangent_injective (h : ∀ a : G, ContMDiff I I ∞ (fun p : M => a • p))
    (a : G) (q : M) : Function.Injective (deckTangent I a q) := by
  intro u v e
  have ec := congrArg (deckTangent I a⁻¹ (a • q)) e
  have hu (w : TangentSpace I q) : (deckTangent I a⁻¹ (a • q) (deckTangent I a q w) : E) = w :=
    (deckTangent_mul I h a⁻¹ a q w).trans
      ((congrArg (fun b : G => (deckTangent I b q w : E)) (inv_mul_cancel a)).trans
        (deckTangent_one I q w))
  exact (hu u).symm.trans (ec.trans (hu v))


def deckAverage (G : Type*) [Group G] [Fintype G] [MulAction G M]
    (g : FibreTensor (M := M) I) (q : M) :=
  finitePullbackAverage (fun a : G => deckTangent I a q) (fun a => g (a • q))

theorem deckAverage_positive (h : ∀ a : G, ContMDiff I I ∞ (fun p : M => a • p))
    (g : FibreTensor (M := M) I) (hp : ∀ p v, v ≠ 0 → 0 < g p v v)
    (q : M) (u : TangentSpace I q) (hu : u ≠ 0) : 0 < deckAverage I G g q u u :=
  finitePullbackAverage_pos _ _ (fun a => deckTangent_injective I h a q)
    (fun a => hp (a • q)) u hu

#print axioms deckTangent_mul
#print axioms deckAverage_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
