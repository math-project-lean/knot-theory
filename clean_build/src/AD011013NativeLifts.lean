import AD011013Joint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
variable {M : Type} [TopologicalSpace M] (A : NativeAtlasData M)
/-- Actual local full-native lifts on ambient neighborhoods of every closed-simplex point.
The lift lands in the selected original full chart domain, including its axis. -/
def nativeSmooth (m : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj m) : Prop :=
  ∀ z : StdSimplex ℝ (Fin (m.unop.len + 1)),
    ∃ i : A.Chart, ∃ U : Set (Fin (m.unop.len + 1) → ℝ), IsOpen U ∧
      (fun j => z.weights j) ∈ U ∧
      ∃ F : (Fin (m.unop.len + 1) → ℝ) → NativeE A.dimension,
        ContDiffOn ℝ ∞ F U ∧ MapsTo F U (A.domain i) ∧
        ∀ w : StdSimplex ℝ (Fin (m.unop.len + 1)),
          (fun j => w.weights j) ∈ U →
          A.projection i (F (fun j => w.weights j)) =
            (TopCat.toSSetObjEquiv (TopCat.of M) m s) w

theorem native_precompose {m k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj m)
    (t : (TopCat.toSSet.obj (TopCat.of M)).obj k)
    (b : StdSimplex ℝ (Fin (k.unop.len + 1)) → StdSimplex ℝ (Fin (m.unop.len + 1)))
    (f : (Fin (k.unop.len + 1) → ℝ) → (Fin (m.unop.len + 1) → ℝ))
    (hf : ContDiff ℝ ∞ f)
    (hb : ∀ w, f (fun j => w.weights j) = fun j => (b w).weights j)
    (ht : ∀ w, (TopCat.toSSetObjEquiv (TopCat.of M) k t) w =
      (TopCat.toSSetObjEquiv (TopCat.of M) m s) (b w))
    (hs : nativeSmooth A m s) : nativeSmooth A k t := by
  intro z
  obtain ⟨i,U,hU,hz,F,hF,hFU,hFs⟩ := hs (b z)
  refine ⟨i,f ⁻¹' U,hU.preimage hf.continuous,?_,F ∘ f,?_,?_,?_⟩
  · change f (fun j => z.weights j) ∈ U
    rw [hb z]
    exact hz
  · exact hF.comp hf.contDiffOn (fun _ h => h)
  · exact hFU.comp (fun _ h => h)
  · intro w hw
    change f (fun j => w.weights j) ∈ U at hw
    change A.projection i (F (f (fun j => w.weights j))) = _
    rw [hb w] at hw ⊢
    rw [hFs (b w) hw,ht w]
#print axioms native_precompose
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
