import AD011013Joint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
open SC20Actual
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- Precomposition by a literal simplex map with smooth ambient weight extension.
This includes affine subdivision vertices; no closure assumption is an input. -/
theorem smooth_precompose {m k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m)
    (t : (TopCat.toSSet.obj (TopCat.of Y)).obj k)
    (b : StdSimplex ℝ (Fin (k.unop.len + 1)) → StdSimplex ℝ (Fin (m.unop.len + 1)))
    (A : (Fin (k.unop.len + 1) → ℝ) → (Fin (m.unop.len + 1) → ℝ))
    (hA : ContDiff ℝ ∞ A)
    (hb : ∀ w, A (fun i => w.weights i) = fun i => (b w).weights i)
    (ht : ∀ w, (TopCat.toSSetObjEquiv (TopCat.of Y) k t) w =
      (TopCat.toSSetObjEquiv (TopCat.of Y) m s) (b w))
    (hs : hasSmoothNeighborhood I m s) : hasSmoothNeighborhood I k t := by
  intro z
  obtain ⟨p,U,hU,hz,hsource,F,hF,hFs⟩ := hs (b z)
  refine ⟨p,A ⁻¹' U,hU.preimage hA.continuous,?_,?_,F ∘ A,?_,?_⟩
  · change A (fun i => z.weights i) ∈ U
    rw [hb z]
    exact hz
  · intro w hw
    rw [ht w]
    apply hsource (b w)
    change A (fun i => w.weights i) ∈ U at hw
    rwa [hb w] at hw
  · intro a ha
    exact (hF (A a) ha).comp a hA.contMDiff.contMDiffAt
  · intro w hw
    change A (fun i => w.weights i) ∈ U at hw
    change F (A (fun i => w.weights i)) = _
    rw [hb w] at hw ⊢
    rw [hFs (b w) hw, ht w]
#print axioms smooth_precompose
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
