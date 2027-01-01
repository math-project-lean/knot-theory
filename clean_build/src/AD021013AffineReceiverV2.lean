import AD011013ContinuousAffineV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
variable {Y : Type} [TopologicalSpace Y]
def affineSingular {m k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m)
    (v : Fin (k.unop.len + 1) → StdSimplex ℝ (Fin (m.unop.len + 1))) :
    (TopCat.toSSet.obj (TopCat.of Y)).obj k :=
  (TopCat.toSSetObjEquiv (TopCat.of Y) k).symm
    ((TopCat.toSSetObjEquiv (TopCat.of Y) m s).comp
      ⟨affineSimplex v,affineSimplex_continuous v⟩)

theorem affineSingular_apply {m k : SimplexCategoryᵒᵖ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj m)
    (v : Fin (k.unop.len + 1) → StdSimplex ℝ (Fin (m.unop.len + 1)))
    (w : StdSimplex ℝ (Fin (k.unop.len + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of Y) k (affineSingular s v)) w =
      (TopCat.toSSetObjEquiv (TopCat.of Y) m s) (affineSimplex v w) := by
  simp only [affineSingular,Equiv.apply_symm_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

/-- Actual admissible simplex for every affine subdivision piece, not an assumed closure field. -/
def nativeAffineSingular (A : NativeAtlasData Y) {m k : SimplexCategoryᵒᵖ}
    (s : (nativeSingular A).obj m)
    (v : Fin (k.unop.len + 1) → StdSimplex ℝ (Fin (m.unop.len + 1))) :
    (nativeSingular A).obj k :=
  ⟨affineSingular s.val v,native_affine_vertices A s.val _ v (affineSingular_apply s.val v) s.property⟩

theorem nativeAffineSingular_inclusion (A : NativeAtlasData Y)
    {m k : SimplexCategoryᵒᵖ} (s : (nativeSingular A).obj m)
    (v : Fin (k.unop.len + 1) → StdSimplex ℝ (Fin (m.unop.len + 1))) :
    (nativeSingular A).ι.app k (nativeAffineSingular A s v) = affineSingular s.val v := rfl
#print axioms affineSingular
#print axioms affineSingular_apply
#print axioms nativeAffineSingular
#print axioms nativeAffineSingular_inclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
