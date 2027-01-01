import AD021015OriginalGate
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual AD01Reentry1013
/-- Original continuous affine vertex map equals the actual admitted affine map,
including unequal source/target dimensions used by the original prismModel. -/
theorem original_affine_eq {a b : ℕ} (v : Fin a → StdSimplex ℝ (Fin b))
    (w : StdSimplex ℝ (Fin a)) : StdSimplex.continuousAffineMapMk v w = affineSimplex v w := by
  apply StdSimplex.ext
  change (sConvexComb (StdSimplex.map v w)).weights = ∑ i, w.weights i • (v i).weights
  rw [StdSimplex.weights_sConvexComb,StdSimplex.weights_map]
  rw [Finsupp.sum_mapDomain_index]
  · exact Finsupp.sum_fintype _ _ (by intro i; simp)
  · intro x
    exact zero_smul ℝ x.weights
  · intro x a b
    exact add_smul a b x.weights

variable {Y : Type} [TopologicalSpace Y]
def originalAffineSingular {m k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋m⦌))
    (v : Fin (k+1) → StdSimplex ℝ (Fin (m+1))) :=
  (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋k⦌)).symm
    ((TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋m⦌) s).comp (StdSimplex.continuousAffineMapMk v))

theorem originalAffineSingular_eq {m k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋m⦌))
    (v : Fin (k+1) → StdSimplex ℝ (Fin (m+1))) :
    originalAffineSingular s v = affineSingular s v := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋k⦌)).injective
  ext w
  simp only [originalAffineSingular,affineSingular,Equiv.apply_symm_apply,
    ContinuousMap.comp_apply,ContinuousMap.coe_mk,original_affine_eq]
#print axioms original_affine_eq
#print axioms originalAffineSingular_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
