import AD021013AffineReceiverV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
open SC20Actual AD01Reentry1013
/-- The l-th subdivision vertex is the actual barycenter of σ(0),...,σ(l). -/
def baryVertices {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) (l : Fin (k+1)) :
    StdSimplex ℝ (Fin (k+1)) :=
  StdSimplex.subBarycenter ((Finset.Iic l).image σ)
    ⟨σ l,Finset.mem_image.mpr ⟨l,by simp,rfl⟩⟩

variable {Y : Type} [TopologicalSpace Y]
def barySingular {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋k⦌))
    (σ : Equiv.Perm (Fin (k+1))) := affineSingular s (baryVertices σ)

theorem native_barycentric_membership (A : NativeAtlasData Y) {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋k⦌))
    (hs : nativeSmooth A (Opposite.op ⦋k⦌) s) (σ : Equiv.Perm (Fin (k+1))) :
    nativeSmooth A (Opposite.op ⦋k⦌) (barySingular s σ) :=
  native_affine_vertices A s _ (baryVertices σ) (affineSingular_apply s _) hs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H Y]
theorem smooth_barycentric_membership {k : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋k⦌))
    (hs : hasSmoothNeighborhood I (Opposite.op ⦋k⦌) s) (σ : Equiv.Perm (Fin (k+1))) :
    hasSmoothNeighborhood I (Opposite.op ⦋k⦌) (barySingular s σ) :=
  smooth_affine_vertices I s _ (baryVertices σ) (affineSingular_apply s _) hs
#print axioms baryVertices
#print axioms native_barycentric_membership
#print axioms smooth_barycentric_membership
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1014
