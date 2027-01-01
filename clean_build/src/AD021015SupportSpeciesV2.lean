import AD021015AffineFactorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Convexity
open scoped Topology Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y]
/-- Actual geometric support: the entire continuous simplex is inside B. -/
def insideSubcomplex (B : Set Y) : (Singular (Y:=Y)).Subcomplex where
  obj m := {s | ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) m s) z ∈ B}
  map {m k} f := by
    intro s hs z
    exact (congrArg (fun y => y ∈ B)
      (TopCat.toSSetObjEquiv_naturality_apply f.unop s z)).mpr (hs _)

def supported (K : (Singular (Y:=Y)).Subcomplex) (B : Set Y) := K ⊓ insideSubcomplex B

theorem supported_affine_closed (K : (Singular (Y:=Y)).Subcomplex)
    (hK : AffineClosed K) (B : Set Y) : AffineClosed (supported K B) := by
  intro m k s hs v
  refine ⟨hK s hs.1 v,?_⟩
  intro w
  simp only [originalAffineSingular,Equiv.apply_symm_apply,ContinuousMap.comp_apply]
  exact hs.2 _

def supportForget (K : (Singular (Y:=Y)).Subcomplex) (B : Set Y) :
    (supported K B).toSSet ⟶ K.toSSet := SSet.Subcomplex.homOfLE inf_le_left

theorem supportForget_inclusion (K : (Singular (Y:=Y)).Subcomplex) (B : Set Y) :
    supportForget K B ≫ K.ι = (supported K B).ι := by
  ext m s
  rfl
#print axioms supported_affine_closed
#print axioms supportForget_inclusion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
