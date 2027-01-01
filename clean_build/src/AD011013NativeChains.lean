import AD011013NativeLifts
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
open SC20Actual
variable {M : Type} [TopologicalSpace M] (A : NativeAtlasData M)
/-- Face/degeneracy closed actual native lift species. -/
def nativeSingular : (TopCat.toSSet.obj (TopCat.of M)).Subcomplex where
  obj m := {s | nativeSmooth A m s}
  map {m k} f := by
    intro s hs
    exact native_precompose A s _ (StdSimplex.map f.unop)
      (weightPush (fun i => f.unop i)) (weightPush _).contDiff
      (weightPush_onSimplex _) (TopCat.toSSetObjEquiv_naturality_apply f.unop s) hs

/-- Literal inclusion into the unnormalized continuous singular chains. -/
def nativeChainInclusion :
    ((nativeSingular A : SSet.{0}).chainComplex rationalCoeff) ⟶
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex rationalCoeff) :=
  SSet.chainComplexMap (nativeSingular A).ι rationalCoeff

theorem native_inclusion_boundary (p q : ℕ) :
    (nativeChainInclusion A).f p ≫
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex rationalCoeff).d p q =
    ((nativeSingular A : SSet.{0}).chainComplex rationalCoeff).d p q ≫
      (nativeChainInclusion A).f q := (nativeChainInclusion A).comm p q
#print axioms nativeSingular
#print axioms nativeChainInclusion
#print axioms native_inclusion_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
