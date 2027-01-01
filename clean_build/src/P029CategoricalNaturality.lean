import P029CategoricalBridge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Categorical
open SC01 P022Homological
variable {K L : CochainComplex (ModuleCat.{0} ℂ) ℕ}

theorem map_chain (φ : K ⟶ L) (q : ℕ) :
    (differential L q).comp (φ.f q).hom =
      (φ.f (q+1)).hom.comp (differential K q) :=
  ModuleCat.hom_ext_iff.mp (φ.comm q (q+1))

def quotientMap (φ : K ⟶ L) (q : ℕ) :
    Cohomology (differential K) (differential_sq K) q →ₗ[ℂ]
      Cohomology (differential L) (differential_sq L) q :=
  inducedCohomologyMap (differential K) (differential L)
    (differential_sq K) (differential_sq L) (fun q => (φ.f q).hom) (map_chain φ) q

/-- Naturality of the literal SC01 quotient-to-categorical-homology bridge. -/
theorem cohomologyEquiv_natural (φ : K ⟶ L) (q : ℕ)
    (a : Cohomology (differential K) (differential_sq K) q) :
    cohomologyEquiv L q (quotientMap φ q a) =
      (HomologicalComplex.homologyMap φ q).hom (cohomologyEquiv K q a) := by
  refine Quotient.inductionOn' a ?_
  intro z
  exact (cohomologyEquiv_mk L q ((φ.f q).hom z.val) (cochainCycleMap φ q z).property).trans
    ((cochainClass_natural φ q z.val z.property).symm.trans
      (congrArg (HomologicalComplex.homologyMap φ q).hom
        (cohomologyEquiv_mk K q z.val z.property).symm))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Categorical
