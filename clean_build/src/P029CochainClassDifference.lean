import P029CategoricalBridge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 P022Homological

/-- The original categorical cochain class ignores an actual displayed
coboundary, proved through the unchanged SC01 kernel/range quotient. -/
theorem cochainClass_eq_of_difference
    (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) (q : ℕ)
    (a b : K.X (q+1))
    (ha : (K.d (q+1) ((q+1)+1)).hom a = 0)
    (hb : (K.d (q+1) ((q+1)+1)).hom b = 0)
    (c : K.X q) (h : a-b = (K.d q (q+1)).hom c) :
    cochainClass K (q+1) a ha = cochainClass K (q+1) b hb := by
  have hq :
      (Boundaries (P029Categorical.differential K)
        (P029Categorical.differential_sq K) (q+1)).mkQ
          (⟨a,ha⟩ : Cycles (P029Categorical.differential K) (q+1)) =
      (Boundaries (P029Categorical.differential K)
        (P029Categorical.differential_sq K) (q+1)).mkQ
          (⟨b,hb⟩ : Cycles (P029Categorical.differential K) (q+1)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨c, ?_⟩
    apply Subtype.ext
    exact h.symm
  exact (P029Categorical.cohomologyEquiv_mk K (q+1) a ha).symm.trans
    ((congrArg (P029Categorical.cohomologyEquiv K (q+1)) hq).trans
      (P029Categorical.cohomologyEquiv_mk K (q+1) b hb))


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
