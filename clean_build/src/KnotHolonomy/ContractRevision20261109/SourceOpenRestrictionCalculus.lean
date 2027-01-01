import KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedCompatibility

/-! Small kernel terms for the chain rule on an actual open submanifold.
The finite-dimensional inverse is proved from its open immersion. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [IsManifold I ∞ M]

theorem open_restrict_derivative (U : TopologicalSpace.Opens M)
    (f : M → N) (g : U → N) (he : ∀ y, g y = f y.val)
    (y : U) (hf : MDifferentiableAt I J f y.val) (u : TangentSpace I y) :
    mfderiv I J g y u = mfderiv I J f y.val
      (mfderiv I I (Subtype.val : U → M) y u) := by
  have hfun : g = f ∘ Subtype.val := funext he
  have hfirst := congrArg (fun a : U → N => mfderiv I J a y u) hfun
  exact hfirst.trans (congrArg (fun L => L u) (mfderiv_comp y hf
    ((contMDiff_subtype_val (I := I) (n := ∞) y).mdifferentiableAt (by simp))))

theorem open_inclusion_derivative_bijective [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens M) (y : U) :
    Bijective (mfderiv I I (Subtype.val : U → M) y) := by
  have hi := (Manifold.IsSmoothEmbedding.of_opens (I := I) (n := ∞) U).isImmersion.mfderiv_injective
    (by simp) y
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem open_restrict_derivative_injective [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens M) (f : M → N) (g : U → N)
    (he : ∀ y, g y = f y.val) (y : U) (hf : MDifferentiableAt I J f y.val)
    (hg : Injective (mfderiv I J g y)) : Injective (mfderiv I J f y.val) := by
  intro u v huv
  obtain ⟨a,ha⟩ := (open_inclusion_derivative_bijective I U y).2 u
  obtain ⟨b,hb⟩ := (open_inclusion_derivative_bijective I U y).2 v
  have hda := open_restrict_derivative I J U f g he y hf a
  have hdb := open_restrict_derivative I J U f g he y hf b
  have hab : a = b := hg
    (hda.trans ((congrArg (mfderiv I J f y.val) ha).trans
      (huv.trans ((congrArg (mfderiv I J f y.val) hb).symm.trans hdb.symm))))
  exact ha.symm.trans ((congrArg (mfderiv I I (Subtype.val : U → M) y) hab).trans hb)

#print axioms open_restrict_derivative
#print axioms open_restrict_derivative_injective
end KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
