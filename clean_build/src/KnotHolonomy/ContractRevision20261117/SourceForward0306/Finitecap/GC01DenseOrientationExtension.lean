import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LocalOrientationSign
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Positivity extends across a dense exceptional set only when the ACTUAL
continuous function remains nonzero. No derivative of the branched projection
on its axis is assumed or needed by this lemma. -/
theorem positive_on_closure_of_continuous_nonzero {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (D : Set X)
    (hpos : ∀ x ∈ D, 0 < f x) (x : X) (hx : x ∈ closure D) (hne : f x ≠ 0) :
    0 < f x := by
  have hclosed : IsClosed {y : X | 0 ≤ f y} := isClosed_le continuous_const hf
  have hsub : closure D ⊆ {y : X | 0 ≤ f y} :=
    closure_minimal (fun y hy => (hpos y hy).le) hclosed
  have hnonneg : 0 ≤ f x := hsub hx
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Local-domain version for actual chart transitions. Density, continuity
and nonvanishing remain explicit matching obligations; none is granted to an
unidentified cap or replacement source. -/
theorem positive_on_chart_domain_of_dense_nonzero {X : Type*} [TopologicalSpace X]
    (U : Set X) (f : X → ℝ) (hf : ContinuousOn f U) (D : Set U)
    (hD : Dense D) (hpos : ∀ x ∈ D, 0 < f x.val)
    (hne : ∀ x ∈ U, f x ≠ 0) (x : X) (hx : x ∈ U) : 0 < f x := by
  have hc : Continuous (fun y : U => f y.val) := continuousOn_iff_continuous_restrict.mp hf
  exact positive_on_closure_of_continuous_nonzero (fun y : U => f y.val) hc D hpos
    ⟨x,hx⟩ (hD ⟨x,hx⟩) (hne x hx)

#print axioms positive_on_closure_of_continuous_nonzero
#print axioms positive_on_chart_domain_of_dense_nonzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
