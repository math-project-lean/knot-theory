import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalFourPhysicalFiniteReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X : Type} [TopologicalSpace X] (n : ℕ) (o : ∀ p : X,supportH n ({p}:Set X))
/-- C and D may be unrelated; uniqueness is needed on the *finite refinement*, never on the arbitrary target. -/
theorem common_restriction {K C D E : Set X} (k : K ⊆ E) (c : E ⊆ C) (d : E ⊆ D)
    {u : supportH n C} {v : supportH n D} (hu : positiveReadback n o u) (hv : positiveReadback n o v)
    (sep : allPointRestrictionInjective n E) :
    supportRestriction n (k.trans c) u = supportRestriction n (k.trans d) v := by
  have eq := sep (supportRestriction n c u) (supportRestriction n d v) (fun p =>
    (restricted_positiveReadback n o c hu p).trans (restricted_positiveReadback n o d hv p).symm)
  rw [←supportRestriction_comp n c k,←supportRestriction_comp n d k,eq]
#print axioms common_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
