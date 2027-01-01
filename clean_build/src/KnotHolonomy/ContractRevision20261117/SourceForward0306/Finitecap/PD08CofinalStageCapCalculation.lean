import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CofinalSignedCompactSystem
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] {n : ℕ} {F K : Set X} {o : ∀ p : X,supportH n ({p}:Set X)}
theorem SignedHullAt.restrict_eq_full (H : SignedHullAt n F o K) (z : supportH n F) (pos : positiveReadback n o z) :
    H.restrict = supportRestriction n (H.covers.trans H.small) z := by
  have eq : H.mu = supportRestriction n H.small z :=
    H.separates _ _ (fun p => (H.positive p).trans ((restricted_positiveReadback n o H.small pos) p).symm)
  exact (congrArg (supportRestriction n H.covers) eq).trans (supportRestriction_comp n H.small H.covers z)
theorem cap_actual_finite_stage {o : ∀ p : X,supportH 4 ({p}:Set X)} (H : SignedHullAt 4 F o K)
    (z : supportH 4 F) (pos : positiveReadback 4 o z) (c : (dualQ (supportPair K)).homology 2) :
    capH24 (supportPair K) c H.restrict = capH24 (supportPair K) c (supportRestriction 4 (H.covers.trans H.small) z) :=
  congrArg (capH24 (supportPair K) c) (H.restrict_eq_full z pos)
#print axioms SignedHullAt.restrict_eq_full
#print axioms cap_actual_finite_stage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
