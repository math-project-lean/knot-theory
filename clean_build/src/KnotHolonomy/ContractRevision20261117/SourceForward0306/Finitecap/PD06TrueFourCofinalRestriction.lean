import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06FiniteCommonRefinement
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 PD04
variable {X : Type} [TopologicalSpace X] [T2Space X]
variable (a : X → OpenPartialHomeomorph X (V 4)) (ac : ∀ p,p ∈ (a p).source)
structure FourHull where
  ι : Type
  [dec : DecidableEq ι]
  piece : ι → Set X
  compact : ∀ i,IsCompact (piece i)
  star : FourFiniteGeometry a piece
  chosen : Finset ι
namespace FourHull
variable {a}
def carrier (C : FourHull a) : Set X := ⋃ i ∈ C.chosen,C.piece i
theorem signed (C : FourHull a) :
    allPointRestrictionInjective 4 C.carrier ∧
    ∃! z : supportH 4 C.carrier,positiveReadback 4 (trueFourPointOrientation a ac) z := by
  letI := C.dec
  exact (originalFourPhysicalFinitePositive a ac C.piece C.compact C.star C.chosen).2
def fundamental (C : FourHull a) := Classical.choose (C.signed ac).2
theorem fundamental_positive (C : FourHull a) : positiveReadback 4 (trueFourPointOrientation a ac) (C.fundamental ac) :=
  (Classical.choose_spec (C.signed ac).2).1
def onSubset (C : FourHull a) {K : Set X} (h : K ⊆ C.carrier) := supportRestriction 4 h (C.fundamental ac)
theorem onSubset_positive (C : FourHull a) {K : Set X} (h : K ⊆ C.carrier) :
    positiveReadback 4 (trueFourPointOrientation a ac) (C.onSubset ac h) :=
  restricted_positiveReadback 4 _ h (C.fundamental_positive ac)
/-- Genuine finite MV gluing supplies all three classes; only geometric incidences, never homological placeholders. -/
theorem independent (C D E : FourHull a) {K : Set X} (k : K ⊆ E.carrier) (c : E.carrier ⊆ C.carrier) (d : E.carrier ⊆ D.carrier) :
    C.onSubset ac (k.trans c) = D.onSubset ac (k.trans d) :=
  common_restriction 4 _ k c d (C.fundamental_positive ac) (D.fundamental_positive ac) (E.signed ac).1
theorem restrict_onSubset (C : FourHull a) {K L : Set X} (c : K ⊆ C.carrier) (h : L ⊆ K) :
    supportRestriction 4 h (C.onSubset ac c) = C.onSubset ac (h.trans c) :=
  supportRestriction_comp 4 c h _
#print axioms independent
#print axioms onSubset_positive
#print axioms restrict_onSubset
end FourHull
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
