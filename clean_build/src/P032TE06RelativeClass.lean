import TE06OriginalPunctureQuotientCriterion
import P032TE06CycleAlgebra
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsolutePointNormalization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW DG01 DG01.RationalCap CurrentCoefficients
open KnotHolonomy.Topology.SingularLoopClass

def originalPunctureClosedChain (X : TopCat.{0}) (x : X) (r : ℕ)
    (a : (chainComplexQ X).X (r+1))
    (ha : originalPunctureRelativeCycle X x r a) :
    ((originalPunctureRelative X x).sc (r+1)).g.hom.ker := by
  refine ⟨(originalPunctureProjection X x).f (r+1) a, ?_⟩
  change (originalPunctureRelative X x).d (r+1)
    ((ComplexShape.down ℕ).next (r+1)) _ = 0
  rw [ChainComplex.next_nat_succ]
  exact (originalPunctureRelativeCycle_iff X x r a).mp ha

def originalPunctureClass (X : TopCat.{0}) (x : X) (r : ℕ)
    (a : (chainComplexQ X).X (r+1))
    (ha : originalPunctureRelativeCycle X x r a) :
    (originalPunctureRelative X x).homology (r+1) :=
  P032CycleAlgebra.closedClass _ (originalPunctureClosedChain X x r a ha)

private theorem incomingBoundaryIndex (C : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (i k j : ℕ) (h : i=k) (w : C.X j) :
    (∃ z : C.X i, C.d i j z = w) ↔ (∃ z : C.X k, C.d k j z = w) := by
  subst k
  rfl

/-- The geometric representative relation is exactly equality in the true
point-complement relative homology, with an actual incoming chain witness. -/
theorem originalPunctureClass_eq_iff (X : TopCat.{0}) (x : X) (r : ℕ)
    (a b : (chainComplexQ X).X (r+1))
    (ha : originalPunctureRelativeCycle X x r a)
    (hb : originalPunctureRelativeCycle X x r b) :
    originalPunctureClass X x r a ha = originalPunctureClass X x r b hb ↔
      originalPunctureRelativeCongruent X x (r+1) a b := by
  let Q := originalPunctureRelative X x
  let π := originalPunctureProjection X x
  have eq := P032CycleAlgebra.closedClass_eq_iff (Q.sc (r+1))
    (originalPunctureClosedChain X x r a ha) (originalPunctureClosedChain X x r b hb)
  have cast := incomingBoundaryIndex Q ((ComplexShape.down ℕ).prev (r+1))
    (r+1+1) (r+1) (ChainComplex.prev ℕ (r+1))
    (π.f (r+1) a - π.f (r+1) b)
  change (_ ↔ ∃ z : Q.X ((ComplexShape.down ℕ).prev (r+1)),
    Q.d ((ComplexShape.down ℕ).prev (r+1)) (r+1) z = π.f (r+1) a-π.f (r+1) b) at eq
  rw [originalPunctureRelativeCongruent_iff]
  exact eq.trans (cast.trans (by
    constructor <;> rintro ⟨z,hz⟩ <;> exact ⟨z,hz.symm⟩))

/-- The fixed singular-pair model and the actual categorical cokernel coincide
through the existing quotient comparison, rather than by replacing either model. -/
def originalPuncturePairComparison (X : TopCat.{0}) (x : X) :
    (qSubsetPair (puncture X x)).chainComplex coeff ≅ originalPunctureRelative X x :=
  pairChainQuotient (qSubsetPair (puncture X x)) coeff

theorem originalPuncturePairComparison_projection (X : TopCat.{0}) (x : X) :
    (qSubsetPair (puncture X x)).chainComplexπ coeff ≫
      (originalPuncturePairComparison X x).hom = originalPunctureProjection X x :=
  pairChainQuotient_π (qSubsetPair (puncture X x)) coeff

theorem originalAbsoluteRestriction_projection (X : TopCat.{0}) (r : ℕ) (K : Set X) :
    PD06.absoluteRestriction X r K =
      HomologicalComplex.homologyMap ((qSubsetPair Kᶜ).chainComplexπ coeff) r := by
  unfold PD06.absoluteRestriction
  rw [PD06.absoluteToUnivSupport_is_projection]
  change HomologicalComplex.homologyMap ((qSubsetPair (univ : Set X)ᶜ).chainComplexπ coeff) r ≫
    HomologicalComplex.homologyMap (PD05.supportRestrictChain (subset_univ K)) r = _
  rw [← HomologicalComplex.homologyMap_comp, PD05.restrictionProjection]

theorem originalAbsoluteRestriction_to_puncture (X : TopCat.{0}) (x : X) (r : ℕ) :
    PD06.absoluteRestriction X r {x} ≫
      HomologicalComplex.homologyMap (originalPuncturePairComparison X x).hom r =
        HomologicalComplex.homologyMap (originalPunctureProjection X x) r := by
  rw [originalAbsoluteRestriction_projection, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap f r)
    (originalPuncturePairComparison_projection X x)

#print axioms originalPunctureClass_eq_iff
#print axioms originalAbsoluteRestriction_to_puncture
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
