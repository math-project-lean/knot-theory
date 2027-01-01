import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedLocalProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsolutePointNormalization
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
abbrev originalIntProjection (A : Set X) := cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))
abbrev IntTwoCycle (X : Type) [TopologicalSpace X] := LinearMap.ker ((integralSingularChains X).sc 2).g.hom
abbrev RelativeIntTwoCycle (A : Set X) := LinearMap.ker ((integralRelativeChains A).sc 2).g.hom

def projectedIntTwoCycle (A : Set X) (c : IntTwoCycle X) : RelativeIntTwoCycle A :=
  moduleCycleMap ((HomologicalComplex.shortComplexFunctor _ _ 2).map (originalIntProjection A)) c

abbrev projectedIntTwoClass (A : Set X) (c : IntTwoCycle X) : integralRelativeHomology 2 A :=
  moduleHomologyClass ((integralRelativeChains A).sc 2) (projectedIntTwoCycle A c)

theorem nonnegIntTwoCycle_value (A : Set X) (c : IntTwoCycle X) :
    (projectedIntTwoCycle A c).val = ((originalIntProjection A).f 2).hom c.val := rfl

theorem integral_support_restrict_projected (K L : Set X) (h : L ⊆ K) (c : IntTwoCycle X) :
    integralSupportRestriction 2 h (projectedIntTwoClass Kᶜ c) = projectedIntTwoClass Lᶜ c := by
  let f : C(X,X) := ContinuousMap.id X
  let hh : MapsTo f Kᶜ Lᶜ := fun _ ha hl => ha (h hl)
  let T := integralRelativeChainMap f hh
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map T
  change (ShortComplex.homologyMap φ).hom (projectedIntTwoClass Kᶜ c) = _
  rw [moduleHomologyClass_map]
  apply congrArg (moduleHomologyClass ((integralRelativeChains Lᶜ).sc 2))
  apply Subtype.ext
  change (T.f 2).hom (((originalIntProjection Kᶜ).f 2).hom c.val) =
    ((originalIntProjection Lᶜ).f 2).hom c.val
  calc
    _ = ((originalIntProjection Lᶜ).f 2).hom ((integralSingularChainMap f).f 2 c.val) := by
      exact chainCokernelMap_π (integralSingularChainMap (singularSubspaceInclusion Kᶜ))
        (integralSingularChainMap (singularSubspaceInclusion Lᶜ))
        (integralSingularChainMap (singularPairRestriction f hh)) (integralSingularChainMap f) (by
          rw [← integralSingularChainMap_comp,← integralSingularChainMap_comp]
          rfl) 2
        (show (integralSingularChains X).X 2 from c.val)
    _ = _ := by
      rw [show integralSingularChainMap f = 𝟙 _ from integralSingularChainMap_id]
      rfl

/-- Actual integral cycle viewed in the same native rational absolute group.
Denominator is empty at the left and the actual point complement below. -/
def rationalAbsoluteOfIntTwoCycle (c : IntTwoCycle X) : AbsoluteH X 2 :=
  (absoluteToUnivSupport X 2).inv.hom
    ((integerToRationalRelativeH ((univ : Set X)ᶜ) 2).hom
      (projectedIntTwoClass ((univ : Set X)ᶜ) c))

theorem rationalAbsoluteOfIntTwoCycle_point (c : IntTwoCycle X) (p : X) :
    (absoluteRestriction X 2 {p}).hom (rationalAbsoluteOfIntTwoCycle c) =
      (integerToRationalRelativeH ({p}ᶜ) 2).hom (projectedIntTwoClass ({p}ᶜ) c) := by
  let A := (absoluteToUnivSupport X 2).toLinearEquiv
  let y := projectedIntTwoClass ((univ : Set X)ᶜ) c
  let z := (integerToRationalRelativeH ((univ : Set X)ᶜ) 2).hom y
  change supportRestriction 2 (subset_univ ({p} : Set X)) (A (A.symm z)) = _
  rw [A.apply_symm_apply]
  exact (physicalRestriction_QZ 2 (subset_univ ({p} : Set X)) y).trans
    (congrArg (integerToRationalRelativeH ({p}ᶜ) 2).hom (integral_support_restrict_projected _ _ _ c))
#print axioms integral_support_restrict_projected
#print axioms rationalAbsoluteOfIntTwoCycle_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
