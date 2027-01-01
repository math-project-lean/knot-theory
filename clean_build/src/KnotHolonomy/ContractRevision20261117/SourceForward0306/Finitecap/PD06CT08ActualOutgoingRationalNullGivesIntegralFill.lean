import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualSeifertIntegralInjectivity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalChainTwoSeams
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapAttachment
open PD06 DG01 DG01.RationalCap
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "F" => (sourceCapSurface x).core.carrier

/-- Actual native angular seam from Circle into the whole SAME original F. -/
def ct08_outgoing_seam_into_full (t : capAttachmentTimeOpen x d) : C(Circle,F) :=
  (singularSubspaceInclusion (outgoingParameterOpen x d : Set F)).comp
    (ct08OutgoingAttachingCircle x d G t)

/-- Zero IMAGE of the actual angular map in rational H1 implies a literal
integer fill in the original full F. This does not deduce rational nullity
from equality of rank or assume a nullity certificate on some other carrier. -/
theorem ct08_actual_outgoing_fill_from_rational_seam_null
    (t : capAttachmentTimeOpen x d)
    (null : HomologicalComplex.homologyMap (qPush (TopCat.ofHom (ct08_outgoing_seam_into_full x d G t))) 1 = 0)
    (b : Chain 1 Circle) (cycle : (integralSingularChains Circle).d 1 0 b = 0) :
    ∃ v : Chain 2 F, (integralSingularChains F).d 2 1 v =
      (integralSingularChainMap (ct08_outgoing_seam_into_full x d G t)).f 1 b := by
  let f := ct08_outgoing_seam_into_full x d G t
  let C := integralSingularChains Circle
  let D := integralSingularChains F
  let m := integralSingularChainMap f
  let S := C.sc 1
  let T := D.sc 1
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 1).map m
  let y : LinearMap.ker S.g.hom := ⟨b,by
    change C.d 1 ((ComplexShape.down ℕ).next 1) b = 0
    rw [ChainComplex.next_nat_succ 0]
    exact cycle⟩
  let z := moduleCycleMap φ y
  have e := moduleHomologyClass_map φ y
  change (HomologicalComplex.homologyMap m 1).hom (moduleHomologyClass S y) =
    moduleHomologyClass T z at e
  have J := ct08_actual_absolute_ZQ_natural f 1
  rw [null,Functor.map_zero,comp_zero] at J
  have j := ConcreteCategory.congr_hom J (moduleHomologyClass S y)
  change (ct08ActualAbsoluteZQ (X:=F) 1).hom
    ((HomologicalComplex.homologyMap m 1).hom (moduleHomologyClass S y)) = 0 at j
  rw [e] at j
  have zero : moduleHomologyClass T z = 0 := (ct08_actual_Seifert_integral_to_rational_H1_injective x)
    (j.trans (map_zero _).symm)
  obtain ⟨v,hv⟩ := (moduleHomologyClass_eq_zero_iff T z).mp zero
  have E : ∃ v : D.X ((ComplexShape.down ℕ).prev 1),
      D.d ((ComplexShape.down ℕ).prev 1) 1 v = m.f 1 b := ⟨v,hv⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at E
  exact E

#print axioms ct08_actual_outgoing_fill_from_rational_seam_null
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
