import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG18 Geometry.GG19 Geometry.GG20
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczEquiv IntegralHurewiczBackward
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (D : GG20Data x d S anchor)

def actualEndAbelianLinking (side : Bool)
    (b : ExteriorOpen (ASDGeometry.endKnot (K := d.representative) side)) : AbelianLoopModuleZ b ≃+ ℤ :=
  (actualExteriorHurewicz _ b).toAddEquiv.trans (D.exterior_integer side)

theorem actualEndAbelianLinking_positive (side : Bool)
    (b : ExteriorOpen (ASDGeometry.endKnot (K := d.representative) side)) :
    actualEndAbelianLinking x d S anchor D side b
      ((actualExteriorHurewicz _ b).symm (originalExteriorPositiveMeridianClass _ anchor))=1 := by
  change D.exterior_integer side ((actualExteriorHurewicz _ b)
    ((actualExteriorHurewicz _ b).symm _))=1
  rw [LinearEquiv.apply_symm_apply]
  exact D.exterior_positive side

theorem actualEndAbelianLinking_loop (side : Bool)
    (b : ExteriorOpen (ASDGeometry.endKnot (K := d.representative) side)) (γ : Path b b) :
    actualEndAbelianLinking x d S anchor D side b
      (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) =
      D.exterior_integer side (loopClassZ γ) := by
  change D.exterior_integer side ((actualExteriorHurewicz _ b)
    (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)))) = _
  have he := degreeOneHurewiczZ_loop b γ
  exact congrArg (D.exterior_integer side) he

theorem actualEndAbelianLinking_same_positive_coordinate (side : Bool)
    (b : ExteriorOpen (ASDGeometry.endKnot (K := d.representative) side)) :
    actualEndAbelianLinking x d S anchor D side b=
      actualExteriorAbelianInteger _ anchor (D.boundary side) b := by
  unfold actualEndAbelianLinking actualExteriorAbelianInteger
  rw [D.exterior_integer_actual side]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21.actualEndAbelianLinking
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21.actualEndAbelianLinking_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21.actualEndAbelianLinking_loop
