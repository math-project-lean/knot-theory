import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CoreData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Data
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open GG16 GG17 GG26 GG21Production GG21ActualRootReadout GG21PositiveAxisPoint GG21WithinPacket
open GG21WithinGlobalReturn
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)

abbrev packet := withinPacket S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
def initialPoint := (packet S hS hAb anchor).physicalPath 0
abbrev V := Fiber S.bundle (initialPoint S hS hAb anchor)

def initialFrame : AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  actualInitialFrame S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)

/-- Finite action on the ONE actual original initial fibre. It is conjugated
by the constructed physical initial frame, not supplied as an equivalence. -/
def rho (k : ZMod nu) : V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  ((initialFrame S hS hAb anchor).symm.trans
    (originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) k)).trans
    (initialFrame S hS hAb anchor)

theorem rho_readback (k : ZMod nu) (v : V S hS hAb anchor) :
    (initialFrame S hS hAb anchor).symm (rho S hS hAb anchor k v)=
    originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) k
      ((initialFrame S hS hAb anchor).symm v) := by
  simp only [rho,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

theorem rho_zero (v : V S hS hAb anchor) : rho S hS hAb anchor 0 v=v := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [rho_readback,originalFiniteIsometry_zero]
  rfl

theorem rho_add (k l : ZMod nu) (v : V S hS hAb anchor) :
    rho S hS hAb anchor (k+l) v = rho S hS hAb anchor k (rho S hS hAb anchor l v) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [rho_readback,rho_readback,rho_readback,originalFiniteIsometry_add]

theorem rho_order (v : V S hS hAb anchor) : rho S hS hAb anchor (nu : ZMod nu) v=v := by
  rw [ZMod.natCast_self,rho_zero]

theorem rho_metric (k : ZMod nu) (v w : V S hS hAb anchor) :
    inner ℝ (rho S hS hAb anchor k v) (rho S hS hAb anchor k w)=inner ℝ v w :=
  (rho S hS hAb anchor k).inner_map_map v w

def Cartan : V S hS hAb anchor := initialFrame S hS hAb anchor originalNativeH
def lower (c : ℂ) : V S hS hAb anchor := initialFrame S hS hAb anchor (originalNativeLowerRoot c)

theorem rho_Cartan (k : ZMod nu) : rho S hS hAb anchor k (Cartan S hS hAb anchor)=Cartan S hS hAb anchor := by
  apply (initialFrame S hS hAb anchor).symm.injective
  simp only [rho_readback,Cartan,LinearIsometryEquiv.symm_apply_apply,originalFiniteIsometry_Cartan]

theorem rho_lower (k : ZMod nu) (c : ℂ) :
    rho S hS hAb anchor k (lower S hS hAb anchor c)=
      lower S hS hAb anchor ((lowerGeneratorCharacter omega)^k.val*c) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  simp only [rho_readback,lower,LinearIsometryEquiv.symm_apply_apply,originalFiniteIsometry_lower]

theorem rho_inverse_readback (v : V S hS hAb anchor) :
    (initialFrame S hS hAb anchor).symm ((rho S hS hAb anchor 1).symm v)=
      (originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) 1).symm
        ((initialFrame S hS hAb anchor).symm v) := by
  apply (originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply,←rho_readback,LinearIsometryEquiv.apply_symm_apply]

/-- The canonical-frame readback of the actual original positive physical
return. This is NOT defined as inverse finite action; equality is proved. -/
def physicalPositiveReturn (v : V S hS hAb anchor) : V S hS hAb anchor :=
  initialFrame S hS hAb anchor
    (normalizedGlobalPositiveReturn S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
      ((initialFrame S hS hAb anchor).symm v))

theorem physicalPositiveReturn_eq_inverse (v : V S hS hAb anchor) :
    physicalPositiveReturn S hS hAb anchor v=(rho S hS hAb anchor 1).symm v := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [physicalPositiveReturn,LinearIsometryEquiv.symm_apply_apply,rho_inverse_readback,
    normalizedGlobalPositiveReturn_eq_inverse,originalFiniteIsometry_generator]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.rho_add
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.rho_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.physicalPositiveReturn_eq_inverse
