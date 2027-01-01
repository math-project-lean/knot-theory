import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalLie
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open GG16 GG17 GG26 GG21Production GG21ActualRootReadout GG21PositiveAxisPoint GG21WithinPacket
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)

def cyclicAction : ZMod nu →+ Additive (V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor) where
  toFun k := Additive.ofMul (rho S hS hAb anchor k)
  map_zero' := by
    apply LinearIsometryEquiv.ext
    exact rho_zero S hS hAb anchor
  map_add' k l := by
    apply LinearIsometryEquiv.ext
    exact rho_add S hS hAb anchor k l

def unitRoot : V S hS hAb anchor := initialFrame S hS hAb anchor originalNativeUnitRoot
def Jroot (v : V S hS hAb anchor) : V S hS hAb anchor :=
  (-1/2:ℝ) • originalFibreBracket (Cartan S hS hAb anchor) v

theorem Jroot_initialFrame (a : AdjointModel) :
    Jroot S hS hAb anchor (initialFrame S hS hAb anchor a)=
      initialFrame S hS hAb anchor (originalNativeJroot a) := by
  rw [Jroot,Cartan,←initialFrame_bracket,originalNativeJroot_apply,map_smul]

theorem unitRoot_norm : ‖unitRoot S hS hAb anchor‖=1 := by
  rw [unitRoot,(initialFrame S hS hAb anchor).norm_map,originalNativeUnitRoot_norm]

theorem Jroot_unit_norm : ‖Jroot S hS hAb anchor (unitRoot S hS hAb anchor)‖=1 := by
  rw [unitRoot,Jroot_initialFrame,(initialFrame S hS hAb anchor).norm_map,originalNativeUnitRoot_Jnorm]

theorem unitRoot_J_orthogonal :
    inner ℝ (unitRoot S hS hAb anchor) (Jroot S hS hAb anchor (unitRoot S hS hAb anchor))=0 := by
  rw [unitRoot,Jroot_initialFrame,(initialFrame S hS hAb anchor).inner_map_map,originalNativeUnitRoot_Jorthogonal]

theorem lower_orientation :
    fibreVolume S hS hAb anchor (Cartan S hS hAb anchor) (unitRoot S hS hAb anchor)
      (Jroot S hS hAb anchor (unitRoot S hS hAb anchor)) = -1 := by
  rw [Cartan,unitRoot,Jroot_initialFrame,initialFrame_volume,originalNativeVolume_lower_order]

theorem rho_Jroot (k : ZMod nu) (v : V S hS hAb anchor) :
    rho S hS hAb anchor k (Jroot S hS hAb anchor v)=
      Jroot S hS hAb anchor (rho S hS hAb anchor k v) := by
  rw [Jroot,map_smul,rho_bracket,rho_Cartan]
  rfl

/-- Forward finite generator is inverse to the actual positive physical
root return. This definition reads that actual return, rather than choosing a
new phase or a primitive character. -/
def physicalEta : ℂ := actualPositiveLowerCoefficient S hS hAb anchor
  (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)

theorem forward_lower_inverse_physical_eta (c : ℂ) :
    rho S hS hAb anchor 1 (lower S hS hAb anchor c)=
      lower S hS hAb anchor ((physicalEta S hS hAb anchor)⁻¹*c) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  simp only [rho_readback,lower,LinearIsometryEquiv.symm_apply_apply,
    physicalEta,actualPositiveLowerCoefficient_eq,inv_inv,originalFiniteIsometry_generator]
  exact actual_generator_originalLowerRoot S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)) c
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.cyclicAction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.lower_orientation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.forward_lower_inverse_physical_eta
