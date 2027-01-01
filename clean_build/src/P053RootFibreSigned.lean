import P053RootFibre

/-! The original fixed fibre root projection is a contraction and
commutes with the literal GG26 finite signed action. No statement about
an arbitrary boundary bundle chart is made in this fibre-only file. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RootFibre
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open P037OriginalFlat P046RD02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
local notation "F0" => InitialFibre x d S hS hAb anchor
local notation "P" => originalRootFibre x d S hS hAb anchor
local notation "e" => originalColour x d S hS hAb anchor
local notation "H" => Cartan S hS hAb anchor

theorem originalRootFibre_norm_le (v : F0) : ‖P v‖ ≤ ‖v‖ := by
  have he : ‖P v‖ ^ 2 = inner ℝ v (P v) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (originalRootFibre_selfAdjoint x d S hS hAb anchor v (P v)).trans
      (congrArg (inner ℝ v) (originalRootFibre_idempotent x d S hS hAb anchor v))
  have hb : inner ℝ v (P v) ≤ ‖v‖ * ‖P v‖ := real_inner_le_norm _ _
  by_cases hz : ‖P v‖ = 0
  · simpa only [hz] using norm_nonneg v
  · have hp : 0 < ‖P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

def cartanCoordinate : NativeE 3 := WithLp.toLp 2 (fun j : Fin 3 => if j=0 then 1 else 0)

theorem originalColour_Cartan : e H = cartanCoordinate := by
  change P038.BoundaryCoordinates.colour
    (nativeHilbertEquiv ((initialFrame S hS hAb anchor).symm H)) = cartanCoordinate
  simp only [Cartan,LinearIsometryEquiv.symm_apply_apply,GG16.originalNativeH,
    LinearEquiv.apply_symm_apply]
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

theorem originalColour_zero_inner (v : F0) : e v 0 = inner ℝ v H := by
  rw [← (e).inner_map_map v H,originalColour_Cartan]
  simp [cartanCoordinate,PiLp.inner_apply,Real.inner_apply]

theorem originalRootFibre_eq_sub (v : F0) : P v = v - (e v 0) • H := by
  apply (e).injective
  rw [map_sub,map_smul,originalRootFibre_coordinates,originalColour_Cartan]
  apply PiLp.ext
  intro j
  by_cases hj : j=0
  · subst j
    simp [rootCoordinates_apply,cartanCoordinate]
  · simp [rootCoordinates_apply,cartanCoordinate,hj]

variable (D26 : GG26Data x d S hS hAb anchor)

theorem originalColour_signed_zero (k : ZMod n) (v : F0) :
    e (signedTransport x d S hS hAb anchor D26 k v) 0 = e v 0 := by
  rw [originalColour_zero_inner,originalColour_zero_inner]
  calc
    _ = inner ℝ (signedTransport x d S hS hAb anchor D26 k v)
        (signedTransport x d S hS hAb anchor D26 k H) := by
      rw [signedTransport_Cartan]
    _ = _ := signedTransport_metric x d S hS hAb anchor D26 k v H

theorem originalRootFibre_signedTransport (k : ZMod n) (v : F0) :
    P (signedTransport x d S hS hAb anchor D26 k v) =
      signedTransport x d S hS hAb anchor D26 k (P v) := by
  rw [originalRootFibre_eq_sub,originalRootFibre_eq_sub,map_sub,map_smul,
    signedTransport_Cartan,originalColour_signed_zero]

#print axioms originalRootFibre_norm_le
#print axioms originalColour_Cartan
#print axioms originalColour_zero_inner
#print axioms originalRootFibre_eq_sub
#print axioms originalColour_signed_zero
#print axioms originalRootFibre_signedTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RootFibre
