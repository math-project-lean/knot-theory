import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26Data
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Original signed coefficient action and literal flat local differential.
This module keeps the original initial physical fibre and its prescribed
Cartan/LOWER representation. It supplies coefficient algebra for the genuine
auxiliary native atlases; by itself it is not the whole GG43 construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)

/-- The coefficient fibre is the original physical initial fibre, literally. -/
abbrev InitialFibre := V S hS hAb anchor

/-- Actual real rank three, transported from the original adjoint model. -/
theorem initialFibre_finrank :
    Module.finrank ℝ (InitialFibre x d S hS hAb anchor) = 3 := by
  rw [← (initialFrame S hS hAb anchor).toLinearEquiv.finrank_eq]
  rw [KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification.nativeHilbertEquiv.finrank_eq]
  change Module.finrank ℝ (WithLp 2 (ℝ × ℂ)) = 3
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
  simp [Module.finrank_prod]

/-- The prescribed positive finite deck action, with no added conjugation. -/
def signedTransport (k : ZMod n) :
    InitialFibre x d S hS hAb anchor ≃L[ℝ] InitialFibre x d S hS hAb anchor :=
  (Additive.toMul (D26.action k)).toContinuousLinearEquiv

theorem signedTransport_zero (v : InitialFibre x d S hS hAb anchor) :
    signedTransport x d S hS hAb anchor D26 0 v = v := by
  change (Additive.toMul (D26.action 0)) v = v
  rw [map_zero]
  rfl

theorem signedTransport_add (k l : ZMod n) (v : InitialFibre x d S hS hAb anchor) :
    signedTransport x d S hS hAb anchor D26 (k+l) v =
      signedTransport x d S hS hAb anchor D26 k
        (signedTransport x d S hS hAb anchor D26 l v) :=
  D26.add k l v

theorem signedTransport_inverse (k : ZMod n) (v : InitialFibre x d S hS hAb anchor) :
    signedTransport x d S hS hAb anchor D26 (-k)
      (signedTransport x d S hS hAb anchor D26 k v) = v := by
  rw [← signedTransport_add, neg_add_cancel, signedTransport_zero]

theorem signedTransport_metric (k : ZMod n) (v w : InitialFibre x d S hS hAb anchor) :
    inner ℝ (signedTransport x d S hS hAb anchor D26 k v)
      (signedTransport x d S hS hAb anchor D26 k w) = inner ℝ v w :=
  D26.metric k v w

theorem signedTransport_bracket (k : ZMod n) (v w : InitialFibre x d S hS hAb anchor) :
    signedTransport x d S hS hAb anchor D26 k (originalFibreBracket v w) =
      originalFibreBracket (signedTransport x d S hS hAb anchor D26 k v)
        (signedTransport x d S hS hAb anchor D26 k w) :=
  D26.bracket k v w

theorem signedTransport_orientation (k : ZMod n)
    (v w t : InitialFibre x d S hS hAb anchor) :
    fibreVolume S hS hAb anchor
      (signedTransport x d S hS hAb anchor D26 k v)
      (signedTransport x d S hS hAb anchor D26 k w)
      (signedTransport x d S hS hAb anchor D26 k t) =
        fibreVolume S hS hAb anchor v w t :=
  D26.orientation k v w t

theorem signedTransport_Cartan (k : ZMod n) :
    signedTransport x d S hS hAb anchor D26 k (Cartan S hS hAb anchor) =
      Cartan S hS hAb anchor := D26.cartan k

theorem signedTransport_LOWER (k : ZMod n) (c : ℂ) :
    signedTransport x d S hS hAb anchor D26 k (lower S hS hAb anchor c) =
      lower S hS hAb anchor ((lowerGeneratorCharacter x.omega)^k.val*c) :=
  D26.lower_powers k c

include D26 in
theorem signedOrientation_lower :
    fibreVolume S hS hAb anchor (Cartan S hS hAb anchor)
      (unitRoot S hS hAb anchor) (Jroot S hS hAb anchor (unitRoot S hS hAb anchor)) =
        -1 := D26.lower_orientation

/-- A fixed actual deck label has zero derivative in every real native tangent
direction. This proves the flat-arrow property for such constant labels. -/
theorem signedTransport_derivative_zero (m : ℕ) (k : ZMod n) (z : NativeE m) :
    fderiv ℝ (fun _ : NativeE m =>
      (signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap) z = 0 :=
  by simp

/-- In the global native trivialization, local chart overlaps use identity on
the same initial fibre; the nontrivial finite deck action remains separate. -/
def nativeIdentityTransition (_m : ℕ) (_z : NativeE _m) :
    InitialFibre x d S hS hAb anchor ≃L[ℝ] InitialFibre x d S hS hAb anchor :=
  ContinuousLinearEquiv.refl ℝ _

theorem nativeIdentityTransition_derivative_zero (m : ℕ) (z : NativeE m) :
    fderiv ℝ (fun y : NativeE m =>
      (nativeIdentityTransition x d S hS hAb anchor m y).toContinuousLinearMap) z = 0 :=
  by simp [nativeIdentityTransition]

/-- The auxiliary flat connection coefficients are the literal zero maps.
This definition concerns the new auxiliary native reference only. -/
def flatReference (m : ℕ) (_z : NativeE m) :
    NativeE m →L[ℝ] InitialFibre x d S hS hAb anchor →L[ℝ] InitialFibre x d S hS hAb anchor := 0

theorem flatReference_every_slot (m : ℕ) (z w : NativeE m)
    (v : InitialFibre x d S hS hAb anchor) :
    flatReference x d S hS hAb anchor m z w v = 0 := rfl

/-- The literal exterior derivative of initial-fibre-valued alternating forms. -/
def localExterior (m k : ℕ)
    (eta : NativeE m → NativeAlternating m k (InitialFibre x d S hS hAb anchor))
    (z : NativeE m) : NativeAlternating m (k+1) (InitialFibre x d S hS hAb anchor) :=
  extDeriv eta z

theorem localExterior_square (m k : ℕ)
    (eta : NativeE m → NativeAlternating m k (InitialFibre x d S hS hAb anchor))
    (z : NativeE m) (heta : ContDiffAt ℝ ∞ eta z) :
    localExterior x d S hS hAb anchor m (k+1)
      (localExterior x d S hS hAb anchor m k eta) z = 0 :=
  extDeriv_extDeriv_apply heta (by simp)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
