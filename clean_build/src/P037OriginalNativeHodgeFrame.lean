import P037BandFieldBase

/-! The actual original selected metric star is the calibrated Hodge with
positive native sign, in the identical original native coefficient fibre.
The second map uses the actual original cap initial-frame isometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalNativeHodge
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P026OriginalContext P030ExactHodge GG28Construction P026Hodge P037Hodge P037BandFields
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (Q : C0 x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7

theorem actual_selected_star (i : Q.D7.native.Chart) (z : E4)
    (A : E4 [⋀^Fin 2]→L[ℝ] F i) :
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z A =
      calibratedHodge nativeBasis (Q.D8.metric.tensor i z) 1 A := by
  apply actualTwoFormFrameCoefficient_injective nativeBasis
  rw [calibratedHodge_coefficients]
  have H := selectedStar_coefficients x d n S hn Q.g Q.D7 Q.D8 F i z A
  change actualTwoFormFrameCoefficient
    ((originalSelectedHodge x d n S hS hAb anchor hn Q).star i z A) nativeBasis =
      tensorHodgeCoefficients nativeBasis (Q.D8.metric.tensor i z) A at H
  rw [H]
  unfold tensorHodgeCoefficients calibratedCoefficients
  unfold inverseGramHodge
  simp only [one_mul]

#print axioms actual_selected_star

abbrev OriginalPacket (i : Q.D7.native.Chart) (z : E4) :=
  F i × (E4 →L[ℝ] F i) × {A : E4 [⋀^Fin 2]→L[ℝ] F i //
    (originalSelectedHodge x d n S hS hAb anchor hn Q).star i z A=A}

/-- This only changes the proved spelling of the actual original star;
the scalar, one-form and both two-form tangent slots are identical. -/
def nativePacket (i : Q.D7.native.Chart) (z : E4) :
    OriginalPacket x d n S hS hn hAb anchor Q i z ≃
      Packet (V:=F i) (Q.D8.metric.tensor i z) 1 where
  toFun s := (s.1,s.2.1,⟨s.2.2.val,by
    rw [←actual_selected_star x d n S hS hn hAb anchor Q i z]
    exact s.2.2.property⟩)
  invFun s := (s.1,s.2.1,⟨s.2.2.val,by
    rw [actual_selected_star x d n S hS hn hAb anchor Q i z]
    exact s.2.2.property⟩)
  left_inv s := by rfl
  right_inv s := by rfl

#print axioms nativePacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalNativeHodge
