import P043RotationPhysicalCutoff

/-! Nonzero actual f and g factors force the exact original open matching
band. This is a consequence of the proved cutoff plateaux. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 180000
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCylinderTransitionBand
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original P043RotationPhysicalCutoff
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem incoming (p : UnitS3×ℝ)
    (hf : fIncoming x d n S hn anchor B p≠0)
    (hg : gIncoming x d n S hn anchor B p≠0) :
    p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
  constructor
  · by_contra h
    exact hg (incoming_lower x d n S hn anchor B p (le_of_not_gt h)).2
  · by_contra h
    exact hf (incoming_upper x d n S hn anchor B p (le_of_not_gt h)).1

theorem outgoing (p : OutgoingBoundary x d n×ℝ)
    (hf : fOutgoing x d n S hn anchor B p≠0)
    (hg : gOutgoing x d n S hn anchor B p≠0) :
    p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) := by
  constructor
  · by_contra h
    exact hg (outgoing_lower x d n S hn anchor B p (le_of_not_gt h)).2
  · by_contra h
    exact hf (outgoing_upper x d n S hn anchor B p (le_of_not_gt h)).1

theorem incoming_mul (p : UnitS3×ℝ)
    (h : fIncoming x d n S hn anchor B p*gIncoming x d n S hn anchor B p≠0) :
    p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) :=
  incoming x d n S hn anchor B p (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2

theorem outgoing_mul (p : OutgoingBoundary x d n×ℝ)
    (h : fOutgoing x d n S hn anchor B p*gOutgoing x d n S hn anchor B p≠0) :
    p.2∈Ioo (2+B.gamma/3) (2+2*B.gamma/3) :=
  outgoing x d n S hn anchor B p (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2

#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCylinderTransitionBand
