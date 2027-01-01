import P030ExactSelectedCapSigns

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GP01 Incoming809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapDivisor001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001 SourceActualIncomingBallCover001
open GC03
universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)

/-- Nonzero true unknot normal follows from the SAME selected projected
complement, so the original incoming positive Jacobian is unconditional
inside precisely the physical regular part of that registered chart. -/
theorem incomingExactPhysicalRay
    (i : Q.D7.native.Chart) (c : incomingCapBall)
    (hi : Q.D7.charts.finite.index i = .inr (.inl c)) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    Q.D7.native.projection i z =
        Geometry.GP942.Rescue809.incomingInclusion x d S.completion
          (incomingNativeBallMap n (incoming863InverseChart c z)) ∧
      (incomingNativeBallMap n (incoming863InverseChart c z)).val = incomingNativeCover n z ∧
      physicalCalibratedVolume false
        (fun k => (fderiv ℝ (incomingNativeCover n) z) (incoming909PhysicalBasis k)) = (n : ℝ) := by
  have hdom : z ∈ (Q.D7.charts.chart i).domain := by
    simpa only [GG07Data.literal_domain] using hz
  have haxis := Q.D7.charts.axis_exact i z hdom
  unfold GG06Data.axis at haxis
  rw [hi] at haxis
  have hnormal : unknotNormalReadout z ≠ 0 := by
    intro h
    apply hr
    rw [GG07Data.literal_projection]
    apply haxis.mpr
    change z 2 = 0 ∧ z 3 = 0
    exact (unknotNormalReadout_eq_zero_iff z).mp h
  rcases selectedIncomingCalibratedScalar x d n S hn Q i c hi z hz hnormal with ⟨hp,hv,hdet,_⟩
  refine ⟨hp,hv,?_⟩
  simpa only [physicalCalibratedVolume, Bool.false_eq_true, ite_false, one_smul,
    incoming909_frame_jacobian] using hdet

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
