import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndCoverFrameChange
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalParallel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ConjugationFunctor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportCoefficient
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG21EndCoverFrameChange GG21AdjointConjugation GG21ConjugationFunctor GG21PhysicalCoefficient
open GG21OriginalParallel GG21ActualBoundaryForward GG21EndBoundaryCurve GG17PhysicalConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem coverAdjoint_conjugation (p : Completion.Surface d)
    (z : OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (A : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart z)) :
    (S.atlas.charts p).fiberIsometry z A =
      unitaryConjugate ((S.atlas.charts p).unitaryFrame z) A := by
  apply Subtype.ext
  change AdjointFiber.toEnd _ ((S.atlas.charts p).fiberIsometry z A) =
    conjugatedOperator ((S.atlas.charts p).unitaryFrame z) A
  rw [(S.atlas.charts p).frame_conjugation]
  rfl

theorem end_cover_coefficient (p : Completion.Surface d) (side : Bool)
    (z : OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : (coverPoint nu (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion side)
    (A : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart z)) :
    (S.atlas.charts p).fiberIsometry z A = unitaryConjugate (endToCoverFrame S p side z hend)
      (originalAdjointEndFrame S.bundle side (coverPoint nu (S.atlas.charts p).chart z) hend A) := by
  rw [coverAdjoint_conjugation]
  change unitaryConjugate ((S.atlas.charts p).unitaryFrame z) A =
    unitaryConjugate ((GG21EndFrame.originalEndFrame S.bundle side
      (coverPoint nu (S.atlas.charts p).chart z) hend).symm.trans ((S.atlas.charts p).unitaryFrame z))
      (unitaryConjugate (GG21EndFrame.originalEndFrame S.bundle side
        (coverPoint nu (S.atlas.charts p).chart z) hend) A)
  rw [unitaryConjugate_trans,unitaryConjugate_inverse]

def nativePhysicalTransport (p : Completion.Surface d) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (physicalCurve S p gamma hoff t0)) (t : ℝ) : AdjointModel :=
  (S.atlas.charts p).fiberIsometry ⟨gamma t,hoff t⟩
    (originalPhysicalTransport S side anchor (physicalCurve S p gamma hoff) hend t0 A t)

theorem nativePhysicalTransport_coefficient (p : Completion.Surface d) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (physicalCurve S p gamma hoff t0)) (t : ℝ) :
    nativePhysicalTransport S p side anchor gamma hoff hend t0 A t =
      unitaryConjugate (endToCoverFrame S p side ⟨gamma t,hoff t⟩ (hend t))
        (originalBoundaryAdjointCurve S side
          (originalBoundaryCurve S side anchor (physicalCurve S p gamma hoff)) t0
          (originalAdjointEndFrame S.bundle side (physicalCurve S p gamma hoff t0) (hend t0) A) t) := by
  unfold nativePhysicalTransport
  rw [end_cover_coefficient S p side ⟨gamma t,hoff t⟩ (hend t)]
  exact congrArg (unitaryConjugate (endToCoverFrame S p side ⟨gamma t,hoff t⟩ (hend t)))
    (originalPhysicalTransport_coefficient S side anchor (physicalCurve S p gamma hoff) hend t0 A t)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportCoefficient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportCoefficient.coverAdjoint_conjugation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportCoefficient.nativePhysicalTransport_coefficient
