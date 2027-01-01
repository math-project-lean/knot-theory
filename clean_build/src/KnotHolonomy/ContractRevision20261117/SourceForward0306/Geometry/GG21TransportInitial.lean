import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TransportInitial
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG13 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21OriginalParallel
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

open GG21ActualBoundaryForward GG21AdjointForward GG21ScalarTransport GG21DiagonalAdjoint
open GG21ConjugationFunctor GG21PhysicalCoefficient

theorem originalPhysicalTransport_initial (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→ASDGeometry.Complement S.completion)
    (hend : ∀s,(gamma s).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (gamma t0)) :
    originalPhysicalTransport S side anchor gamma hend t0 A t0 = A := by
  apply (originalAdjointEndFrame S.bundle side (gamma t0) (hend t0)).injective
  rw [originalPhysicalTransport_coefficient]
  simp only [originalBoundaryAdjointCurve,givenAdjointCurve,givenPhase,rootPrimitive,
    intervalIntegral.integral_same,Circle.exp_zero,cartanAdjoint_one]

theorem nativePhysicalTransport_initial (p : Completion.Surface d) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (t0 : ℝ) (A : Fiber S.bundle (physicalCurve S p gamma hoff t0)) :
    nativePhysicalTransport S p side anchor gamma hoff hend t0 A t0 =
      (S.atlas.charts p).fiberIsometry ⟨gamma t0,hoff t0⟩ A := by
  unfold nativePhysicalTransport
  rw [originalPhysicalTransport_initial]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TransportInitial
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TransportInitial.originalPhysicalTransport_initial
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TransportInitial.nativePhysicalTransport_initial
