import P037PairedCoefficientRegularity

/-! Literal original physical fibre and finite deck readbacks of the same
full original coefficient family. The regular physical comparison and the
full native algebraic laws are kept distinct. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open GG28Construction P026FullBundle P026FullFamilyGroupoid
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

open P026FullRegularity P026FullOriginalRead

/-- The unchanged original adjoint fibre, read in a normalized native model. -/
def actualPhysicalFibreRead (i : Normalized809Index x d n S) (y : E4)
    (p : Complement S.completion) : AdjointModel ≃ₗᵢ[ℝ] Fiber S.bundle p :=
  P026GG29Physical.originalModelRead hS hAb anchor hR (hn:=hn) i y p

#print axioms actualPhysicalFibreRead

theorem originalCoefficientFamily_physical {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn w.Q.D7.charts.beta i j) (y : E4) (hy : y∈A.base.source)
    (hr : Regular x d n S hn w.Q.D7.charts.beta i y) (p : Complement S.completion)
    (hp : OriginalLift x d n S ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection y) p)
    (v : AdjointModel) :
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR j (A.base y) p
      ((originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A y v) =
    actualPhysicalFibreRead x d n S hn anchor hS hAb hR i y p v :=
  by
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact P026GG29Physical.originalModelRead_arrow w.Q.g w.Q.D5 hS hAb pos anchor hR
      (P026OriginalContext.originalD20 x d n S anchor) A y hy hr p hp v

#print axioms originalCoefficientFamily_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
