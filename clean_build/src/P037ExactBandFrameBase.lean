import P037SameOriginalWitness
import P037AuxiliaryBandPoints
import P037ActualFlatReferenceComparison

/-! The one restored Q/B witness supplies the actual physical coefficient
comparison on each exact matching band. Only dependent equality transport
changes Q's displayed metric and width to the identical B fields. No new
frame, collar, reference connection, or early geometric witness is selected.
The reduction input remains late. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG01 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG13 Geometry.GG16 Geometry.GG17
open Geometry.GG41Original P012Original Window812 P037SameWitness P037BandPoints
open P026OriginalContext
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapEndFrameSmooth SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hn : 0 < n) (hAb : AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (w : Paired x d n S hn anchor)

/-- Exactly Q.D5, with the original dependent width transport followed by
the certified identities Q.g=B.g and Q.beta=B.gamma. -/
def bandD5 : GG05Data x d n S hn w.B.g w.B.gamma :=
  let Q := w.Q
  let dQ : GG05Data x d n S hn Q.g Q.beta :=
    Eq.ndrec (motive := fun t : ℝ => GG05Data x d n S hn Q.g t) Q.D5 Q.betaEq
  let dg : GG05Data x d n S hn w.B.g Q.beta :=
    Eq.ndrec (motive := fun g => GG05Data x d n S hn g Q.beta) dQ w.g_eq
  Eq.ndrec (motive := fun t : ℝ => GG05Data x d n S hn w.B.g t) dg w.beta_eq

def signedData : GG26Data x d S hS hAb anchor :=
  GG26Data.ofActual x d S hS hAb pos anchor (originalD20 x d n S anchor)

variable (hR : ReductionEndCondition S.bundle S.normalReduction)

def wholeFrame (z : OriginalFullTwoCollarPoint x d w.B.gamma (n := n)) :
    V S hS hAb anchor ≃ originalFullTwoCollarFibre x d S hS hAb anchor w.B.gamma hR z :=
  GG27WholeOriginalFrame x d S hS hAb pos anchor (originalD20 x d n S anchor)
    w.B.g w.B.gamma (bandD5 x d n S hn anchor w) hR z


#print axioms bandD5
#print axioms wholeFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFrames
