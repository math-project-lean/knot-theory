import P012WholeOriginal
import P026OriginalContext
import P026WholeOriginal
import P015SameWitnessCylinder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG36

/-! Same original existential witness and accepted provider projections restored
from the V005 accepted joint source. This is the shared construction used by the
new four-row outputs; the obsolete V004 joint test is not run. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open Geometry.GG41IncomingMeasure P026OriginalContext
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualCapAttachment SourceActualIncomingMetricWindows001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapMetricPieces001 SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Geometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0 < n)
  (hInput : SourceEndpointContracts.Task0306.Input)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle)

local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance (G : Completion.Geometry d.disk) : TopologicalSpace
    (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace IncomingBoundary := borel _
local instance : BorelSpace IncomingBoundary := ⟨rfl⟩

/-- Use type-parameterized storage to keep projection/eliminator generation
from eagerly normalizing each dependent original physical carrier. -/
structure PairedShape (TQ TB : Type*) (G N Beta M D T : TQ → TB → Prop) where
  Q : TQ
  B : TB
  g_eq : G Q B
  nu_eq : N Q B
  beta_eq : Beta Q B
  mu_eq : M Q B
  chart_eq : D Q B
  metric_eq : T Q B

set_option maxHeartbeats 4800000 in
abbrev Paired :=
  PairedShape (C0 x d n S hn anchor) (GG41OriginalSelection x d n S hn anchor)
    (fun Q B => Q.g = B.g)
    (fun Q B => Q.nu = B.nu)
    (fun Q B => Q.beta = B.gamma)
    (fun Q B => Q.mu = B.mu)
    (fun Q B => Q.D7 = B.D)
    (fun Q B => HEq Q.D8 B.metric)

set_option maxHeartbeats 4800000 in
include hS hInput hAb pos in
theorem originalPaired_nonempty :
    Nonempty (Paired x d n S hn anchor) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  obtain ⟨integ,g,sigma,nu,W,V,beta,gX,mu,phys,hb,hw,hi,res,meas,fin,nul,pm,
    D2,D3,D5beta,D4,D7,D8,betaEq,D5,resD,slots,⟨D11⟩⟩ :=
    P026OriginalSameTuple.exists_original_C0 x d n S hS hn hInput hAb pos anchor
  let Q : C0 x d n S hn anchor :=
    ⟨g,nu,beta,mu,D7,D8,betaEq,D5,D11,
      ⟨sigma,W,V,gX,phys,hb,hw,hi,res,resD,slots,meas,fin,nul,pm⟩⟩
  let B : GG41OriginalSelection x d n S hn anchor :=
    ⟨g,sigma,nu,W,V,beta,gX,mu,D7,D8,integ,phys,hb,hw,hi,res,meas,
      fin,nul,pm,D5beta,betaEq,D2,D3,D4⟩
  exact ⟨⟨Q,B,rfl,rfl,rfl,rfl,rfl,HEq.rfl⟩⟩

def originalPaired :=
  Classical.choice (originalPaired_nonempty x d n S hS hn hInput hAb pos anchor)

def sharedCylinders (w : Paired x d n S hn anchor)
    (D25 : GG41OriginalFilledFrame x d n S hS hn hAb anchor) :
    GG41Data x d n S hS hn hAb anchor :=
  GG41Data.ofSameWitness w.B (GG13Data.ofActual S hS hAb) D25

theorem sharedCylinders_beta (w : Paired x d n S hn anchor)
    (D25 : GG41OriginalFilledFrame x d n S hS hn hAb anchor) :
    (sharedCylinders x d n S hS hn hAb anchor w D25).original.gamma = w.Q.beta :=
  w.beta_eq.symm

variable (w : Paired x d n S hn anchor) (hR : ReductionEndCondition S.bundle S.normalReduction)

/- Transport only the dependent width index on the exact Q.D5 proof.
This elaboration avoids general rewriting through the large original
dependent chart carrier. The actual GG27 uses the same Q.g/Q.beta. -/
set_option maxHeartbeats 5000000 in
def sharedGG27 :=
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Q : C0 x d n S hn anchor := w.Q
  let sharedD5 : GG05Data x d n S hn Q.g Q.beta :=
    Eq.ndrec (motive := fun t : ℝ => GG05Data x d n S hn Q.g t) Q.D5 Q.betaEq
  P012Original.GG27WholeOriginalFrame (n := n) x d S hS hAb pos anchor
    (P026OriginalContext.originalD20 x d n S anchor) Q.g Q.beta sharedD5 hR

def sharedGG28_33 :=
  P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR

def sharedGG34_36 :=
  P030Original.originalGG34GG35GG36 x d n S hS hAb pos anchor hn w.Q hR

#print axioms originalPaired_nonempty
#print axioms sharedGG27
#print axioms sharedGG28_33
#print axioms sharedGG34_36
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness
