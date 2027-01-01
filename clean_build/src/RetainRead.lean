import RecoverAlternating
import PartialZero
import SelectedOutput
import RegularDetection
import CylinderHodgeInverse
import CylinderRanks
import AllRanks
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR

open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P043RotationIncomingInverseSupport
variable {r : ℕ} (v : P043RotationFullOrderedSection.Data (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "FB" => P043RotationBetaTransport.family (betaEq) (QF)
local notation "wdata" => P043RotationBetaTransport.ordered (betaEq) (QF) v


open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open SourceActualCapAttachment P026Ordinary Manifold
open scoped Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)
local notation "s₀" => retain x d n S hS hAb anchor hn w pos hR v R
local notation "φ" => fA x d n S hn anchor w.B
local notation "χ" => fC x d n S hn anchor w.B
local notation "cut" => tsupport (thetaA x d n S hn anchor w.B)
local notation "β₁" => w.B.D.charts.beta

private theorem retainOutsideAt (k : ℕ) (F G : CovariantTensor S.bundle k)
    (p : Complement S.completion) (h : F = G) (hz : G p = 0) : F p = 0 := by
  cases h
  exact hz

private theorem retainNoncapAt (k : ℕ) (b : AdjointModel) (c : ℝ)
    (f g : NativeOrdered 4 k AdjointModel) (u : Fin k → E4)
    (hb : b = c • f u) (h : f = g) : b = c • g u := by
  cases h
  exact hb

private theorem retainRegularAt (k : ℕ) (F G : CovariantTensor S.bundle k)
    (c : Completion.Ambient d.disk → ℝ) (p : Complement S.completion)
    (U u : Fin k → E4) (f g : NativeOrdered 4 k AdjointModel)
    (h : F = fun t => c t.val • G t)
    (hr : (actualOriginalFrame S.bundle p).symm (G p U) = f u)
    (he : f = g) :
    (actualOriginalFrame S.bundle p).symm (F p U) = c p.val • g u := by
  subst F
  change (actualOriginalFrame S.bundle p).symm (c p.val • G p U) = _
  rw [map_smul, hr, he]

theorem outside (p : Complement S.completion) (hp : p.val ∉ cut) :
    physicalTensor S R (s₀) p = 0 := by
  have hz : P043RotationTensorWeighted.tensor x d n S hn w.B.D.charts (FB) (wdata) (φ) p = 0 := by
    p053_kernel_application (@P043RotationTensorInverseFactory.tensor_zero.{u})
      [x, d, n, S, hn, anchor, w.B, (FB), r, (wdata), p, hp]
  p053_kernel_application (@retainOutsideAt.{u})
    [x, d, n, S, r, physicalTensor S R (s₀),
     P043RotationTensorWeighted.tensor x d n S hn w.B.D.charts (FB) (wdata) (φ), p,
     @retain_physical.{u} x d n S hS hAb anchor hn w pos hR r v R, hz]

theorem covered (p : Complement S.completion) (hp : p.val ∈ cut) :
    ∃ q : capAttachmentOriginalPiece x d S.completion,
      ∃ a : (retained949RegularChart x d n S q).domain,
      ∃ z : E4, z ∈ (retained809OrdinaryNormalizedChart x d n S β₁ q a).domain ∧
        ordinaryPoint x d S q a z = p := by
  have hr := P043RotationTensorInverseFactory.support_region x d n S hn anchor w.B p hp
  exact P043OrdinaryPhysicalCoverage.regular_coverage x d n S β₁ p hr.1 hr.2

theorem noncap_read (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z ∈ (normalized809Family x d n S hn β₁ (.inr (.inr j))).domain)
    (u : Fin r → E4) :
    P043RotationNoncap.ordered x d n S R (s₀) j z u =
      χ ((normalized809Family x d n S hn β₁ (.inr (.inr j))).projection z) •
      v.value (.inr (.inr j)) z u := by
  have h : P043RotationNoncap.ordered x d n S R (s₀) j z u =
      χ ((normalized809Family x d n S hn β₁ (.inr (.inr j))).projection z) •
      (wdata).value (.inr (.inr j)) z u := by
    p053_kernel_application (@P043RotationTensorInverseReadbacks.noncap_ordered.{u})
      [x, d, n, S, hn, anchor, w.B, (FB), r, (wdata),
       (@family_noncap.{u} x d n S hS hAb anchor hn w pos hR), R, j, z, hz, u]
  p053_kernel_application (@retainNoncapAt)
    [r, P043RotationNoncap.ordered x d n S R (s₀) j z u,
     χ ((normalized809Family x d n S hn β₁ (.inr (.inr j))).projection z),
     (wdata).value (.inr (.inr j)) z, v.value (.inr (.inr j)) z, u, h,
     @data_transport.{u} x d n S hS hAb anchor hn w pos hR r v (.inr (.inr j)) z]

variable (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (z : E4)
    (hv : z ∈ (retained809OrdinaryNormalizedChart x d n S w.B.D.charts.beta q a).domain)
local notation "p₀" => ordinaryPoint x d S q a z
local notation "j₀" => P043RotationOrdinaryDescent.index x d n S q a

include hv in
theorem regular_read (u : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (actualOriginalFrame S.bundle (p₀)).symm
      (physicalTensor S R (s₀) (p₀)
        (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (u j))) =
      (φ) (p₀).val • v.value (j₀) z u := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let U : Fin r → E4 := fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (u j)
  have hu : (actualOriginalFrame S.bundle (p₀)).symm
      (P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts (FB) (wdata) (p₀) U) =
      (wdata).value (j₀) z u := by
    p053_kernel_application (@P043RotationTensorPhysical.ordinary_read.{u})
      [x, d, n, S, hn, w.B.D.charts, w.B.g, w.B.sameD5, (FB), r, (wdata),
       (@family_noncap.{u} x d n S hS hAb anchor hn w pos hR), q, a, z, hv, u]
  p053_kernel_application (@retainRegularAt.{u})
    [x, d, n, S, r, physicalTensor S R (s₀),
     P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts (FB) (wdata),
     (φ), (p₀), U, u, (wdata).value (j₀) z, v.value (j₀) z,
     @retain_physical.{u} x d n S hS hAb anchor hn w pos hR r v R, hu,
     @data_transport.{u} x d n S hS hAb anchor hn w pos hR r v (j₀) z]

#print axioms outside
#print axioms covered
#print axioms noncap_read
#print axioms regular_read
end Knot036.SelectedOutput
end
