import P053N12OriginalNativeChannel
import P053E29ClosedI13

set_option linter.unusedSectionVars false

/-! The compact channel used by the retained N11 receiver is the SAME
original C0 theta, with its literal D7 atlas, D8 metric, D11 measure,
P026 D28 adjoint, D29 tensors, D31 reference and original selected Hodge.
The atlas laws are the SAME Q.D7.laws field already built by original
GG07; only the existing connection producer's actual covariance and
weight are parameters. No original complement/compact identification is
made. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge GG28Construction NativeFiniteJets NativePositiveWeights

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q

/-- The unchanged C0 tuple already contains finiteness of its same
physical measure. It is not an additional analytic input to N11. -/
theorem originalN11CompactFiniteMeasure : IsFiniteMeasure Q.mu := by
  obtain ⟨sigma,W,V,gX,_hphys,_hbeta,_hwidth,_hinwidth,_hres,_hresD7,
    _hregular,_hmu,hfinite,_hnull,_hpos⟩ := Q.physical
  exact hfinite

/-- The external compact I13 channel is bound to the same actual C0 data.
Q.D7.laws retains the original GG07 producer. The reference-law input
asserts no desired N11 conclusion or completed comparison. -/
def originalN11CompactChannel
    (hCov : ActualFirstCovariantArrowLaw
      (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D28.native
      (Analytic.W04.originalConnection x d n S hS hAb anchor hn Q))
    (wC : BaseWeight Q.D7.native) :
    OriginalNativeAnalyticChannel where
  Base := ActualTwoCapAttachment x d S.completion
  atlas := A
  dimension_four := rfl
  atlasLaws := Q.D7.laws
  colour := F
  adjoint := (P).D28.native
  connection := C
  metric := Q.D8.metric
  reference_smooth := Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q
  lc_smooth := Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q
  actual_first_covariant := hCov
  measure := Q.mu
  finite_on_compacts := by
    letI := originalN11CompactFiniteMeasure
      (x := x) (d := d) (n := n) (S := S) (anchor := anchor) (hn := hn) (Q := Q)
    infer_instance
  ordered := (P).D29.tensor.ordered
  alternating2 := (P).D29.tensor.alternating 2
  hodge := originalSelectedHodge x d n S hS hAb anchor hn Q
  hodgeLaws := originalSelectedHodgeLaws x d n S hS hAb pos anchor hn Q hReduction
  weight := wC

#print axioms originalN11CompactFiniteMeasure
#print axioms originalN11CompactChannel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity

/-! The original channel is specialized to the already proved actual
first-arrow law. Its carriers below are literally the existing closed I13
carriers, including their norm and physical distribution coordinates.
No raw retained completion, auxiliary quotient, or rotation is identified
by these closed-channel identities. -/
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalClosedChannel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge GG28Construction NativeFiniteJets NativePositiveWeights
open NativeSobolevCompletion NativePhysicalWeakAction
open P036OriginalTargetDensity
open scoped P053E29ClosedI13

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (wC : BaseWeight Q.D7.native)

/-- The same original geometry and weight; actual covariance is constructed
from the fixed original GG31 producer, not supplied as a new hypothesis. -/
abbrev channel : OriginalNativeAnalyticChannel :=
  originalN11CompactChannel x d n S hS hAb pos anchor hn Q hReduction
    (P053OriginalGlobal.originalFirstArrow x d n S hS hAb pos anchor hn Q hReduction) wC

local notation "C" => channel x d n S hS hAb pos anchor hn Q hReduction wC
local notation "SC" => P053OriginalGlobal.SourceCore x d n S hS hAb pos anchor hn Q hReduction
local notation "TC" => P053OriginalGlobal.TargetCore x d n S hS hAb pos anchor hn Q hReduction
local notation "FS" => P053OriginalGlobal.sourceForm x d n S hS hAb pos anchor hn Q hReduction
local notation "FT" => P053OriginalGlobal.targetForm x d n S hS hAb pos anchor hn Q hReduction
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "R1" => (P).D29.tensor.ordered 1
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q

/-- The original positive-order source and current closed I13 source have
the same native paired carrier, weight and norm. -/
def sourceEquivalence (m : ℕ) :
    (C).SourceSpace m ≃ₗᵢ[ℝ]
      P053E29ClosedI13.SourceWeighted x d n S hS hAb pos anchor hn Q hReduction wC m :=
  LinearIsometryEquiv.refl ℝ _

/-- The genuine scalar-plus-self-dual target is unchanged, including its
original one-half two-form pairing. -/
def targetEquivalence (m : ℕ) :
    (C).TargetSpace m ≃ₗᵢ[ℝ]
      P053E29ClosedI13.TargetWeighted x d n S hS hAb pos anchor hn Q hReduction wC m :=
  LinearIsometryEquiv.refl ℝ _

theorem sourceEquivalence_norm (m : ℕ) (u : (C).SourceSpace m) :
    ‖sourceEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m u‖ = ‖u‖ :=
  (sourceEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m).norm_map u

theorem targetEquivalence_norm (m : ℕ) (u : (C).TargetSpace m) :
    ‖targetEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m u‖ = ‖u‖ :=
  (targetEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m).norm_map u

theorem sourceEquivalence_core (m : ℕ) (a : SC) :
    sourceEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m
      ((C).sourceInsertion m a) =
    P053E29ClosedI13.sourceTransport x d n S hS hAb pos anchor hn Q hReduction wC m
      (coreInsertion (FS m) a) := rfl

theorem targetEquivalence_core (m : ℕ) (a : TC) :
    targetEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m
      ((C).targetInsertion m a) =
    P053E29ClosedI13.targetTransport x d n S hS hAb pos anchor hn Q hReduction wC m
      (coreInsertion (FT m) a) := rfl

/-- Exact whole-carrier distribution readback; this is not merely equality
of the Sobolev norms or an identity restricted to a dense subspace. -/
theorem sourceEquivalence_distribution (m : ℕ) (u : (C).SourceSpace m) (a : SC) :
    (sourceEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m u).val.2.val a =
      u.val.2.val a := rfl

theorem targetEquivalence_distribution (m : ℕ) (u : (C).TargetSpace m) (a : TC) :
    (targetEquivalence x d n S hS hAb pos anchor hn Q hReduction wC m u).val.2.val a =
      (C).targetTest m u a := rfl

/-- Original physical L2 testing is preserved at every nonnegative order. -/
theorem sourceInsertion_distribution (m : ℕ) (a b : SC) :
    ((C).sourceInsertion m a).val.2.val b =
      (FS 0).inner a (coreEquiv (R1).toNativeLinearTransport wC b) :=
  P053E29ClosedI13.source_core_distribution x d n S hS hAb pos anchor hn Q hReduction wC m a b

theorem targetInsertion_distribution (m : ℕ) (a b : TC) :
    (C).targetTest m ((C).targetInsertion m a) b =
      (FT 0).inner a (targetEquiv R0 Ra H wC b) :=
  P053E29ClosedI13.target_core_distribution x d n S hS hAb pos anchor hn Q hReduction wC m a b

#print axioms channel
#print axioms sourceEquivalence
#print axioms targetEquivalence
#print axioms sourceEquivalence_norm
#print axioms targetEquivalence_norm
#print axioms sourceEquivalence_core
#print axioms targetEquivalence_core
#print axioms sourceEquivalence_distribution
#print axioms targetEquivalence_distribution
#print axioms sourceInsertion_distribution
#print axioms targetInsertion_distribution
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalClosedChannel
