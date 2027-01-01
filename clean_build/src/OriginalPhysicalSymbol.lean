import OriginalPrincipalPairing
import PrincipalPhysicalPairingAlgebra
import GeometryLocalizationFrames

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

open P038Geometry

def originalGenuineToAmbient (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz →ₗ[ℝ]
      (F i × NativeAlternating 4 2 (F i)) where
  toFun p := (p.1,p.2.val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def originalAdjointSymbolLinear (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ) :
    P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz →ₗ[ℝ]
      NativeOrdered 4 1 (F i) :=
  (nativeAdjointFirstJet (V:=F) Q.D8.metric i z).toLinearMap.comp
    (((ContinuousLinearMap.smulRightL ℝ E4 (F i × NativeAlternating 4 2 (F i)) ξ).toLinearMap).comp
      (originalGenuineToAmbient x d n S hS hAb pos anchor hn Q hReduction i z hz))

/-- Same D31/GG35/GG37 principal symbol in the actual physical I06 frames. -/
def originalPhysicalPrimalSymbol (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 12)) :
    EuclideanSpace ℝ (Fin 12) :=
  originalHalfDensity x d n S anchor hn Q i z •
    originalTargetFrame x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩
      (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ
        (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i z v))

/-- Exact leading adjoint coefficient before selecting a coordinate covector. -/
def originalPhysicalAdjointSymbol (i : (A).Chart) (z : E4) (ξ : E4 →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z).comp
    ((nativeAdjointFirstJet (V:=F) Q.D8.metric i z).comp
      ((ContinuousLinearMap.smulRightL ℝ E4 (F i × NativeAlternating 4 2 (F i)) ξ).comp
        (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z)))

/-- The actual physical principal symbol and the actual formal-adjoint
leading coefficient are negative transposes, with the physical half-density
and inverse coframes both evaluated on the same Q and native point. -/
theorem originalPhysicalSymbol_pairing (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4 →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (originalPhysicalPrimalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ v) w =
      -inner ℝ v (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction i z ξ w) := by
  have h := scaled_symbol_pairing
    (actualSourceFrame Q.D8.metric B i z)
    (originalTargetIsometry x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩)
    (originalSymbol x d n S hS hAb pos anchor hn Q hReduction i z hz ξ)
    (originalAdjointSymbolLinear x d n S hS hAb pos anchor hn Q hReduction i z hz ξ)
    (fun a p => originalSymbol_adjoint_pairing x d n S hS hAb pos anchor hn Q hReduction i z hz ξ a p)
    (originalHalfDensity x d n S anchor hn Q i z)
    (originalHalfDensity_pos x d n S anchor hn Q i z hz).ne' v w
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
