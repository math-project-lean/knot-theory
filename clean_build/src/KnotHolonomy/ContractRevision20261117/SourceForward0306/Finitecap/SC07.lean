import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07FilledSourceOperator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07OrdinarySourceOperatorV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07QuotientInverse
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07OriginalDeckQuotient
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)


local notation "VF" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local notation "VO" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc07FGroup : ∀ k, AddCommGroup (VF k) := fun k => (OmegaF x d n hn k).addCommGroup
local instance sc07FModule : ∀ k, Module ℂ (VF k) := fun k => (OmegaF x d n hn k).module
local instance sc07OGroup : ∀ k, AddCommGroup (VO k) := fun k => (OmegaO x d n hn k).addCommGroup
local instance sc07OModule : ∀ k, Module ℂ (VO k) := fun k => (OmegaO x d n hn k).module
local notation "dF" => dFilled x d n hn
local notation "dO" => dOrdinary x d n hn
local notation "hF" => dFilled_sq x d n hn
local notation "hO" => ordinary_D_squared x d n hn
local notation "A" => restrictionA x d n hn
local notation "HA" => filledInteriorRestriction_chain x d n hn
local notation "uF" => filledDeckPullback x d n hn
local notation "uO" => ordinaryDeckPullback x d n hn
local notation "huF" => filledDeck_chain x d n hn
local notation "huO" => ordinaryDeck_chain x d n hn


local notation "B" => extensionB x d n hn
local notation "HB" => extensionB_chain x d n hn
variable (G : ActualPushGeometryV2 x d n hn)

def filledOrdinaryEquiv (k : ℕ) : HF x d n hn k ≃ₗ[ℂ] HOrd x d n hn k :=
  quotientEquiv (V := VF) (W := VO) dF dO hF hO A (B G) HA (HB G)
    (filledSourceOperator x d n hn G) (ordinarySourceOperatorV2 x d n hn G) k

theorem filledOrdinaryEquiv_forward (k : ℕ) :
    (filledOrdinaryEquiv x d n hn G k).toLinearMap = filledRestrictionH x d n hn k := rfl

theorem filledOrdinaryEquiv_deck (k : ℕ) :
    (filledOrdinaryEquiv x d n hn G k).toLinearMap.comp (filledDeckH x d n hn k) =
      (ordinaryDeckH x d n hn k).comp (filledOrdinaryEquiv x d n hn G k).toLinearMap :=
  originalDeck_commutes_filledRestrictionH x d n hn k

theorem filledOrdinaryEquiv_symm_deck (k : ℕ) :
    (filledOrdinaryEquiv x d n hn G k).symm.toLinearMap.comp (ordinaryDeckH x d n hn k) =
      (filledDeckH x d n hn k).comp (filledOrdinaryEquiv x d n hn G k).symm.toLinearMap :=
  equivInverse_of_commuting (filledOrdinaryEquiv x d n hn G k) _ _
    (filledOrdinaryEquiv_deck x d n hn G k)

def SC07RestrictMaps : Type := ∀ k, OmegaF x d n hn k →ₗ[ℂ] OmegaO x d n hn k
def SC07ExtendMaps : Type := ∀ k, OmegaO x d n hn k →ₗ[ℂ] OmegaF x d n hn k
def SC07CohomologyEquivs : Type := ∀ k, HF x d n hn k ≃ₗ[ℂ] HOrd x d n hn k

def SC07FilledLaw (a : SC07RestrictMaps x d n hn) (b : SC07ExtendMaps x d n hn) : Type :=
  EndpointCochainHomotopy (V := VF) (W := VF) dF dF
    (fun k => (b k).comp (a k)) (fun _ => LinearMap.id)
def SC07OrdinaryLaw (a : SC07RestrictMaps x d n hn) (b : SC07ExtendMaps x d n hn) : Type :=
  EndpointCochainHomotopy (V := VO) (W := VO) dO dO
    (fun k => (a k).comp (b k)) (fun _ => LinearMap.id)

def SC07ForwardExact (e : SC07CohomologyEquivs x d n hn) : Prop :=
  ∀ k, (e k).toLinearMap = filledRestrictionH x d n hn k
def SC07InverseExact (G : ActualPushGeometryV2 x d n hn) (e : SC07CohomologyEquivs x d n hn) : Prop :=
  ∀ k, (e k).symm.toLinearMap =
    inducedCohomologyMap (V := VO) (W := VF) dO dF hO hF (B G) (HB G) k
def SC07ForwardDeck (e : SC07CohomologyEquivs x d n hn) : Prop :=
  ∀ k, (e k).toLinearMap.comp (filledDeckH x d n hn k) =
    (ordinaryDeckH x d n hn k).comp (e k).toLinearMap
def SC07InverseDeck (e : SC07CohomologyEquivs x d n hn) : Prop :=
  ∀ k, (e k).symm.toLinearMap.comp (ordinaryDeckH x d n hn k) =
    (filledDeckH x d n hn k).comp (e k).symm.toLinearMap

/- A single actual collar-push seed determines every field, so the canonical
packet cannot carry mutually incompatible maps, operators or quotient data. -/
set_option backward.isDefEq.respectTransparency true in
structure SC07Data (seed : Type := ActualPushGeometryV2 x d n hn) where
  pushGeometry : seed

namespace SC07Data
variable {x d n hn} (S : SC07Data x d n hn)

def a (_S : SC07Data x d n hn) : SC07RestrictMaps x d n hn := restrictionA x d n hn
theorem a_exact : (SC07Data.a S) = restrictionA x d n hn := rfl
def b : SC07ExtendMaps x d n hn := extensionB x d n hn S.pushGeometry
theorem b_exact : (SC07Data.b S) = extensionB x d n hn S.pushGeometry := rfl

def KF : SC07FilledLaw x d n hn (SC07Data.a S) (SC07Data.b S) := filledSourceOperator x d n hn S.pushGeometry
def KM : SC07OrdinaryLaw x d n hn (SC07Data.a S) (SC07Data.b S) := ordinarySourceOperatorV2 x d n hn S.pushGeometry

def equivalence : SC07CohomologyEquivs x d n hn := filledOrdinaryEquiv x d n hn S.pushGeometry
theorem forward_exact : SC07ForwardExact x d n hn (SC07Data.equivalence S) :=
  filledOrdinaryEquiv_forward x d n hn S.pushGeometry
theorem inverse_exact : SC07InverseExact x d n hn S.pushGeometry (SC07Data.equivalence S) := fun _ => rfl
theorem deck_forward : SC07ForwardDeck x d n hn (SC07Data.equivalence S) :=
  filledOrdinaryEquiv_deck x d n hn S.pushGeometry
theorem deck_inverse : SC07InverseDeck x d n hn (SC07Data.equivalence S) :=
  filledOrdinaryEquiv_symm_deck x d n hn S.pushGeometry
end SC07Data

def sc07DataFrom (G : ActualPushGeometryV2 x d n hn) : SC07Data x d n hn := ⟨G⟩

def sc07Data : SC07Data x d n hn := sc07DataFrom x d n hn (actualPushGeometryV2 x d n hn)

#print axioms filledOrdinaryEquiv
#print axioms SC07Data.KF
#print axioms SC07Data.KM
#print axioms SC07Data.inverse_exact
#print axioms SC07Data.deck_inverse
#print axioms sc07Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
