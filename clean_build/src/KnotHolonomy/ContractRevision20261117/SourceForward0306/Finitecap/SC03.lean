import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualCompactGlobalStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualRetainedPositiveGammaTrace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03NativeFirstWedgeLeibnizAllSplits
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03OriginalMiddleConvention
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "Top" => actualCompactNativeTopForms x d n hn
local notation "D" => capComplexDLinear x d n hn
local notation "W₃" => firstPairingWedge₃ x d n hn
local notation "W₄" => firstPairingWedge₄ x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)
local notation "S" => retainedSupport x d n hn
local notation "J" => retainedConj x d n hn
local notation "conjC" => Complex.conjCLE.toContinuousLinearMap

/-- Compact native Stokes, the actual positive deck (in its retained
covariant inverse-base convention), and the normalized FIRST wedges
used in the mixed quotient pairings. All operations are on SAME030. -/
structure SC03Data where
  compactStokes (a : Forms 3) (ha : IsCompact (S 3 a)) :
    ∃ hD : IsCompact (actualTopFormSupport x d n hn (D 3 a)),
      T ⟨D 3 a,hD⟩ = 0
  positiveBasePullbackMatches (a : Top) :
    T (actualPositiveCompactPullback x d n hn a) = T a
  positiveDeckMatches (a : Top) :
    T (actualPositiveGammaCompact x d n hn a) = T a
  conjugationD (k : ℕ) (a : Forms k) : D k (J k a) = J (k+1) (D k a)
  conjugationTrace (a : Top) : T (retainedCompactConj x d n hn a) = conjC (T a)
  conjugationWedge (p : Fin 5) (a : Forms p.val) (b : Forms (4-p.val)) :
    J 4 (W₄ p a b) = W₄ p (J p.val a) (J (4-p.val) b)
  wedge₃_support (p : Fin 4) (a : Forms p.val) (b : Forms (3-p.val)) :
    S 3 (W₃ p a b) ⊆ S p.val a ∩ S (3-p.val) b
  wedge₄_support (p : Fin 5) (a : Forms p.val) (b : Forms (4-p.val)) :
    S 4 (W₄ p a b) ⊆ S p.val a ∩ S (4-p.val) b
  firstLeibniz (p : Fin 4) (a : Forms p.val) (b : Forms (3-p.val)) :
    D 3 (W₃ p a b) =
      W₄ p.succ (D p.val a)
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (show 3-p.val = 4-p.succ.val by
          change 3-p.val = 4-(p.val+1)
          omega)) b) +
      (-1 : ℂ) ^ p.val • W₄ p.castSucc a
        (cast (congrArg (fun j : ℕ => (↥(Forms j) : Type)) (show (3-p.val)+1 = 4-p.castSucc.val by
          change (3-p.val)+1 = 4-p.val
          have hp := p.isLt
          omega))
          (D (3-p.val) b))

def actualSC03 : SC03Data x d n hn where
  compactStokes := actualGlobalNativeStokes x d n hn
  positiveBasePullbackMatches := actualTplus_positiveDeck x d n hn
  positiveDeckMatches := actualPositiveGammaCompact_trace x d n hn
  conjugationD := retainedD_conj x d n hn
  conjugationTrace := actualTplus_conj x d n hn
  conjugationWedge := firstPairingWedge₄_conj x d n hn
  wedge₃_support := firstPairingWedge₃_support x d n hn
  wedge₄_support := firstPairingWedge₄_support x d n hn
  firstLeibniz := firstPairingWedge_Leibniz x d n hn

#print axioms actualSC03
end KnotHolonomy.ContractRevision20261117.SourceForward0306
