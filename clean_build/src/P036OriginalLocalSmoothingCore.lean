import P036NativeChartGlobalization
import P036OriginalGenuineCutoffCore
import P036OriginalSmoothingProjection

/-! Actual E03/E07 local approximants are globalized on the unchanged
original atlas. The old I13 alternation/projection is reused with exactly
one factor 1/2, preserving the local genuine self-dual tensor verbatim. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalLocalSmoothingCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036NativeChartGlobalization
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalGenuineCutoffCore
open NativeInvariantSmoothing NativeCompactTestStages
open P036OriginalSmoothingProjection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local notation "A" => originalNativeAtlas S
local notation "V" => OriginalNativeColour S
local notation "B" => originalNativeAdjoint S
local notation "W" => ASDAdjoint.AdjointModel
local notation "H" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
variable (i : OriginalNativeChart S) (f : Model 4 → NativeAlternating 4 2 W)
  (hSmooth : ContDiffOn ℝ ∞ f (originalNativeDomain S i))
  (hDeck : ∀ (g : ZMod (originalNativeOrder S i)) (x : Model 4),
    x ∈ originalNativeDomain S i → f (originalNativeDeck S i g x) = Ra.deck i g x (f x))
  (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ originalNativeDomain S i)
  (hSupport : tsupport f ⊆ Q)

def orderedLocal (x : Model 4) : NativeOrdered 4 2 W := (f x).toContinuousMultilinearMap

include hSmooth in
theorem orderedLocal_smooth : ContDiffOn ℝ ∞ (orderedLocal f) ((A).domain i) := by
  let J : NativeAlternating 4 2 W →L[ℝ] NativeOrdered 4 2 W :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  change ContDiffOn ℝ ∞ (fun x => J (f x)) (originalNativeDomain S i)
  exact J.contDiff.comp_contDiffOn hSmooth

include hDeck in
theorem orderedLocal_deck (g : ZMod (originalNativeOrder S i)) (x : Model 4)
    (hx : x ∈ (A).domain i) :
    orderedLocal f (originalNativeDeck S i g x) = Ro.deck i g x (orderedLocal f x) := by
  apply ContinuousMultilinearMap.ext
  intro v
  change f (originalNativeDeck S i g x) v = (Ro.deck i g x (f x).toContinuousMultilinearMap) v
  rw [hDeck g x hx]
  exact (Ra.deck_apply i g x hx (f x) v).trans
    (Ro.deck_apply i g x hx (f x).toContinuousMultilinearMap v).symm

include hSupport in
theorem orderedLocal_support : tsupport (orderedLocal f) ⊆ Q := by
  apply Set.Subset.trans (closure_mono ?_) hSupport
  intro x hx
  change (f x).toContinuousMultilinearMap ≠ 0 at hx
  change f x ≠ 0
  intro hf
  exact hx (by rw [hf]; rfl)

def orderedGlobalCore : OriginalCore S 2 Ro :=
  globalCore S Ro i (orderedLocal f) (orderedLocal_smooth S i f hSmooth)
    (orderedLocal_deck S Ra Ro i f hDeck) Q hQ hQU (orderedLocal_support f Q hSupport)

def genuineGlobalCore : SelfDualCore S hS Ra :=
  (1 / 2 : ℝ) • KnotHolonomy.P007I13.TargetProjection.selfDualCore Ro Ra H
    (KnotHolonomy.P036OriginalNativeHodgeLawsData.laws S hS Ra)
    (orderedGlobalCore S Ra Ro i f hSmooth hDeck Q hQ hQU hSupport)

@[simp] theorem genuineGlobalCore_value (j : OriginalNativeChart S) (x : Model 4) :
    (genuineGlobalCore S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val.val j x =
      (1 / 2 : ℝ) • nativeSelfDualProjection A V H j x
        (realAlternationLinear 4 2 W
          ((orderedGlobalCore S Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val j x)) := rfl

theorem genuineGlobalCore_chart
    (hFixed : ∀ x ∈ (A).domain i, (H).star i x (f x) = f x)
    (x : Model 4) (hx : x ∈ (A).domain i) :
    (genuineGlobalCore S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val.val i x = f x := by
  let U : NativeAlternating (A).dimension 2 (V i) := f x
  have hU : (H).star i x U = U := hFixed x hx
  rw [genuineGlobalCore_value]
  have hval := globalCore_chart S Ro i (orderedLocal f) (orderedLocal_smooth S i f hSmooth)
    (orderedLocal_deck S Ra Ro i f hDeck) Q hQ hQU (orderedLocal_support f Q hSupport) x hx
  change (orderedGlobalCore S Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val i x =
    U.toContinuousMultilinearMap at hval
  rw [hval]
  change (1 / 2 : ℝ) • nativeSelfDualProjectionCLM A V H i x
    (realAlternationLinear 4 2 W U.toContinuousMultilinearMap) = U
  rw [← map_smul, half_realAlternation_of_twoForm]
  change (1 / 2 : ℝ) • (U + (H).star i x U) = U
  rw [hU, ← two_smul ℝ, smul_smul]
  norm_num

theorem genuineGlobalCore_zero (j : OriginalNativeChart S) (x : Model 4)
    (hz : (orderedGlobalCore S Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val j x = 0) :
    (genuineGlobalCore S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val.val j x = 0 := by
  rw [genuineGlobalCore_value, hz, map_zero]
  change (1 / 2 : ℝ) • nativeSelfDualProjectionCLM A V H j x 0 = 0
  rw [map_zero]
  change (1 / 2 : ℝ) • (0 : NativeAlternating 4 2 W) = 0
  apply ContinuousAlternatingMap.ext
  intro v
  change (1 / 2 : ℝ) • (0 : ASDAdjoint.AdjointModel) = 0
  exact _root_.smul_zero (1 / 2 : ℝ)

/-- Compact test-stage membership is retained through the literal I13
projection, with exactly the same chosen local compact support. -/
def genuineGlobalStage : nativeChartStage Ra.toNativeLinearTransport i Q := by
  let t := globalStage S Ro i (orderedLocal f) (orderedLocal_smooth S i f hSmooth)
    (orderedLocal_deck S Ra Ro i f hDeck) Q hQ hQU (orderedLocal_support f Q hSupport)
  refine ⟨(genuineGlobalCore S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val, ?_⟩
  constructor
  · intro x hx
    exact genuineGlobalCore_zero S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport i x
      (t.property.1 x hx)
  · intro j x hx hp
    exact genuineGlobalCore_zero S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport j x
      (t.property.2 j x hx hp)

@[simp] theorem genuineGlobalStage_val :
    (genuineGlobalStage S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val =
      (genuineGlobalCore S hS Ra Ro i f hSmooth hDeck Q hQ hQU hSupport).val := rfl

/-- The actual original E03 coefficient diagonal and original E07 finite
deck average, with the actual original signed Hodge producer. -/
def originalSmoothingCore
    (K : Set (Model 4)) (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (m : ℕ) (a : nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : Model 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ (A).domain i) (j : ℕ) :
    SelfDualCore S hS Ra := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  exact genuineGlobalCore S hS Ra Ro i
    (genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j)
    (genuineDiagonal_smooth A V B H Ra Ro i K hK hKU m a rho hrho j)
    (genuineDiagonal_deck A V B H Ra Ro
      (KnotHolonomy.P036OriginalNativeHodgeLawsData.laws S hS Ra)
      i K hK hKU m a rho j)
    (deckOrbitSupport A i (tsupport rho))
    (deckOrbitSupport_compact A i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset A i (tsupport rho) hrhoU)
    (genuineDiagonal_tsupport A V B H Ra Ro i K hK hKU m a rho hrhoK hrhoU j)

theorem originalSmoothingCore_chart
    (K : Set (Model 4)) (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (m : ℕ) (a : nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : Model 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ (A).domain i) (j : ℕ)
    (x : Model 4) (hx : x ∈ (A).domain i) :
    letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
    (originalSmoothingCore S hS Ra Ro i K hK hKU m a rho hrho hrhoK hrhoU j).val.val i x =
      genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  exact genuineGlobalCore_chart S hS Ra Ro i
    (genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j)
    (genuineDiagonal_smooth A V B H Ra Ro i K hK hKU m a rho hrho j)
    (genuineDiagonal_deck A V B H Ra Ro
      (KnotHolonomy.P036OriginalNativeHodgeLawsData.laws S hS Ra)
      i K hK hKU m a rho j)
    (deckOrbitSupport A i (tsupport rho))
    (deckOrbitSupport_compact A i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset A i (tsupport rho) hrhoU)
    (genuineDiagonal_tsupport A V B H Ra Ro i K hK hKU m a rho hrhoK hrhoU j)
    (genuineDiagonal_star A V B H Ra Ro i K hK hKU m a rho j) x hx

#print axioms genuineGlobalCore_chart
#print axioms genuineGlobalStage
#print axioms originalSmoothingCore
#print axioms originalSmoothingCore_chart
end KnotHolonomy.P036OriginalLocalSmoothingCore
