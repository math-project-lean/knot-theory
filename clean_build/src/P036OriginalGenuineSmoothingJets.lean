import P036FiniteMatrixGraphAssembly
import P036OriginalDeckMatrixReadback

/-! Full finite-jet convergence of the actual E03 -> compact cutoff ->
original E07 finite deck average -> genuine Hodge projection chain.
The source of the limiting graph is the SAME original genuine compact
native core coefficient. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalGenuineSmoothingJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeInvariantSmoothing NativeChartWeakJets
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection
open KnotHolonomy.P036OriginalNativeDeckMatrices
open KnotHolonomy.P036OriginalDeckMatrixReadback
open KnotHolonomy.P036FiniteMatrixGraphAssembly
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable [T2Space (Completion.Ambient d)]
variable (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (i : OriginalNativeChart S) (C : Set (NativeE 4)) (hC : IsCompact C)
  (hCU : C ⊆ (originalNativeAtlas S).domain i) (m : ℕ)
variable (s : ActualNativeCores.SelfDual (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) Ra H)
variable (hs : s.val ∈ NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i C)
variable (rho : NativeE 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i)
local instance : NeZero (originalNativeOrder S i) :=
  ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)⟩

def localStage : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i C :=
  ⟨s.val, hs⟩

def localOrderedStage : NativeCompactTestStages.nativeChartStage Ro.toNativeLinearTransport i C :=
  orderedStage (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
    Ra Ro i C (localStage S H Ra i C s hs)

def sourceCoefficientCore (w : Fin 2 → NativeE 4) : SchwartzGraphCore 4 3 m :=
  compactGraphCore 4 3 m
    (coefficientField Ro i w 1 C hC hCU (localOrderedStage S H Ra Ro i C s hs))
    (coefficientField_smooth Ro i w 1 C hC hCU (localOrderedStage S H Ra Ro i C s hs))
    (coefficientField_compact Ro i w 1 C hC hCU (localOrderedStage S H Ra Ro i C s hs))

@[simp] theorem sourceCoefficientCore_value (w : Fin 2 → NativeE 4) (x : NativeE 4) :
    schwartzReadout 4 3 m (sourceCoefficientCore S H Ra Ro i C hC hCU m s hs w) x =
      alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w (s.val.val i x) := by
  simp only [sourceCoefficientCore, compactGraphCore_readout, coefficientField_value, one_smul]
  rfl

def coefficientApprox (j : ℕ) (k : Fin 2 → Fin 4) : SchwartzGraphCore 4 3 m :=
  nativeCoefficientDiagonal Ro i
    (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l)) 1 C hC hCU m
    (localOrderedStage S H Ra Ro i C s hs) j

def coefficientSource (k : Fin 2 → Fin 4) : SchwartzGraphCore 4 3 m :=
  sourceCoefficientCore S H Ra Ro i C hC hCU m s hs
    (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l))

theorem coefficientApprox_tendsto (k : Fin 2 → Fin 4) :
    Tendsto
      (fun j => (coefficientApprox S H Ra Ro i C hC hCU m s hs j k :
        SchwartzGraphCompletion 4 3 m)) atTop
      (𝓝 (coefficientSource S H Ra Ro i C hC hCU m s hs k : SchwartzGraphCompletion 4 3 m)) :=
  compactDiagonal_tendsto 4 3 m
    (coefficientField Ro i
      (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l)) 1 C hC hCU
      (localOrderedStage S H Ra Ro i C s hs))
    (coefficientField_smooth Ro i
      (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l)) 1 C hC hCU
      (localOrderedStage S H Ra Ro i C s hs))
    (coefficientField_compact Ro i
      (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l)) 1 C hC hCU
      (localOrderedStage S H Ra Ro i C s hs))

/-- Generated compact matrices on one fixed finite deck-orbit support. -/
def generatedCore (w : Fin 2 → NativeE 4) (f : (Fin 2 → Fin 4) → SchwartzGraphCore 4 3 m) :
    SchwartzGraphCore 4 3 m :=
  matrixFieldCore S i
    (fun l : ZMod (originalNativeOrder S i) × (Fin 2 → Fin 4) => l.1) 3 3 m
    (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho))
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (fun l => genuineDeckBlock S H i l.1 l.2 w rho)
    (fun l => genuineDeckBlock_tsupport S H i l.1 l.2 w rho hrhoK hrhoU)
    (fun l => genuineDeckBlock_smooth S H i l.1 l.2 w rho hrho hrhoK hrhoU)
    (fun l => f l.2)

theorem generatedCore_value (w : Fin 2 → NativeE 4)
    (f : (Fin 2 → Fin 4) → SchwartzGraphCore 4 3 m) (x : NativeE 4) :
    schwartzReadout 4 3 m (generatedCore S H i m rho hrho hrhoK hrhoU w f) x =
      (∑ g : ZMod (originalNativeOrder S i), ∑ k : Fin 2 → Fin 4,
        genuineDeckBlock S H i g k w rho x
          (schwartzReadout 4 3 m (f k) (originalNativeDeck S i g x))) := by
  change (∑ l : ZMod (originalNativeOrder S i) × (Fin 2 → Fin 4),
      genuineDeckBlock S H i l.1 l.2 w rho x
        (schwartzReadout 4 3 m (f l.2) (originalNativeDeck S i l.1 x))) = _
  exact Fintype.sum_prod_type _

def genuineCoefficientCore (w : Fin 2 → NativeE 4) (j : ℕ) : SchwartzGraphCore 4 3 m :=
  generatedCore S H i m rho hrho hrhoK hrhoU w
    (coefficientApprox S H Ra Ro i C hC hCU m s hs j)

/-- Full pointwise equality with the actual original E03/E07 tensor chain. -/
theorem genuineCoefficientCore_value (w : Fin 2 → NativeE 4) (j : ℕ) (x : NativeE 4) :
    schwartzReadout 4 3 m
      (genuineCoefficientCore S H Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU w j) x =
      alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w
        (genuineDiagonal (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) H Ra Ro i C hC hCU m
          (localStage S H Ra i C s hs) rho j x) := by
  rw [genuineCoefficientCore, generatedCore_value]
  exact genuineDiagonal_matrix_readback S H Ra i Ro C hC hCU m
    (localStage S H Ra i C s hs) w rho j x

theorem decodedSource_eq :
    decodedTensor S i
      (fun k x => schwartzReadout 4 3 m (coefficientSource S H Ra Ro i C hC hCU m s hs k) x) =
        s.val.val i := by
  funext x
  unfold decodedTensor coefficientSource
  simp only [sourceCoefficientCore_value]
  change (∑ k : Fin 2 → Fin 4,
    nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2 i k
      (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i
        (s.val.val i x (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l))))) = _
  exact coefficient_reconstruct (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) i (s.val.val i x)

include hrho in
theorem generatedSource_eq (hrho1 : ∀ x ∈ C, rho x = 1) (w : Fin 2 → NativeE 4) :
    generatedCore S H i m rho hrho hrhoK hrhoU w
      (coefficientSource S H Ra Ro i C hC hCU m s hs) =
        sourceCoefficientCore S H Ra Ro i C hC hCU m s hs w := by
  apply SchwartzMap.ext
  intro x
  change schwartzReadout 4 3 m
    (generatedCore S H i m rho hrho hrhoK hrhoU w
      (coefficientSource S H Ra Ro i C hC hCU m s hs)) x =
    schwartzReadout 4 3 m (sourceCoefficientCore S H Ra Ro i C hC hCU m s hs w) x
  rw [generatedCore_value, genuineDeckMatrix_readback S H Ra i,
    decodedSource_eq, sourceCoefficientCore_value]
  have hfix := P036OriginalSmoothingSourceLimit.genuine_chain_limit_same_source
    (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
    Ra H s i C hs rho hrho1
  exact congrArg (fun f => alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) i w (f x)) hfix

/-- Every finite ordinary derivative of the ACTUAL full-chart genuine
approximant converges to the SAME original native coefficient. The compact
matrix hypotheses and finite deck action have all been constructed. -/
theorem genuineCoefficientCore_tendsto (hrho1 : ∀ x ∈ C, rho x = 1)
    (w : Fin 2 → NativeE 4) :
    Tendsto
      (fun j => (genuineCoefficientCore S H Ra Ro i C hC hCU m s hs
        rho hrho hrhoK hrhoU w j : SchwartzGraphCompletion 4 3 m))
      atTop
      (𝓝 (sourceCoefficientCore S H Ra Ro i C hC hCU m s hs w :
        SchwartzGraphCompletion 4 3 m)) := by
  have ht := matrixFieldCore_tendsto S i
    (fun l : ZMod (originalNativeOrder S i) × (Fin 2 → Fin 4) => l.1) 3 3 m
    (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho))
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (fun l => genuineDeckBlock S H i l.1 l.2 w rho)
    (fun l => genuineDeckBlock_tsupport S H i l.1 l.2 w rho hrhoK hrhoU)
    (fun l => genuineDeckBlock_smooth S H i l.1 l.2 w rho hrho hrhoK hrhoU)
    (fun j l => coefficientApprox S H Ra Ro i C hC hCU m s hs j l.2)
    (fun l => coefficientSource S H Ra Ro i C hC hCU m s hs l.2)
    (fun l => coefficientApprox_tendsto S H Ra Ro i C hC hCU m s hs l.2)
  change Tendsto
    (fun j => (genuineCoefficientCore S H Ra Ro i C hC hCU m s hs
      rho hrho hrhoK hrhoU w j : SchwartzGraphCompletion 4 3 m))
    atTop (𝓝 (generatedCore S H i m rho hrho hrhoK hrhoU w
      (coefficientSource S H Ra Ro i C hC hCU m s hs) : SchwartzGraphCompletion 4 3 m)) at ht
  rw [generatedSource_eq S H Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU hrho1 w] at ht
  exact ht

#print axioms genuineCoefficientCore_value
#print axioms generatedSource_eq
#print axioms genuineCoefficientCore_tendsto
end KnotHolonomy.P036OriginalGenuineSmoothingJets

