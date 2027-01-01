import P036NativeChartGlobalization
import P036OriginalScalarSmoothing

/-! The literal original scalar E03/E07 local diagonal globalized as an
actual full-native compact rank-zero core, on the same fixed deck-orbit
support and with exact full-chart readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalScalarLocalSmoothingCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages P036OriginalSmoothingProjection P036OriginalScalarSmoothing
open KnotHolonomy.P036NativeChartGlobalization
open KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 0)
variable (i : OriginalNativeChart S) (C : Set (NativeE 4)) (hC : IsCompact C)
  (hCU : C ⊆ (originalNativeAtlas S).domain i) (m : ℕ)
variable (s : nativeChartStage R0.toNativeLinearTransport i C)
variable (rho : NativeE 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i)
local notation "A" => originalNativeAtlas S
local notation "V" => OriginalNativeColour S
local notation "B" => originalNativeAdjoint S

def originalScalarSmoothingStage (j : ℕ) :
    letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
    nativeChartStage R0.toNativeLinearTransport i
      (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho)) := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  exact globalStage S R0 i
    (scalarDiagonal A V B R0 i C hC hCU m s rho j)
    (scalarDiagonal_smooth A V B R0 i C hC hCU m s rho hrho j)
    (scalarDiagonal_deck A V B R0 i C hC hCU m s rho j)
    (deckOrbitSupport A i (tsupport rho))
    (deckOrbitSupport_compact A i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset A i (tsupport rho) hrhoU)
    (scalarDiagonal_tsupport A V B R0 i C hC hCU m s rho hrhoK hrhoU j)

def originalScalarSmoothingCore (j : ℕ) : OriginalCore S 0 R0 :=
  (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j).val

@[simp] theorem originalScalarSmoothingStage_val (j : ℕ) :
    (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j).val =
      originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j := rfl

theorem originalScalarSmoothingCore_chart (j : ℕ) (x : NativeE 4)
    (hx : x ∈ originalNativeDomain S i) :
    letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
    (originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j).val i x =
      scalarDiagonal A V B R0 i C hC hCU m s rho j x := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  exact globalCore_chart S R0 i
    (scalarDiagonal A V B R0 i C hC hCU m s rho j)
    (scalarDiagonal_smooth A V B R0 i C hC hCU m s rho hrho j)
    (scalarDiagonal_deck A V B R0 i C hC hCU m s rho j)
    (deckOrbitSupport A i (tsupport rho))
    (deckOrbitSupport_compact A i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset A i (tsupport rho) hrhoU)
    (scalarDiagonal_tsupport A V B R0 i C hC hCU m s rho hrhoK hrhoU j) x hx

#print axioms originalScalarSmoothingCore
#print axioms originalScalarSmoothingCore_chart
end KnotHolonomy.P036OriginalScalarLocalSmoothingCore

