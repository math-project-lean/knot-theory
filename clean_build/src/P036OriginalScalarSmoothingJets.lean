import P036FiniteMatrixGraphAssembly
import P036OriginalDeckMatrixReadback
import P036OriginalScalarSourceLimit

/-! Finite-jet convergence of the ACTUAL rank-zero E03 coefficient
diagonal followed by the original E07 finite scalar deck average.
The limit is the same original chart-stage coefficient. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalScalarSmoothingJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeInvariantSmoothing NativeChartWeakJets
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection P036OriginalScalarSmoothing
open KnotHolonomy.P036OriginalNativeDeckMatrices
open KnotHolonomy.P036OriginalDeckMatrixReadback
open KnotHolonomy.P036FiniteMatrixGraphAssembly
open KnotHolonomy.P036OriginalScalarSourceLimit
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable [T2Space (Completion.Ambient d)]
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 0)
variable (i : OriginalNativeChart S) (C : Set (NativeE 4)) (hC : IsCompact C)
  (hCU : C ⊆ (originalNativeAtlas S).domain i) (m : ℕ)
variable (s : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i C)
variable (rho : NativeE 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i)
local instance : NeZero (originalNativeOrder S i) :=
  ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)⟩

def sourceCoefficientCore : SchwartzGraphCore 4 3 m :=
  compactGraphCore 4 3 m
    (coefficientField R0 i (fun j => Fin.elim0 j) 1 C hC hCU s)
    (coefficientField_smooth R0 i (fun j => Fin.elim0 j) 1 C hC hCU s)
    (coefficientField_compact R0 i (fun j => Fin.elim0 j) 1 C hC hCU s)

@[simp] theorem sourceCoefficientCore_value (x : NativeE 4) :
    schwartzReadout 4 3 m (sourceCoefficientCore S R0 i C hC hCU m s) x =
      Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i (scalarSource S R0 i C s x) := by
  simp only [sourceCoefficientCore, compactGraphCore_readout, coefficientField_value, one_smul]
  rfl

def coefficientApprox (j : ℕ) : SchwartzGraphCore 4 3 m :=
  nativeCoefficientDiagonal R0 i (fun t => Fin.elim0 t) 1 C hC hCU m s j

theorem coefficientApprox_tendsto :
    Tendsto
      (fun j => (coefficientApprox S R0 i C hC hCU m s j : SchwartzGraphCompletion 4 3 m))
      atTop
      (𝓝 (sourceCoefficientCore S R0 i C hC hCU m s : SchwartzGraphCompletion 4 3 m)) :=
  compactDiagonal_tendsto 4 3 m
    (coefficientField R0 i (fun j => Fin.elim0 j) 1 C hC hCU s)
    (coefficientField_smooth R0 i (fun j => Fin.elim0 j) 1 C hC hCU s)
    (coefficientField_compact R0 i (fun j => Fin.elim0 j) 1 C hC hCU s)

def generatedCore (f : SchwartzGraphCore 4 3 m) : SchwartzGraphCore 4 3 m :=
  matrixFieldCore S i (fun g : ZMod (originalNativeOrder S i) => g) 3 3 m
    (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho))
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (fun g => scalarDeckBlock S i g rho)
    (fun g => scalarDeckBlock_tsupport S i g rho hrhoK hrhoU)
    (fun g => scalarDeckBlock_smooth S i g rho hrho hrhoK hrhoU)
    (fun _ => f)

theorem generatedCore_value (f : SchwartzGraphCore 4 3 m) (x : NativeE 4) :
    schwartzReadout 4 3 m (generatedCore S i m rho hrho hrhoK hrhoU f) x =
      ∑ g : ZMod (originalNativeOrder S i), scalarDeckBlock S i g rho x
        (schwartzReadout 4 3 m f (originalNativeDeck S i g x)) := rfl

def scalarCoefficientCore (j : ℕ) : SchwartzGraphCore 4 3 m :=
  generatedCore S i m rho hrho hrhoK hrhoU
    (coefficientApprox S R0 i C hC hCU m s j)

/-- The actual graph function is the literal scalar average, pointwise,
including its extension by zero outside the full native chart. -/
theorem scalarCoefficientCore_value (j : ℕ) (x : NativeE 4) (w : Fin 0 → NativeE 4) :
    schwartzReadout 4 3 m
      (scalarCoefficientCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) x =
      Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i
        (scalarDiagonal (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) R0 i C hC hCU m s rho j x w) := by
  rw [scalarCoefficientCore, generatedCore_value]
  exact scalarDiagonal_matrix_readback S i R0 C hC hCU m s rho j x w

theorem generatedSource_eq (hrho1 : ∀ x ∈ C, rho x = 1) :
    generatedCore S i m rho hrho hrhoK hrhoU
      (sourceCoefficientCore S R0 i C hC hCU m s) =
        sourceCoefficientCore S R0 i C hC hCU m s := by
  apply SchwartzMap.ext
  intro x
  change schwartzReadout 4 3 m
    (generatedCore S i m rho hrho hrhoK hrhoU
      (sourceCoefficientCore S R0 i C hC hCU m s)) x =
    schwartzReadout 4 3 m (sourceCoefficientCore S R0 i C hC hCU m s) x
  rw [generatedCore_value, scalarDeckMatrix_readback S i]
  simp only [sourceCoefficientCore_value, LinearIsometryEquiv.symm_apply_apply]
  exact congrArg (fun f => Geometry.GG37.nativeColour (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) i (f x))
      (scalarChain_fixes S R0 i C s rho hrho1)

/-- Simultaneous convergence of ALL finite classical derivatives of the
actual scalar E03/E07 chain to the same original compact chart stage. -/
theorem scalarCoefficientCore_tendsto (hrho1 : ∀ x ∈ C, rho x = 1) :
    Tendsto
      (fun j => (scalarCoefficientCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j :
        SchwartzGraphCompletion 4 3 m)) atTop
      (𝓝 (sourceCoefficientCore S R0 i C hC hCU m s : SchwartzGraphCompletion 4 3 m)) := by
  have ht := matrixFieldCore_tendsto S i
    (fun g : ZMod (originalNativeOrder S i) => g) 3 3 m
    (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho))
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (fun g => scalarDeckBlock S i g rho)
    (fun g => scalarDeckBlock_tsupport S i g rho hrhoK hrhoU)
    (fun g => scalarDeckBlock_smooth S i g rho hrho hrhoK hrhoU)
    (fun j _ => coefficientApprox S R0 i C hC hCU m s j)
    (fun _ => sourceCoefficientCore S R0 i C hC hCU m s)
    (fun _ => coefficientApprox_tendsto S R0 i C hC hCU m s)
  change Tendsto
    (fun j => (scalarCoefficientCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j :
      SchwartzGraphCompletion 4 3 m)) atTop
    (𝓝 (generatedCore S i m rho hrho hrhoK hrhoU
      (sourceCoefficientCore S R0 i C hC hCU m s) : SchwartzGraphCompletion 4 3 m)) at ht
  rw [generatedSource_eq S R0 i C hC hCU m s rho hrho hrhoK hrhoU hrho1] at ht
  exact ht

#print axioms scalarCoefficientCore_value
#print axioms generatedSource_eq
#print axioms scalarCoefficientCore_tendsto
end KnotHolonomy.P036OriginalScalarSmoothingJets

