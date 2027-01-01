import P036OriginalGenuineSmoothingJets
import P036OriginalLocalSmoothingStage
import P036OriginalStageEnergyBound

/-! The actual global genuine self-dual E03/E07 approximants converge in
the SAME original all-jet metric norm. Their chart coefficient graphs are
identified with the actual matrix/deck construction, on and off the axis,
and their errors lie in one fixed original compact native test stage. -/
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
namespace KnotHolonomy.P036OriginalGenuineSmoothingConvergence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages NativeCompactMultipliers
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection P036OriginalStageSupport
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalLocalSmoothingCore
open KnotHolonomy.P036OriginalLocalSmoothingStage
open KnotHolonomy.P036OriginalStageOrdinaryJets
open KnotHolonomy.P036OriginalStageEnergyBound
open KnotHolonomy.P036OriginalTargetSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable [T2Space (Completion.Ambient d)]
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (i : OriginalNativeChart S) (C : Set (NativeE 4)) (hC : IsCompact C)
  (hCU : C ⊆ (originalNativeAtlas S).domain i) (m : ℕ)
variable (s : SelfDualCore S hS Ra)
  (hs : s.val ∈ nativeChartStage Ra.toNativeLinearTransport i C)
variable (rho : NativeE 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i)
  (hrho1 : ∀ x ∈ C, rho x = 1)
local notation "A" => originalNativeAtlas S
local notation "V" => OriginalNativeColour S
local notation "B" => originalNativeAdjoint S
local notation "H" => hodge S hS
local notation "Q" => deckOrbitSupport (originalNativeAtlas S) i (tsupport rho)
local notation "hQ" => deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU
local notation "hQU" => deckOrbitSupport_subset (originalNativeAtlas S) i (tsupport rho) hrhoU

def sourceAlternatingStage : nativeChartStage Ra.toNativeLinearTransport i C := ⟨s.val,hs⟩

def approximateStage (j : ℕ) : nativeChartStage Ro.toNativeLinearTransport i Q :=
  orderedStage A V B Ra Ro i Q
    (originalSmoothingStage S hS Ra Ro i C hC hCU m
      (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j)

def sourceOrderedStage : nativeChartStage Ro.toNativeLinearTransport i Q :=
  orderedStage A V B Ra Ro i Q
    (liftStage Ra.toNativeLinearTransport i
      (source_subset_common_orbit («A» := originalNativeAtlas S) i rho C hrho1 hrhoU)
      (sourceAlternatingStage S hS Ra i C s hs))

include hS

@[simp] theorem approximateStage_core (j : ℕ) :
    (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j).val =
      OriginalActualQuotients.orderedSelfDualInclusion S Ra Ro H
        (originalSmoothingCore S hS Ra Ro i C hC hCU m
          (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j) := rfl

@[simp] theorem sourceOrderedStage_core :
    (sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1).val =
      OriginalActualQuotients.orderedSelfDualInclusion S Ra Ro H s := rfl

theorem approximateCoefficient_eq (j : ℕ) (a : Fin 2 → Fin 4) :
    coefficientCore S Ro i Q hQ hQU m
      (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j) a =
      P036OriginalGenuineSmoothingJets.genuineCoefficientCore S H Ra Ro i C hC hCU m s hs
        rho hrho hrhoK hrhoU
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)) j := by
  apply SchwartzMap.ext
  intro x
  change schwartzReadout 4 3 m
      (coefficientCore S Ro i Q hQ hQU m
        (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j) a) x =
    schwartzReadout 4 3 m
      (P036OriginalGenuineSmoothingJets.genuineCoefficientCore S H Ra Ro i C hC hCU m s hs
        rho hrho hrhoK hrhoU (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)) j) x
  refine Eq.trans ?_ (P036OriginalGenuineSmoothingJets.genuineCoefficientCore_value
    S H Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU
      (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)) j x).symm
  simp only [coefficientCore, compactGraphCore_readout, NativeChartWeakJets.coefficientField_value,
    one_smul]
  change Geometry.GG37.nativeColour A V B i
      ((originalSmoothingCore S hS Ra Ro i C hC hCU m
        (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j).val.val i x
          (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l))) =
    Geometry.GG37.nativeColour A V B i
      (genuineDiagonal A V B H Ra Ro i C hC hCU m
        (sourceAlternatingStage S hS Ra i C s hs) rho j x
          (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)))
  have ht : (originalSmoothingCore S hS Ra Ro i C hC hCU m
      (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j).val.val i x =
      genuineDiagonal A V B H Ra Ro i C hC hCU m
        (sourceAlternatingStage S hS Ra i C s hs) rho j x := by
    by_cases hx : x ∈ (A).domain i
    · exact originalSmoothingCore_chart S hS Ra Ro i C hC hCU m
        (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j x hx
    · exact ((originalSmoothingCore S hS Ra Ro i C hC hCU m
        (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j).val.property.2.2.2 i x hx).trans
        (genuineDiagonal_outside A V B H Ra Ro i C hC hCU m
          (sourceAlternatingStage S hS Ra i C s hs) rho j x hx).symm
  exact congrArg (fun T : NativeAlternating 4 2 ASDAdjoint.AdjointModel =>
    Geometry.GG37.nativeColour A V B i
      (T (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)))) ht

theorem sourceCoefficient_eq (a : Fin 2 → Fin 4) :
    coefficientCore S Ro i Q hQ hQU m
      (sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a =
      P036OriginalGenuineSmoothingJets.sourceCoefficientCore S H Ra Ro i C hC hCU m s hs
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)) := by
  apply SchwartzMap.ext
  intro x
  change schwartzReadout 4 3 m
      (coefficientCore S Ro i Q hQ hQU m
        (sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a) x =
    schwartzReadout 4 3 m
      (P036OriginalGenuineSmoothingJets.sourceCoefficientCore S H Ra Ro i C hC hCU m s hs
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l))) x
  refine Eq.trans ?_ (P036OriginalGenuineSmoothingJets.sourceCoefficientCore_value
    S H Ra Ro i C hC hCU m s hs (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)) x).symm
  simp only [coefficientCore, compactGraphCore_readout, NativeChartWeakJets.coefficientField_value,
    one_smul]
  rfl

theorem approximateCoefficient_tendsto (a : Fin 2 → Fin 4) :
    Tendsto
      (fun j => (coefficientCore S Ro i Q hQ hQU m
        (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j) a :
          SchwartzGraphCompletion 4 3 m)) atTop
      (𝓝 (coefficientCore S Ro i Q hQ hQU m
        (sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a :
          SchwartzGraphCompletion 4 3 m)) := by
  let ofCore : SchwartzGraphCore 4 3 m → SchwartzGraphCompletion 4 3 m := fun z => z
  have ha := funext (fun j : ℕ => congrArg ofCore
    (approximateCoefficient_eq S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j a))
  have hb := congrArg ofCore
    (sourceCoefficient_eq S hS Ra Ro i C hC hCU m s hs rho hrhoK hrhoU hrho1 a)
  exact (congrArg₂
    (fun (f : ℕ → SchwartzGraphCompletion 4 3 m) (z : SchwartzGraphCompletion 4 3 m) =>
      Tendsto f atTop (𝓝 z)) ha hb).mpr
    (P036OriginalGenuineSmoothingJets.genuineCoefficientCore_tendsto
      S H Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU hrho1
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)))

include hrho1 in
theorem errorCoefficient_tendsto_zero (a : Fin 2 → Fin 4) :
    Tendsto
      (fun j => (coefficientCore S Ro i Q hQ hQU m
        (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j -
          sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a :
          SchwartzGraphCompletion 4 3 m)) atTop (𝓝 0) := by
  let z : SchwartzGraphCore 4 3 m := coefficientCore S Ro i Q hQ hQU m
    (sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a
  let ofCore : SchwartzGraphCore 4 3 m → SchwartzGraphCompletion 4 3 m := fun y => y
  have h := (approximateCoefficient_tendsto S hS Ra Ro i C hC hCU m s hs
    rho hrho hrhoK hrhoU hrho1 a).sub
      (tendsto_const_nhds (x := (z : SchwartzGraphCompletion 4 3 m)))
  have h0 : Tendsto
      (fun j => (coefficientCore S Ro i Q hQ hQU m
        (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j) a :
          SchwartzGraphCompletion 4 3 m) - (z : SchwartzGraphCompletion 4 3 m))
      atTop (𝓝 0) := by
    simpa only [z, sub_self] using h
  have heq :
      (fun j => (coefficientCore S Ro i Q hQ hQU m
        (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j -
          sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a :
            SchwartzGraphCompletion 4 3 m)) =
      (fun j => (coefficientCore S Ro i Q hQ hQU m
        (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j) a :
          SchwartzGraphCompletion 4 3 m) - (z : SchwartzGraphCompletion 4 3 m)) := by
    funext j
    exact (congrArg ofCore (coefficientCore_sub S Ro i Q hQ hQU m
      (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j)
      (sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1) a)).trans
      (UniformSpace.Completion.coe_sub
        (coefficientCore S Ro i Q hQ hQU m
          (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j) a) z)
  exact (congrArg
    (fun f : ℕ → SchwartzGraphCompletion 4 3 m => Tendsto f atTop (𝓝 0)) heq).mpr h0

theorem errorStage_core (j : ℕ) :
    (approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j -
      sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1).val =
      OriginalActualQuotients.orderedSelfDualInclusion S Ra Ro H
        (originalSmoothingCore S hS Ra Ro i C hC hCU m
          (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j - s) := by
  have hv := congrArg₂
    (fun (u v : P036OriginalNativePhysicalCore.OriginalCore S 2 Ro) => u - v)
    (approximateStage_core S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j)
    (sourceOrderedStage_core S hS Ra Ro i C s hs rho hrhoU hrho1)
  refine hv.trans ?_
  apply Subtype.ext
  funext k x
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

include hrho1 in
/-- Every finite original reference-covariant jet of the actual global
genuine approximant converges in the original metric/measure norm. -/
theorem genuine_ordered_inner_tendsto_zero :
    Tendsto
      (fun j => (orderedForm S hS m 2 Ro).inner
        (OriginalActualQuotients.orderedSelfDualInclusion S Ra Ro H
          (originalSmoothingCore S hS Ra Ro i C hC hCU m
            (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j - s))
        (OriginalActualQuotients.orderedSelfDualInclusion S Ra Ro H
          (originalSmoothingCore S hS Ra Ro i C hC hCU m
            (sourceAlternatingStage S hS Ra i C s hs) rho hrho hrhoK hrhoU j - s)))
      atTop (𝓝 0) := by
  have h := stageInner_tendsto_zero S hS Ro i Q hQ hQU m
    (fun j => approximateStage S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU j -
      sourceOrderedStage S hS Ra Ro i C s hs rho hrhoU hrho1)
    (errorCoefficient_tendsto_zero S hS Ra Ro i C hC hCU m s hs
      rho hrho hrhoK hrhoU hrho1)
  have heq := funext (fun j : ℕ => congrArg
    (fun u : P036OriginalNativePhysicalCore.OriginalCore S 2 Ro =>
      (orderedForm S hS m 2 Ro).inner u u)
    (errorStage_core S hS Ra Ro i C hC hCU m s hs rho hrho hrhoK hrhoU hrho1 j))
  exact (congrArg (fun f : ℕ → ℝ => Tendsto f atTop (𝓝 0)) heq).mp h

#print axioms approximateCoefficient_eq
#print axioms errorCoefficient_tendsto_zero
#print axioms genuine_ordered_inner_tendsto_zero
end KnotHolonomy.P036OriginalGenuineSmoothingConvergence

