import P036OriginalScalarSmoothingJets
import P036OriginalScalarLocalSmoothingCore
import P036OriginalStageEnergyBound

/-! The ACTUAL global scalar E03/E07 approximants converge in the same
original finite reference-covariant H^m norm and the same full measure. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalScalarSmoothingConvergence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages NativeCompactMultipliers
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection
open P036OriginalScalarSmoothing P036OriginalStageSupport
open KnotHolonomy.P036OriginalScalarLocalSmoothingCore
open KnotHolonomy.P036OriginalStageOrdinaryJets
open KnotHolonomy.P036OriginalStageEnergyBound
open KnotHolonomy.P036OriginalTargetSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable [T2Space (Completion.Ambient d)]
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 0)
variable (i : OriginalNativeChart S) (C : Set (NativeE 4)) (hC : IsCompact C)
  (hCU : C ⊆ (originalNativeAtlas S).domain i) (m : ℕ)
variable (s : nativeChartStage R0.toNativeLinearTransport i C)
variable (rho : NativeE 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i)
  (hrho1 : ∀ x ∈ C, rho x = 1)
local notation "A" => originalNativeAtlas S
local notation "V" => OriginalNativeColour S
local notation "B" => originalNativeAdjoint S
local notation "Q" => deckOrbitSupport (originalNativeAtlas S) i (tsupport rho)
local notation "hQ" => deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU
local notation "hQU" => deckOrbitSupport_subset (originalNativeAtlas S) i (tsupport rho) hrhoU

def sourceStage : nativeChartStage R0.toNativeLinearTransport i Q :=
  liftStage R0.toNativeLinearTransport i
    (source_subset_common_orbit («A» := originalNativeAtlas S) i rho C hrho1 hrhoU) s

include hS in
theorem approximateCoefficient_eq (j : ℕ) (a : Fin 0 → Fin 4) :
    coefficientCore S R0 i Q hQ hQU m
      (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) a =
      P036OriginalScalarSmoothingJets.scalarCoefficientCore S R0 i C hC hCU m s
        rho hrho hrhoK hrhoU j := by
  apply SchwartzMap.ext
  intro x
  change schwartzReadout 4 3 m
      (coefficientCore S R0 i Q hQ hQU m
        (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) a) x =
    schwartzReadout 4 3 m
      (P036OriginalScalarSmoothingJets.scalarCoefficientCore S R0 i C hC hCU m s
        rho hrho hrhoK hrhoU j) x
  refine Eq.trans ?_ (P036OriginalScalarSmoothingJets.scalarCoefficientCore_value
    S R0 i C hC hCU m s rho hrho hrhoK hrhoU j x
      (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l))).symm
  simp only [coefficientCore, compactGraphCore_readout, NativeChartWeakJets.coefficientField_value,
    one_smul]
  change Geometry.GG37.nativeColour A V B i
      ((originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j).val i x
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l))) =
    Geometry.GG37.nativeColour A V B i
      (scalarDiagonal A V B R0 i C hC hCU m s rho j x
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)))
  have ht :
      (originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j).val i x =
        scalarDiagonal A V B R0 i C hC hCU m s rho j x := by
    by_cases hx : x ∈ (A).domain i
    · exact originalScalarSmoothingCore_chart S R0 i C hC hCU m s rho hrho hrhoK hrhoU j x hx
    · exact ((originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j).property.2.2.2 i x hx).trans
        (scalarDiagonal_outside A V B R0 i C hC hCU m s rho j x hx).symm
  exact congrArg (fun T : NativeOrdered 4 0 ASDAdjoint.AdjointModel =>
    Geometry.GG37.nativeColour A V B i
      (T (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l)))) ht

include hS in
theorem sourceCoefficient_eq (a : Fin 0 → Fin 4) :
    coefficientCore S R0 i Q hQ hQU m (sourceStage S R0 i C s rho hrhoU hrho1) a =
      P036OriginalScalarSmoothingJets.sourceCoefficientCore S R0 i C hC hCU m s := by
  apply SchwartzMap.ext
  intro x
  change schwartzReadout 4 3 m
      (coefficientCore S R0 i Q hQ hQU m (sourceStage S R0 i C s rho hrhoU hrho1) a) x =
    schwartzReadout 4 3 m (P036OriginalScalarSmoothingJets.sourceCoefficientCore S R0 i C hC hCU m s) x
  refine Eq.trans ?_ (P036OriginalScalarSmoothingJets.sourceCoefficientCore_value
    S R0 i C hC hCU m s x).symm
  simp only [coefficientCore, compactGraphCore_readout, NativeChartWeakJets.coefficientField_value,
    one_smul]
  change Geometry.GG37.nativeColour A V B i
      (s.val.val i x (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (a l))) =
    Geometry.GG37.nativeColour A V B i (s.val.val i x (fun l => Fin.elim0 l))
  have he : (fun l : Fin 0 => EuclideanSpace.basisFun (Fin 4) ℝ (a l)) =
      (fun l : Fin 0 => Fin.elim0 l) := by funext l; exact Fin.elim0 l
  rw [he]

include hS in
theorem approximateCoefficient_tendsto (a : Fin 0 → Fin 4) :
    Tendsto
      (fun j => (coefficientCore S R0 i Q hQ hQU m
        (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) a :
          SchwartzGraphCompletion 4 3 m)) atTop
      (𝓝 (coefficientCore S R0 i Q hQ hQU m
        (sourceStage S R0 i C s rho hrhoU hrho1) a : SchwartzGraphCompletion 4 3 m)) := by
  let ofCore : SchwartzGraphCore 4 3 m → SchwartzGraphCompletion 4 3 m := fun z => z
  have ha := funext (fun j : ℕ => congrArg ofCore
    (approximateCoefficient_eq S hS R0 i C hC hCU m s rho hrho hrhoK hrhoU j a))
  have hb := congrArg ofCore
    (sourceCoefficient_eq S hS R0 i C hC hCU m s rho hrhoK hrhoU hrho1 a)
  exact (congrArg₂
    (fun (f : ℕ → SchwartzGraphCompletion 4 3 m) (z : SchwartzGraphCompletion 4 3 m) =>
      Tendsto f atTop (𝓝 z)) ha hb).mpr
    (P036OriginalScalarSmoothingJets.scalarCoefficientCore_tendsto
      S R0 i C hC hCU m s rho hrho hrhoK hrhoU hrho1)

include hS hrho1 in
theorem errorCoefficient_tendsto_zero (a : Fin 0 → Fin 4) :
    Tendsto
      (fun j => (coefficientCore S R0 i Q hQ hQU m
        (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j -
          sourceStage S R0 i C s rho hrhoU hrho1) a : SchwartzGraphCompletion 4 3 m))
      atTop (𝓝 0) := by
  let z : SchwartzGraphCore 4 3 m :=
    coefficientCore S R0 i Q hQ hQU m (sourceStage S R0 i C s rho hrhoU hrho1) a
  let ofCore : SchwartzGraphCore 4 3 m → SchwartzGraphCompletion 4 3 m := fun y => y
  have h := (approximateCoefficient_tendsto S hS R0 i C hC hCU m s
    rho hrho hrhoK hrhoU hrho1 a).sub
      (tendsto_const_nhds (x := (z : SchwartzGraphCompletion 4 3 m)))
  have h0 : Tendsto
      (fun j => (coefficientCore S R0 i Q hQ hQU m
        (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) a :
          SchwartzGraphCompletion 4 3 m) - (z : SchwartzGraphCompletion 4 3 m))
      atTop (𝓝 0) := by
    simpa only [z, sub_self] using h
  have heq :
      (fun j => (coefficientCore S R0 i Q hQ hQU m
        (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j -
          sourceStage S R0 i C s rho hrhoU hrho1) a : SchwartzGraphCompletion 4 3 m)) =
      (fun j => (coefficientCore S R0 i Q hQ hQU m
        (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) a :
          SchwartzGraphCompletion 4 3 m) - (z : SchwartzGraphCompletion 4 3 m)) := by
    funext j
    exact (congrArg ofCore (coefficientCore_sub S R0 i Q hQ hQU m
      (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j)
      (sourceStage S R0 i C s rho hrhoU hrho1) a)).trans
      (UniformSpace.Completion.coe_sub
        (coefficientCore S R0 i Q hQ hQU m
          (originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) a) z)
  exact (congrArg
    (fun f : ℕ → SchwartzGraphCompletion 4 3 m => Tendsto f atTop (𝓝 0)) heq).mpr h0

include hrho1 in
/-- The whole original finite scalar jet energy tends to zero. -/
theorem scalar_inner_tendsto_zero :
    Tendsto
      (fun j => (orderedForm S hS m 0 R0).inner
        (@Sub.sub (P036OriginalNativePhysicalCore.OriginalCore S 0 R0) inferInstance
          (originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) s.val)
        (@Sub.sub (P036OriginalNativePhysicalCore.OriginalCore S 0 R0) inferInstance
          (originalScalarSmoothingCore S R0 i C hC hCU m s rho hrho hrhoK hrhoU j) s.val))
      atTop (𝓝 0) := by
  have h := stageInner_tendsto_zero S hS R0 i Q hQ hQU m
    (fun j => originalScalarSmoothingStage S R0 i C hC hCU m s rho hrho hrhoK hrhoU j -
      sourceStage S R0 i C s rho hrhoU hrho1)
    (errorCoefficient_tendsto_zero S hS R0 i C hC hCU m s rho hrho hrhoK hrhoU hrho1)
  exact h

#print axioms approximateCoefficient_eq
#print axioms errorCoefficient_tendsto_zero
#print axioms scalar_inner_tendsto_zero
end KnotHolonomy.P036OriginalScalarSmoothingConvergence

