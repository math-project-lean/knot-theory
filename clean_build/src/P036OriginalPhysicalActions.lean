import P036OriginalPhysicalTrace
import P036OriginalCovariantCore
import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

/-! Exact original trace and exterior actions of the original reference
derivative of any actual smooth physical one-form. No end-rescaling
condition is needed: the smooth weighted input is differentiated itself. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.P036OriginalPhysicalActions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def first (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) :=
  nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b hb

theorem first_jetAt (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (v : Fin 2 → TangentSpace (𝓡 4) q) :
    first S b hb q v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val b 1 q v :=
  nativeCovariantTensor_eq_jetAt_one ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val b hb q v

theorem first_action (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) q)
    (s : S.bundle.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (first S b hb q ![X,Y]) s =
      ASDLinearization.covariantAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint 0 b q X Y s := by
  rw [first_jetAt]
  simp [ASDLinearization.covariantAction,ASDAdjoint.AdjointFiber.toEnd]

theorem exterior_represents (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b) :
    ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
      S.measure S.reference S.nativeAdjoint 0 b
      (nativeTensorExteriorOutput S.bundle (first S b hb)) := by
  apply Filter.Eventually.of_forall
  intro q X Y s
  rw [← first_action S b hb q X Y s, ← first_action S b hb q Y X s]
  dsimp only [nativeTensorExteriorOutput]
  rw [antisymmetricDerivative_apply]
  simp [ASDAdjoint.AdjointFiber.toEnd]

theorem trace_action (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
        (nativeTensorTraceLast S.metricData.metric (first S b hb) q Fin.elim0) s =
      ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint 0 b q s := by
  rw [nativeTensorTraceLast_apply]
  have hv (X : TangentSpace (𝓡 4) q) :
      Fin.snoc (Fin.snoc Fin.elim0 X) X = ![X,X] := by
    funext j
    fin_cases j <;> rfl
  simp only [hv]
  rw [← actualTwoTensor_trace_eq_metricFrame]
  simp only [ASDLinearization.negativeCodifferentialAction, ← first_action S b hb]
  simp [ASDAdjoint.AdjointFiber.toEnd]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  let e := (ASDAdjoint.FrobeniusEnd.operatorLinearEquiv (S.bundle.Fiber q)).restrictScalars ℝ
  let B := (first S b hb q) ![CovariantSobolev.tangentFrame q i, CovariantSobolev.tangentFrame q j]
  change e ((CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j • B.val) s =
    (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j • e B.val s
  rw [e.map_smul]
  exact ContinuousLinearMap.smul_apply _ _ _

#print axioms first_jetAt
#print axioms first_action
#print axioms exterior_represents
#print axioms trace_action
end KnotHolonomy.P036OriginalPhysicalActions
