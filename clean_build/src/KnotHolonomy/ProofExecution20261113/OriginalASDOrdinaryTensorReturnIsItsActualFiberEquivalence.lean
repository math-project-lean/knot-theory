import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open scoped _root_.Topology ContDiff Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryTensorReturnIsItsActualFiberEquivalence
universe u
local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

def ExpectedOriginalASDOrdinaryTensorReturnIsItsActualFiberEquivalence : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (anchor : P) (z : Model 4),
      z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      let e := extChartAt (𝓡 4) anchor
      let q := e.symm z
      let D := ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDAdjoint.Fiber S.bundle q)
      let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
      let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
      q ∈ e.source ∧ e q = z ∧
      ∃ R : TensorModel p ≃ₗ[ℝ] D,
        (∀ θ, R θ = actualOrdinaryTensorReturn S p anchor θ q) ∧
        (∀ A : D, R.symm A = (tF.continuousLinearMapAt ℝ q).compContinuousMultilinearMap
          (A.compContinuousLinearMap (fun _ => tT.symmL ℝ q))) ∧
        ∀ (c : ℝ) (θ : TensorModel p),
          actualOrdinaryTensorReturn S p anchor (c • θ) q =
            c • actualOrdinaryTensorReturn S p anchor θ q

/-- In the original chart domain, the anchored tensor return and the
anchored adjoint and tangent reads are inverse at every rank. -/
theorem the_original_asd_ordinary_tensor_return_is_its_actual_fiber_equivalence :
    ExpectedOriginalASDOrdinaryTensorReturnIsItsActualFiberEquivalence.{u} := by
  intro K disk ν omega S
  let G := S.completion
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  dsimp only
  intro p anchor z hz
  let e := extChartAt (𝓡 4) anchor
  let q := e.symm z
  let V := TangentSpace (𝓡 4) q
  let D := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) (ASDAdjoint.Fiber S.bundle q)
  let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor
  let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
  have hDomain : z ∈ e.target ∧ q ∈ tF.baseSet := by
    rw [AdjointTensorChartReadout.chartDomain_full_value] at hz
    exact hz
  have hq : q ∈ e.source := e.map_target hDomain.1
  have heq : e q = z := e.right_inv hDomain.1
  have hT : q ∈ tT.baseSet := by
    simpa only [tT, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  let readT := tT.continuousLinearMapAt ℝ q
  let putT := tT.symmL ℝ q
  let readF := tF.continuousLinearMapAt ℝ q
  let putF := tF.symmL ℝ q
  let read : D → TensorModel p := fun A =>
    readF.compContinuousMultilinearMap (A.compContinuousLinearMap (fun _ => putT))
  have put_value (θ : TensorModel p) (v : Fin p → V) :
      actualOrdinaryTensorReturn S p anchor θ q v =
        putF (θ (fun j => readT (v j))) := rfl
  have read_value (A : D) (w : Fin p → Model 4) :
      read A w = readF (A (fun j => putT (w j))) := rfl
  have hread_putT (w : Model 4) : readT (putT w) = w :=
    tT.continuousLinearMapAt_symmL hT w
  have hput_readT (v : V) : putT (readT v) = v :=
    tT.symmL_continuousLinearMapAt hT v
  have hread_putF (w : ASDAdjoint.AdjointModel) : readF (putF w) = w :=
    tF.continuousLinearMapAt_symmL hDomain.2 w
  have hput_readF (x : ASDAdjoint.Fiber S.bundle q) : putF (readF x) = x :=
    tF.symmL_continuousLinearMapAt hDomain.2 x
  let R : TensorModel p ≃ₗ[ℝ] D :=
    { toFun := fun θ => actualOrdinaryTensorReturn S p anchor θ q
      invFun := read
      left_inv := by
        intro θ
        apply ContinuousMultilinearMap.ext
        intro w
        change read (actualOrdinaryTensorReturn S p anchor θ q) w = θ w
        rw [read_value, put_value θ (fun j => putT (w j))]
        have hargs : (fun j => readT (putT (w j))) = w :=
          funext fun j => hread_putT (w j)
        rw [hargs, hread_putF]
      right_inv := by
        intro A
        apply ContinuousMultilinearMap.ext
        intro v
        change actualOrdinaryTensorReturn S p anchor (read A) q v = A v
        rw [put_value (read A) v, read_value A (fun j => readT (v j))]
        have hargs : (fun j => putT (readT (v j))) = v :=
          funext fun j => hput_readT (v j)
        rw [hargs, hput_readF]
      map_add' := by
        intro θ η
        apply ContinuousMultilinearMap.ext
        intro v
        simp only [put_value, add_apply, map_add]
      map_smul' := by
        intro c θ
        apply ContinuousMultilinearMap.ext
        intro v
        simp only [RingHom.id_apply, put_value, smul_apply, map_smul] }
  refine ⟨hq, heq, R, fun _ => rfl, fun _ => rfl, ?_⟩
  intro c θ
  exact R.map_smul c θ

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryTensorReturnIsItsActualFiberEquivalence
