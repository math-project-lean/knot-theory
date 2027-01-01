import KnotHolonomy.ContractRevision20261029.ActualOrdinaryIntrinsicPairing
import KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateChart

/-! The literal original parallel end frame in one original ordinary chart.
The lift is `chartVector`, with no frozen-frame replacement.  Its smoothness
comes from the original physical parallel frame on the actual end. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryEndFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeAdjointChartIsometry
open NativeEndParameterGeometry NativeProductEndSmoothOneForm PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualOrdinaryIntrinsicPairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryEndFrame (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (i : Fin 4) : Model 4 :=
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  chartVector q (actualParallelEndFrame S.completion nu circle0 side anchor i) z

theorem actualOrdinaryEndFrame_contDiffAt (hS : S.GeometryConditions)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ (extChartAt (𝓡 4) q).target)
    (hztail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => actualOrdinaryEndFrame S circle0 side anchor q y i) z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hx : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side := by
    obtain ⟨p,ht,hp⟩ := hztail
    rw [← hp]
    exact ⟨(p.1.val,p.2),rfl⟩
  exact chartVector_contDiffAt q _ z hz
    (actualParallelEndFrame_contMDiffAt S.completion nu circle0 side anchor
      S.metricData hS.metric i _ hx)

theorem actualOrdinaryEndFrame_contDiffOn (hS : S.GeometryConditions)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hUc : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => actualOrdinaryEndFrame S circle0 side anchor q z i) U := by
  intro z hz
  exact (actualOrdinaryEndFrame_contDiffAt S hS circle0 side anchor q z (hUc hz).1
    (hUtail z hz) i).contDiffWithinAt

theorem actualOrdinaryEndFrame_native_inverse
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ (extChartAt (𝓡 4) q).target) (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ
      ((extChartAt (𝓡 4) q).symm z) (actualOrdinaryEndFrame S circle0 side anchor q z i) =
      actualParallelEndFrame S.completion nu circle0 side anchor i
        ((extChartAt (𝓡 4) q).symm z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hx : (extChartAt (𝓡 4) q).symm z ∈
      (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt (𝓡 4) q).map_target hz
  rw [actualOrdinaryEndFrame,chartVector_eq_native_coordinates q _ z hz]
  rw [(trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL_apply (R := ℝ) hx]
  exact ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).continuousLinearEquivAt ℝ
    ((extChartAt (𝓡 4) q).symm z) hx).symm_apply_apply _

theorem actualOrdinaryEndFrame_tensor_isometry {p : ℕ}
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z)
      (fun j => actualOrdinaryEndFrame S circle0 side anchor q z (index j)) =
      chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
        (T ((extChartAt (𝓡 4) q).symm z)
          (fun j => actualParallelEndFrame S.completion nu circle0 side anchor (index j)
            ((extChartAt (𝓡 4) q).symm z))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [chartIsometry_apply,Trivialization.coe_continuousLinearEquivAt_eq]
  change (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ
    ((extChartAt (𝓡 4) q).symm z) (T ((extChartAt (𝓡 4) q).symm z)
      (fun j => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ
        ((extChartAt (𝓡 4) q).symm z) (actualOrdinaryEndFrame S circle0 side anchor q z (index j)))) = _
  simp only [actualOrdinaryEndFrame_native_inverse S circle0 side anchor q z hz.1]

#print axioms actualOrdinaryEndFrame_contDiffAt
#print axioms actualOrdinaryEndFrame_contDiffOn
#print axioms actualOrdinaryEndFrame_native_inverse
#print axioms actualOrdinaryEndFrame_tensor_isometry
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryEndFrame
end
