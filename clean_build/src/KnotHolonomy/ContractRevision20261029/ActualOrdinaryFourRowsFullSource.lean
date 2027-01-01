import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTensorInverse
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowSourcePairing
import KnotHolonomy.ContractRevision20261029.ActualNormalFourRowsFullSource

/-! The four ordinary rows recover the full original physical trace and
selfdual alternating derivative of the SAME covariant weak tensor.
The reconstruction is pointwise, with no classical derivative assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowsFullSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFixedChartTensorAssembly NativeAdjointChartIsometry
open NativeWeakCurvatureConstruction NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryPhysicalFourRows ActualOrdinaryPhysicalTensorInverse
open ActualOrdinaryFourRowReadout ActualOrdinaryDualRowTests ActualFrozenTwoTensorTrace ActualSelfDualTarget

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryPointSelfDual (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z) :=
  let A := antisymmetricDerivative _ (actualOrdinaryPointTensor S q z D)
  (1/2 : ℝ) • (A+ASDGeometry.hodgeAt S.completion S.metricData.metric _ A)

theorem actualOrdinaryPointSelfDual_isSelfDual (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric _ (actualOrdinaryPointSelfDual S q z D) =
      actualOrdinaryPointSelfDual S q z D := by
  unfold actualOrdinaryPointSelfDual
  rw [nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice,add_comm]

theorem actualOrdinaryPoint_fourRows
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    actualOrdinarySourceFourRows S q z0 z hz
      (∑ i : Fin 4, actualOrdinaryPointTensor S q z D
        ![metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i,
          metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i])
      (actualOrdinaryPointSelfDual S q z D) =
      ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) := by
  let T := nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q (fun _ => D)
  have hc (a b : Fin 4) : ordinaryTensorCoefficient S q T ![a,b] z =
      D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
    have he : (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j)) =
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
      funext j
      fin_cases j <;> rfl
    simpa only [T,he] using actualOrdinaryPointTensor_coefficient S q z hz D ![a,b]
  funext r
  refine Fin.cases ?_ (fun k => ?_) r
  · have ht := actualPhysicalTrace_ordinary S q z hz T
    simpa only [actualOrdinarySourceFourRows,ordinaryFourJetReadout,Fin.cases_zero,T,
      actualOrdinaryPointTensor,hc] using congrArg Neg.neg ht
  · have he := actualPhysicalSelfDual_ordinary_frozen S q z0 z hz
      (fun x => antisymmetricDerivative _ (T x)) (fourRowLowIndex k)
    rw [actualPhysicalAlternatingCoefficients_ordinary S q z hz T] at he
    have hk : fourRowLowIndex k = Fin.castLE (by decide : 3 ≤ 6) k := by
      fin_cases k <;> rfl
    simpa only [actualOrdinarySourceFourRows,ordinaryFourJetReadout,Fin.cases_succ,hk,hc,
      ASDClosedGraph.selfDualPart,actualOrdinaryPointSelfDual,actualOrdinaryPointTensor,T,
      ContinuousAlternatingMap.smul_apply] using he

theorem actualOrdinary_full_source_of_rows
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (b : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (B : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric _ B = B)
    (hrows : ∀ r, actualOrdinarySourceFourRows S q z0 z hz b B r =
      ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) r) :
    (∑ i : Fin 4, actualOrdinaryPointTensor S q z D
      ![metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i,
        metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i]) = b ∧
      actualOrdinaryPointSelfDual S q z D = B := by
  have hr (r : Fin 4) := hrows r
  rw [← actualOrdinaryPoint_fourRows S q z0 z hz D] at hr
  refine ⟨?_,?_⟩
  · have hh := hr 0
    simp only [actualOrdinarySourceFourRows,Fin.cases_zero] at hh
    exact (chartIsometry S.bundle S.adjoint q _ hz.2).injective (neg_inj.mp hh).symm
  · apply actualOrdinarySelfDual_eq_of_three_rows S q z0 hz0 z hz.1 _ B
      (actualOrdinaryPointSelfDual_isSelfDual S q z D) hB
    intro r
    have hh := hr r.succ
    simp only [actualOrdinarySourceFourRows,Fin.cases_succ] at hh
    have hv := congrArg (fun t : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z) => (1/2 : ℝ) • t)
      ((chartIsometry S.bundle S.adjoint q _ hz.2).injective hh)
    norm_num only [smul_smul,show (1/2 : ℝ)*2=1 by norm_num,one_smul] at hv
    fin_cases r <;>
      simpa [fourRowLowIndex,ASDGeometry.pairFirst,ASDGeometry.pairSecond] using hv.symm

#print axioms actualOrdinaryPointSelfDual_isSelfDual
#print axioms actualOrdinaryPoint_fourRows
#print axioms actualOrdinary_full_source_of_rows
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowsFullSource
end
