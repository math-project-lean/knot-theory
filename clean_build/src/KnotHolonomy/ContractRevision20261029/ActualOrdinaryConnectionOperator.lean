import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCurvaturePolynomial
import KnotHolonomy.ContractRevision20261020.NativeAdjointChartConnection
import KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates

/-! The SAME original induced reference connection as an ordinary-chart
operator. Its scalar matrix is the original connectionCoefficient and its
metric skewness is derived from the native adjoint derivation theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryConnectionOperator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryCurvaturePolynomial

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem ordinaryTensorCoefficient_repr_fderiv {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (index : Fin p → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (z : Model 4) (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    SmoothTensor AdjointModel T → z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
    fderiv ℝ (tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      T q index out) z v =
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr
        (fderiv ℝ (ordinaryTensorCoefficient S q T index) z v) out := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hT hz
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  have hU := (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q).mem_nhds hz
  have heq : tensorCoefficient AdjointModel b T q index out =ᶠ[𝓝 z]
      (fun w => b.repr (ordinaryTensorCoefficient S q T index w) out) := by
    filter_upwards [hU] with w hw
    exact (ordinaryTensorCoefficient_repr S q T index out w hw).symm
  rw [heq.fderiv_eq]
  exact nativeBasisCoordinate_fderiv b (ordinaryTensorCoefficient S q T index) z
    (((ordinaryTensorCoefficient_contDiffOn S q T index hT).contDiffAt hU).differentiableAt (by simp)) out v

def ordinaryReferenceOperator (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) q)
    (i : Fin 4) : AdjointModel →L[ℝ] AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (nativeAdjointChartConnection S.bundle S.adjoint S.reference S.nativeAdjoint q
    ((extChartAt (𝓡 4) q).symm z) hz.2 (chartFrame q z i)).toContinuousLinearMap

theorem ordinaryReferenceOperator_skew (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) q)
    (i : Fin 4) (A B : AdjointModel) :
    ⟪ordinaryReferenceOperator S q z hz i A,B⟫_ℝ + ⟪A,ordinaryReferenceOperator S q z hz i B⟫_ℝ = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact nativeAdjointChartConnection_skew S.bundle S.adjoint S.reference S.nativeAdjoint q
    ((extChartAt (𝓡 4) q).symm z) hz.2 (chartFrame q z i) A B

theorem ordinaryReferenceOperator_repr (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) q)
    (i : Fin 4) (T : AdjointModel)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr
      (ordinaryReferenceOperator S q z hz i T) out =
      ∑ input, connectionCoefficient AdjointModel S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q i out input z *
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr T input := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let x := (extChartAt (𝓡 4) q).symm z
  let e := trivializationAt AdjointModel (Fiber S.bundle) q
  let L := ordinaryReferenceOperator S q z hz i
  have hframe (input : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
      b.repr (L (b input)) out = connectionCoefficient AdjointModel S.nativeAdjoint.val b q i out input z := by
    have hn := ((nativeAdjointFrameSection_contMDiffOn S.bundle S.adjoint q (b input)) x hz.2).contMDiffAt
      (e.open_baseSet.mem_nhds hz.2)
    have hf := ((nativeFrameSection_contMDiffOn (n := 4) AdjointModel b q input) x hz.2).contMDiffAt
      (e.open_baseSet.mem_nhds hz.2)
    have heq : ∀ᶠ y in 𝓝 x, nativeAdjointFrameSection S.bundle S.adjoint q (b input) y =
        frameSection AdjointModel b q input y := by
      filter_upwards [e.open_baseSet.mem_nhds hz.2] with y hy
      exact e.symmL_apply (R := ℝ) hy (b input)
    have hd := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hn.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) (by simp) heq
    change b.repr (e ⟨x,S.nativeAdjoint.val
      (nativeAdjointFrameSection S.bundle S.adjoint q (b input)) x (chartFrame q z i)⟩).2 out = _
    rw [hd]
    rfl
  calc
    _ = ∑ input, b.repr T input * b.repr (L (b input)) out := by
      let l : AdjointModel →ₗ[ℝ] ℝ := (b.coord out).comp L.toLinearMap
      have h := congrArg l (b.sum_repr T)
      simp only [map_sum, map_smul, smul_eq_mul] at h
      exact h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro input _
      rw [hframe]
      exact mul_comm _ _

#print axioms ordinaryReferenceOperator_repr
#print axioms ordinaryReferenceOperator_skew
#print axioms ordinaryTensorCoefficient_repr_fderiv
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryConnectionOperator
