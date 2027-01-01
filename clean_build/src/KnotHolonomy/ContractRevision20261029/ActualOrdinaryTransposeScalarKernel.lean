import KnotHolonomy.ContractRevision20261029.ActualOrdinaryLowerRows
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceGreen

/-! The literal ordinary transpose is linear in the SAME rough one-form
value. The full scalar and ordered two-form pairings, density, B and both
Levi-Civita slots remain present. Only the compact smooth tests are
differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeScalarKernel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryLowerRows ActualOrdinaryReferenceCoefficients ActualOrdinaryReferenceGreen
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryTransposeLinear (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (z : Model 4) : (Fin 4 → AdjointModel) →ₗ[ℝ] ℝ :=
  let B := actualOrdinaryReferenceCoefficients S q
  let H := ordinaryInverseMetric S.metricData.metric q z
  (-ordinaryVolumeDensity S.metricData.metric q z) •
    ((∑ a : Fin 4, ∑ b : Fin 4, H a b •
      ((innerSLFlip ℝ (ordinaryScalarDerivative B f a z)).toLinearMap.comp (LinearMap.proj b))) +
    (2 : ℝ) • ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      (H a c * H b d) •
        ((innerSLFlip ℝ (ordinaryTwoDerivative S.metricData.metric q B F a c d z)).toLinearMap.comp
          (LinearMap.proj b)))

theorem actualOrdinaryTransposeLinear_apply (q : ASDGeometry.Complement S.completion)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (v : Fin 4 → Model 4 → AdjointModel) (z : Model 4) :
    actualOrdinaryTransposeLinear S q f F z (fun b => v b z) =
      actualOrdinaryWeightedTranspose S q v f F z := by
  simp only [actualOrdinaryTransposeLinear,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,innerSLFlip_apply_apply,
    LinearMap.proj_apply,smul_eq_mul,actualOrdinaryWeightedTranspose,
    ordinaryScalarSecondPairing,ordinaryRankTwoSecondPairing]
  ring

def actualOrdinaryTransposeScalarKernel (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) (z : Model 4) : ℝ :=
  actualOrdinaryWeightedTranspose S q (fun b _ => actualOrdinaryFrozenArrayUnit S q z0 j input b) f F z

theorem actualOrdinaryWeightedTranspose_frozen_expansion
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) :
    actualOrdinaryWeightedTranspose S q v f F z =
      ∑ j : Fin 4, ∑ input : Fin ASDDomains.coefficientDimension,
        ASDDomains.coefficientBasis.repr
          (actualOrdinaryFrozenArray S q z0 (fun b => v b z) j) input *
            actualOrdinaryTransposeScalarKernel S q z0 f F j input z := by
  rw [← actualOrdinaryTransposeLinear_apply]
  conv_lhs => rw [actualOrdinaryArray_frozen_expansion S q z0 hz0 (fun b => v b z)]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  exact congrArg (fun x => ASDDomains.coefficientBasis.repr
    (actualOrdinaryFrozenArray S q z0 (fun b => v b z) j) input * x)
    (actualOrdinaryTransposeLinear_apply S q f F
      (fun b _ => actualOrdinaryFrozenArrayUnit S q z0 j input b) z)

theorem actualOrdinaryWeightedTranspose_scalarUnit
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) (phi : Model 4 → ℝ) (z : Model 4) :
    actualOrdinaryWeightedTranspose S q
      (fun b y => phi y • actualOrdinaryFrozenArrayUnit S q z0 j input b) f F z =
      phi z * actualOrdinaryTransposeScalarKernel S q z0 f F j input z := by
  rw [← actualOrdinaryTransposeLinear_apply]
  change actualOrdinaryTransposeLinear S q f F z
    (phi z • actualOrdinaryFrozenArrayUnit S q z0 j input) = _
  rw [map_smul,smul_eq_mul]
  congr 1
  exact actualOrdinaryTransposeLinear_apply S q f F
    (fun b _ => actualOrdinaryFrozenArrayUnit S q z0 j input b) z

theorem actualOrdinaryWeightedTranspose_continuousOn
    (q : ASDGeometry.Complement S.completion)
    (v : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (hv : ∀ b, ContinuousOn (v b) (chartDomain AdjointModel (V := Fiber S.bundle) q))
    (hf : ContDiff ℝ ∞ f) (hF : ∀ c d, ContDiff ℝ ∞ (F c d)) :
    ContinuousOn (actualOrdinaryWeightedTranspose S q v f F)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) := by
  have htarget : chartDomain AdjointModel (V := Fiber S.bundle) q ⊆ (extChartAt (𝓡 4) q).target :=
    fun _ hz => hz.1
  have hB := (actualOrdinaryReferenceCoefficients_contDiffOn S q).continuousOn
  have hD (a : Fin 4) : ContinuousOn
      (ordinaryScalarDerivative (actualOrdinaryReferenceCoefficients S q) f a)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).add
      ((hB.clm_apply continuousOn_const).clm_apply hf.continuous.continuousOn)
  have hH (a b : Fin 4) :=
    ((ordinaryInverseMetric_contDiffOn S.metricData.metric q a b).continuousOn.mono htarget)
  have hρ := (ordinaryVolumeDensity_contDiffOn S.metricData.metric q).continuousOn.mono htarget
  apply ContinuousOn.neg
  apply ContinuousOn.add
  · apply hρ.mul
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro b _
    exact (hH a b).mul ((hv b).inner (hD a))
  · apply continuousOn_const.mul
    apply hρ.mul
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro c _
    apply continuousOn_finsetSum
    intro b _
    apply continuousOn_finsetSum
    intro d _
    exact ((hH a c).mul (hH b d)).mul ((hv b).inner
      (ordinaryTwoDerivative_continuousOn S.metricData.metric q
        (actualOrdinaryReferenceCoefficients S q) _ htarget hB F hF a c d))

theorem actualOrdinaryTransposeScalarKernel_continuousOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (hf : ContDiff ℝ ∞ f) (hF : ∀ c d, ContDiff ℝ ∞ (F c d))
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
    ContinuousOn (actualOrdinaryTransposeScalarKernel S q z0 f F j input)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) :=
  actualOrdinaryWeightedTranspose_continuousOn S q _ f F (fun _ => continuousOn_const) hf hF

#print axioms actualOrdinaryWeightedTranspose_frozen_expansion
#print axioms actualOrdinaryWeightedTranspose_scalarUnit
#print axioms actualOrdinaryTransposeScalarKernel_continuousOn
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeScalarKernel
end
