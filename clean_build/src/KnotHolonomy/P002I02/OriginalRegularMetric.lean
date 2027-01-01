import KnotHolonomy.P002I02.OriginalNormalChartMetricChange
import KnotHolonomy.P002I02.OriginalNativeCharts

/-! Smooth positive metric on the literal original preferred regular chart.
The tensor and chart tangent map are the already constructed original pullback.
No new metric, tangent norm, frame, or coordinate is selected. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalPreferredChartTensor_apply
    (a : ASDGeometry.Complement S.completion) (x u v : Model 4) :
    originalPreferredChartTensor S a x u v =
      S.metricData.metric.tensor ((extChartAt (𝓡 4) a).symm x)
        (originalPreferredChartTangentMap S a x u)
        (originalPreferredChartTangentMap S a x v) := rfl

theorem originalPreferredChartTensor_basis
    (a : ASDGeometry.Complement S.completion) (x : Model 4) (i j : Fin 4) :
    originalPreferredChartTensor S a x (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      ASDGeometry.chartMetricGram S.completion S.metricData.metric a x i j := rfl

theorem originalPreferredChartTensor_symmetric
    (a : ASDGeometry.Complement S.completion) (x u v : Model 4) :
    originalPreferredChartTensor S a x u v = originalPreferredChartTensor S a x v u :=
  S.metricData.metric.symmetric _ _ _

theorem originalPreferredChartTangentMap_injective
    (a : ASDGeometry.Complement S.completion) (x : Model 4)
    (hx : x ∈ (extChartAt (𝓡 4) a).target) :
    Injective (originalPreferredChartTangentMap S a x) := by
  have h := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hx).injective
  have hd : Injective (mfderiv 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm x) := by
    simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h
  exact hd.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective

theorem originalPreferredChartTensor_positive
    (a : ASDGeometry.Complement S.completion) (x : Model 4)
    (hx : x ∈ (extChartAt (𝓡 4) a).target) (v : Model 4) (hv : v ≠ 0) :
    0 < originalPreferredChartTensor S a x v v := by
  apply S.metricData.metric.positive
  intro hzero
  apply hv
  apply originalPreferredChartTangentMap_injective S a x hx
  exact hzero.trans (map_zero (originalPreferredChartTangentMap S a x)).symm

/-- Expand only the existing tensor in the original coordinate basis. -/
theorem originalPreferredChartTensor_coordinate_sum
    (a : ASDGeometry.Complement S.completion) (x u v : Model 4) :
    originalPreferredChartTensor S a x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr v i *
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr u j) *
            ASDGeometry.chartMetricGram S.completion S.metricData.metric a x j i := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  calc
    originalPreferredChartTensor S a x u v =
        originalPreferredChartTensor S a x
          (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change b.repr v i * (b.repr u j *
          originalPreferredChartTensor S a x (b j) (b i)) = _
      have hb : originalPreferredChartTensor S a x (b j) (b i) =
          ASDGeometry.chartMetricGram S.completion S.metricData.metric a x j i :=
        originalPreferredChartTensor_basis S a x j i
      exact (congrArg (fun r : ℝ => b.repr v i * (b.repr u j * r)) hb).trans
        (mul_assoc _ _ _).symm

theorem originalPreferredChartTensor_smooth
    (a : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (originalPreferredChartTensor S a) (extChartAt (𝓡 4) a).target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  simp_rw [originalPreferredChartTensor_coordinate_sum]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.mul (S.metricData.metric.coefficients_smooth a j i)

theorem originalPreferredChartTensor_smooth_regular
    (a : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (originalPreferredChartTensor S a) (originalRegularDomain S a) := by
  apply (originalPreferredChartTensor_smooth S a).mono
  intro x hx
  simpa only [mfld_simps] using hx.1

theorem originalPreferredChartTensor_positive_regular
    (a : ASDGeometry.Complement S.completion) (x : Model 4)
    (hx : x ∈ originalRegularDomain S a) (v : Model 4) (hv : v ≠ 0) :
    0 < originalPreferredChartTensor S a x v v :=
  originalPreferredChartTensor_positive S a x (by simpa only [mfld_simps] using hx.1) v hv

#print axioms originalPreferredChartTensor_smooth
#print axioms originalPreferredChartTensor_positive

end KnotHolonomy.P002I02
