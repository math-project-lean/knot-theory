import KnotHolonomy.Dots.Development.EuclideanDirac.ComplexSpatialSymbol
import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionPostcomposition

/-! The literal constant spatial Dirac operator on genuine tempered distributions,
using the unchanged positive-divergence physical principal matrix. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv Laplacian Matrix
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def spatialCoefficient (j : Fin 3) : ComplexForm →L[ℂ] ComplexForm :=
  complexClifford (EuclideanSpace.basisFun (Fin 3) ℝ j)

def spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm)) : 𝓢'(Spatial, ComplexForm) :=
  ∑ j : Fin 3, distributionPost (spatialCoefficient j)
    (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} u)

theorem spatialDistributionDirac_square (u : 𝓢'(Spatial, ComplexForm)) :
    spatialDistributionDirac (spatialDistributionDirac u) = -(Δ u) := by
  unfold spatialDistributionDirac
  simp only [LineDeriv.lineDerivOp_sum, ← distributionPost_derivative, map_sum,
    distributionPost_comp]
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [Fin.sum_univ_three]
  rw [distribution_derivatives_commute (EuclideanSpace.basisFun (Fin 3) ℝ 1)
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) u,
      distribution_derivatives_commute (EuclideanSpace.basisFun (Fin 3) ℝ 2)
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) u,
      distribution_derivatives_commute (EuclideanSpace.basisFun (Fin 3) ℝ 2)
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) u]
  ext phi i c
  fin_cases i <;>
    simp [distributionPost_apply, spatialCoefficient, complexClifford_apply,
      principalMatrix, EuclideanSpace.basisFun_apply, Fin.sum_univ_four] <;> abel

theorem spatialDistributionDirac_L2_mem_minus_one
    (u : Lp ComplexForm 2 (volume : Measure Spatial)) :
    MemSobolev (-1) 2 (spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm))) := by
  have hu : MemSobolev 0 2 (u : 𝓢'(Spatial, ComplexForm)) := memSobolev_zero_iff.mpr ⟨u, rfl⟩
  have hj : ∀ j : Fin 3, MemSobolev (-1) 2
      (distributionPost (spatialCoefficient j) (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j}
        (u : 𝓢'(Spatial, ComplexForm)))) := by
    intro j
    apply memSobolev_distributionPost
    simpa using hu.lineDerivOp (m := EuclideanSpace.basisFun (Fin 3) ℝ j)
  simp only [spatialDistributionDirac, Fin.sum_univ_three]
  exact ((hj 0).add (hj 1)).add (hj 2)

theorem spatial_distribution_L2_regularity
    (u g : Lp ComplexForm 2 (volume : Measure Spatial))
    (hD : spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm)) = (g : 𝓢'(Spatial, ComplexForm))) :
    ∃ v : EuclideanDerivatives.H1 Spatial ComplexForm, EuclideanDerivatives.value v = u := by
  have hg := spatialDistributionDirac_L2_mem_minus_one g
  have he := spatialDistributionDirac_square (u : 𝓢'(Spatial, ComplexForm))
  rw [hD] at he
  have hlap : Δ (u : 𝓢'(Spatial, ComplexForm)) =
      -(spatialDistributionDirac (g : 𝓢'(Spatial, ComplexForm))) := by
    simpa only [neg_neg] using (congrArg Neg.neg he).symm
  apply exists_existing_h1_of_laplacian
  rw [hlap]
  exact hg.neg

def spatialH1Operator : EuclideanDerivatives.H1 Spatial ComplexForm →L[ℂ]
    Lp ComplexForm 2 (volume : Measure Spatial) :=
  ∑ j : Fin 3, ((spatialCoefficient j).compLpL 2 volume).comp
    (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j))

@[simp] theorem spatialH1Operator_apply (v : EuclideanDerivatives.H1 Spatial ComplexForm) :
    spatialH1Operator v = ∑ j : Fin 3, (spatialCoefficient j).compLp
      (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j) v) := by
  simp only [spatialH1Operator, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

theorem spatialH1Operator_distribution (v : EuclideanDerivatives.H1 Spatial ComplexForm) :
    (spatialH1Operator v : 𝓢'(Spatial, ComplexForm)) =
      spatialDistributionDirac (EuclideanDerivatives.value v : 𝓢'(Spatial, ComplexForm)) := by
  rw [spatialH1Operator_apply, ← Lp.toTemperedDistributionCLM_apply, map_sum]
  simp only [Lp.toTemperedDistributionCLM_apply, ← distributionPost_L2,
    EuclideanDerivatives.derivative_is_weakDerivative, spatialDistributionDirac]

theorem spatial_distribution_L2_graph_regular
    (u g : Lp ComplexForm 2 (volume : Measure Spatial))
    (hD : spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm)) = (g : 𝓢'(Spatial, ComplexForm))) :
    ∃ v : EuclideanDerivatives.H1 Spatial ComplexForm,
      EuclideanDerivatives.value v = u ∧ spatialH1Operator v = g := by
  obtain ⟨v, hv⟩ := spatial_distribution_L2_regularity u g hD
  refine ⟨v, hv, ?_⟩
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ComplexForm) (μ := (volume : Measure Spatial)) (p := 2))
  change (spatialH1Operator v : 𝓢'(Spatial, ComplexForm)) = (g : 𝓢'(Spatial, ComplexForm))
  rw [spatialH1Operator_distribution, hv]
  exact hD

end KnotHolonomy.Dots.Development.EuclideanDirac
