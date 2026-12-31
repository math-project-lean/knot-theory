import KnotHolonomy.Dots.Development.EuclideanDirac.SpatialEnergy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

theorem schwartz_product_derivative (chi phi : 𝓢(Spatial, ℂ)) (v : Spatial) :
 ∂_{v} (SchwartzMap.smulLeftCLM ℂ chi phi) =
  SchwartzMap.smulLeftCLM ℂ (∂_{v} chi : 𝓢(Spatial, ℂ)) phi +
  SchwartzMap.smulLeftCLM ℂ chi (∂_{v} phi) := by
 ext x
 rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
 have he : (SchwartzMap.smulLeftCLM ℂ chi phi : Spatial → ℂ) =
   fun y => chi y * phi y := by
  ext y
  simp [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : (chi : Spatial → ℂ).HasTemperateGrowth)]
 rw [he, fderiv_fun_mul chi.differentiableAt phi.differentiableAt]
 simp [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : (chi : Spatial → ℂ).HasTemperateGrowth),
  SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : ((∂_{v} chi : 𝓢(Spatial, ℂ)) : Spatial → ℂ).HasTemperateGrowth),
  SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm, add_comm]

theorem distribution_product_derivative (chi : 𝓢(Spatial, ℂ))
 (u : 𝓢'(Spatial, ComplexForm)) (v : Spatial) :
 ∂_{v} (TemperedDistribution.smulLeftCLM ComplexForm chi u) =
  TemperedDistribution.smulLeftCLM ComplexForm chi (∂_{v} u) +
  TemperedDistribution.smulLeftCLM ComplexForm (∂_{v} chi : 𝓢(Spatial, ℂ)) u := by
 ext phi : 1
 simp only [TemperedDistribution.lineDerivOp_apply_apply,
  TemperedDistribution.smulLeftCLM_apply_apply, add_apply,
  schwartz_product_derivative, map_neg, map_add]
 abel

theorem distributionPost_product (A : ComplexForm →L[ℂ] ComplexForm)
 (chi : Spatial → ℂ) (u : 𝓢'(Spatial, ComplexForm)) :
 distributionPost A (TemperedDistribution.smulLeftCLM ComplexForm chi u) =
 TemperedDistribution.smulLeftCLM ComplexForm chi (distributionPost A u) := by
 ext phi : 1
 rfl

theorem spatial_distribution_product (chi : 𝓢(Spatial, ℂ))
 (u : 𝓢'(Spatial, ComplexForm)) :
 spatialDistributionDirac (TemperedDistribution.smulLeftCLM ComplexForm chi u) =
 TemperedDistribution.smulLeftCLM ComplexForm chi (spatialDistributionDirac u) +
 ∑ j : Fin 3, distributionPost (spatialCoefficient j)
  (TemperedDistribution.smulLeftCLM ComplexForm
   (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi : 𝓢(Spatial, ℂ)) u) := by
 simp only [spatialDistributionDirac, distribution_product_derivative, map_add,
  Finset.sum_add_distrib, distributionPost_product, map_sum]

def schwartzL2Product (chi : 𝓢(Spatial, ℂ)) : SpatialL2 →L[ℂ] SpatialL2 :=
 BoundedMultiplier.clm volume chi.toBoundedContinuousFunction

theorem schwartzL2Product_distribution (chi : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
 (schwartzL2Product chi u : 𝓢'(Spatial, ComplexForm)) =
 TemperedDistribution.smulLeftCLM ComplexForm chi (u : 𝓢'(Spatial, ComplexForm)) := by
 exact BoundedMultiplier.clm_toTemperedDistribution chi.toBoundedContinuousFunction
  (by change (chi : Spatial → ℂ).HasTemperateGrowth; fun_prop) u

def cutoffCommutator (chi : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
 ∑ j : Fin 3, (spatialCoefficient j).compLp
  (schwartzL2Product (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi) u)

theorem cutoffCommutator_distribution (chi : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
 (cutoffCommutator chi u : 𝓢'(Spatial, ComplexForm)) =
 ∑ j : Fin 3, distributionPost (spatialCoefficient j)
  (TemperedDistribution.smulLeftCLM ComplexForm
   (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi : 𝓢(Spatial, ℂ))
   (u : 𝓢'(Spatial, ComplexForm))) := by
 unfold cutoffCommutator
 rw [← Lp.toTemperedDistributionCLM_apply, map_sum]
 simp only [Lp.toTemperedDistributionCLM_apply, ← distributionPost_L2,
  schwartzL2Product_distribution]

theorem localized_distribution_H1 (chi : 𝓢(Spatial, ℂ)) (u h : SpatialL2)
 (hh : TemperedDistribution.smulLeftCLM ComplexForm chi
   (spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm))) = (h : 𝓢'(Spatial, ComplexForm))) :
 ∃ v : SpatialH1, EuclideanDerivatives.value v = schwartzL2Product chi u ∧
  spatialH1Operator v = h + cutoffCommutator chi u ∧
  ‖v‖ ≤ ‖schwartzL2Product chi u‖ + (2 * Real.pi)⁻¹ * ‖h + cutoffCommutator chi u‖ := by
 have he : spatialDistributionDirac (schwartzL2Product chi u : 𝓢'(Spatial, ComplexForm)) =
   ((h + cutoffCommutator chi u : SpatialL2) : 𝓢'(Spatial, ComplexForm)) := by
  rw [schwartzL2Product_distribution, spatial_distribution_product, hh,
   ← cutoffCommutator_distribution]
  exact (map_add (Lp.toTemperedDistributionCLM ComplexForm volume 2) h (cutoffCommutator chi u)).symm
 obtain ⟨v, hv, hd, _, hb⟩ := spatial_distribution_L2_energy _ _ he
 exact ⟨v, hv, hd, hb⟩
theorem schwartzL2Product_ae (chi : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
 schwartzL2Product chi u =ᵐ[volume] fun x => chi x • u x :=
 BoundedMultiplier.linearMap_ae volume chi.toBoundedContinuousFunction u

def realSchwartz (chi : 𝓢(Spatial, ℝ)) : 𝓢(Spatial, ℂ) :=
 SchwartzMap.postcompCLM Complex.ofRealCLM chi

@[simp] theorem realSchwartz_apply (chi : 𝓢(Spatial, ℝ)) (x : Spatial) :
 realSchwartz chi x = (chi x : ℂ) := rfl

theorem realSchwartzL2Product_ae (chi : 𝓢(Spatial, ℝ)) (u : SpatialL2) :
 schwartzL2Product (realSchwartz chi) u =ᵐ[volume] fun x => (chi x : ℂ) • u x :=
 schwartzL2Product_ae (realSchwartz chi) u

theorem real_localized_distribution_H1 (chi : 𝓢(Spatial, ℝ)) (u h : SpatialL2)
 (hh : TemperedDistribution.smulLeftCLM ComplexForm (fun x => (chi x : ℂ))
   (spatialDistributionDirac (u : 𝓢'(Spatial, ComplexForm))) = (h : 𝓢'(Spatial, ComplexForm))) :
 ∃ v : SpatialH1, EuclideanDerivatives.value v = schwartzL2Product (realSchwartz chi) u ∧
  spatialH1Operator v = h + cutoffCommutator (realSchwartz chi) u ∧
  ‖v‖ ≤ ‖schwartzL2Product (realSchwartz chi) u‖ +
   (2 * Real.pi)⁻¹ * ‖h + cutoffCommutator (realSchwartz chi) u‖ :=
 localized_distribution_H1 (realSchwartz chi) u h hh
end KnotHolonomy.Dots.Development.EuclideanDirac
