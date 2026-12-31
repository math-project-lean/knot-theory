import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixDistributionAction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def matrixL2Entry (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : SpatialL2) (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) : SpatialL2 :=
 (formCoordinateEmbedding i c).compLp
  (BoundedMultiplier.clm volume (matrixEntrySchwartz a i c j d).toBoundedContinuousFunction
   ((formCoordinate j d).compLp u))

theorem matrixL2Entry_ae (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : SpatialL2) (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) :
 matrixL2Entry a u i c j d =ᵐ[volume]
 fun x => (a x (formBasisVector j d) i c * u x j d) • formBasisVector i c := by
 filter_upwards [(formCoordinateEmbedding i c).coeFn_compLp
   (BoundedMultiplier.clm volume (matrixEntrySchwartz a i c j d).toBoundedContinuousFunction
    ((formCoordinate j d).compLp u)),
  BoundedMultiplier.linearMap_ae volume
   (matrixEntrySchwartz a i c j d).toBoundedContinuousFunction
    ((formCoordinate j d).compLp u), (formCoordinate j d).coeFn_compLp u] with x he hm hc
 change matrixL2Entry a u i c j d x = _ at he
 rw [he, BoundedMultiplier.clm_apply, hm, hc]
 rfl

theorem matrix_entry_contract (A : ComplexForm →L[ℂ] ComplexForm)
 (u : ComplexForm) (i : Fin 4) (c : Fin 3) :
 (∑ j : Fin 4, ∑ d : Fin 3, A (formBasisVector j d) i c * u j d) = A u i c := by
 have h := congrArg (fun v : ComplexForm => formCoordinate i c (A v))
  (form_coordinate_reconstruction u)
 simpa only [map_sum, map_smul, formCoordinate_apply, smul_eq_mul, mul_comm] using h

theorem matrix_entry_reconstruction (A : ComplexForm →L[ℂ] ComplexForm)
 (u : ComplexForm) :
 (∑ i : Fin 4, ∑ c : Fin 3, ∑ j : Fin 4, ∑ d : Fin 3,
 (A (formBasisVector j d) i c * u j d) • formBasisVector i c) = A u := by
 simp_rw [← Finset.sum_smul, matrix_entry_contract]
 exact form_coordinate_reconstruction (A u)

theorem finite_L2_sum_ae {ι : Type*} (s : Finset ι)
 (f : ι → SpatialL2) (g : ι → Spatial → ComplexForm)
 (h : ∀ i ∈ s, f i =ᵐ[volume] g i) :
 (∑ i ∈ s, f i : SpatialL2) =ᵐ[volume] fun x => ∑ i ∈ s, g i x := by
 exact (Lp.coeFn_fun_finsetSum s f).trans (by
  filter_upwards [eventuallyEq_sum h] with x hx
  simpa only [Finset.sum_apply] using hx)


def matrixL2Expansion (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : SpatialL2) : SpatialL2 :=
 ∑ i : Fin 4, ∑ c : Fin 3, ∑ j : Fin 4, ∑ d : Fin 3, matrixL2Entry a u i c j d

theorem matrixL2Expansion_eq (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : SpatialL2) : matrixL2Expansion a u = matrixL2Multiplier a.toBoundedContinuousFunction u := by
 have h : matrixL2Expansion a u =ᵐ[volume] fun x =>
   ∑ i : Fin 4, ∑ c : Fin 3, ∑ j : Fin 4, ∑ d : Fin 3,
    (a x (formBasisVector j d) i c * u x j d) • formBasisVector i c := by
  apply finite_L2_sum_ae
  intro i _
  apply finite_L2_sum_ae
  intro c _
  apply finite_L2_sum_ae
  intro j _
  apply finite_L2_sum_ae
  intro d _
  exact matrixL2Entry_ae a u i c j d
 apply Lp.ext
 filter_upwards [h, matrixL2Multiplier_ae a.toBoundedContinuousFunction u] with x hx hy
 rw [hx, hy]
 exact matrix_entry_reconstruction (a x) (u x)

theorem matrixL2Entry_distribution (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : SpatialL2) (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) :
 (matrixL2Entry a u i c j d : 𝓢'(Spatial, ComplexForm)) =
 distributionPost (formCoordinateEmbedding i c)
  (TemperedDistribution.smulLeftCLM ℂ (matrixEntrySchwartz a i c j d)
   (distributionPost (formCoordinate j d) (u : 𝓢'(Spatial, ComplexForm)))) := by
 unfold matrixL2Entry
 rw [← distributionPost_L2, BoundedMultiplier.clm_toTemperedDistribution _
  (by change ((matrixEntrySchwartz a i c j d) : Spatial → ℂ).HasTemperateGrowth; fun_prop),
  ← distributionPost_L2]
 rfl

theorem matrixL2Multiplier_distribution
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) (u : SpatialL2) :
 (matrixL2Multiplier a.toBoundedContinuousFunction u : 𝓢'(Spatial, ComplexForm)) =
 matrixDistributionAction a (u : 𝓢'(Spatial, ComplexForm)) := by
 rw [← matrixL2Expansion_eq]
 unfold matrixL2Expansion matrixDistributionAction
 simp only [← Lp.toTemperedDistributionCLM_apply, map_sum]
 simp only [Lp.toTemperedDistributionCLM_apply, matrixL2Entry_distribution]
end KnotHolonomy.Dots.Development.EuclideanDirac
