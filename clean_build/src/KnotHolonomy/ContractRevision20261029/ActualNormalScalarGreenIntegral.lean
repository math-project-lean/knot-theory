import KnotHolonomy.ContractRevision20261029.ActualNormalCovariantGreenIntegral

set_option synthInstance.maxHeartbeats 1000000

/-! The scalar-row companion of the actual rank-two Green identity.
Only smooth comparison fields occur. The original reference skew law and
literal physical density are supplied from the original geometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalScalarGreenIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration
open KnotHolonomy.ContractRevision20261029.ActualNormalCoverDensity

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def modelScalarDerivative (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → W) (a : Fin n) (z : Model n) : W :=
  fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ a) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ a) (f z)

def modelScalarFirstPairing (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (f : Model n → W) (z : Model n) : ℝ :=
  modelVolumeDensity g z * ∑ a : Fin n, ∑ b : Fin n,
    modelInverseMetric g z a b * inner ℝ (modelOneDerivative g B u a b z) (f z)

def modelScalarSecondPairing (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (f : Model n → W) (z : Model n) : ℝ :=
  modelVolumeDensity g z * ∑ a : Fin n, ∑ b : Fin n,
    modelInverseMetric g z a b * inner ℝ (u b z) (modelScalarDerivative B f a z)

theorem modelScalarGreen_pointwise
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (f : Model n → W) (z : Model n)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z) (hf : DifferentiableAt ℝ f z)
    (hskew : ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0) :
    (∑ i : Fin n, fderiv ℝ (modelRaisedFlux g (fun b y => inner ℝ (u b y) (f y)) i) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      modelScalarFirstPairing g B u f z + modelScalarSecondPairing g B u f z := by
  rw [modelRaisedFlux_divergence g _ z (fun b => (hu b).inner ℝ hf)]
  have hder (a b : Fin n) :
      fderiv ℝ (fun y => inner ℝ (u b y) (f y)) z (EuclideanSpace.basisFun (Fin n) ℝ a) -
        (∑ e : Fin n, christoffel g (0 : Model n) z e a b * inner ℝ (u e z) (f z)) =
      inner ℝ (modelOneDerivative g B u a b z) (f z) +
        inner ℝ (u b z) (modelScalarDerivative B f a z) := by
    rw [fderiv_inner_apply ℝ (hu b) hf]
    simp only [modelOneDerivative,modelScalarDerivative,inner_add_left,inner_sub_left,
      sum_inner,real_inner_smul_left,inner_add_right]
    linarith only [hskew (u b z) (f z) (EuclideanSpace.basisFun (Fin n) ℝ a)]
  simp_rw [hder]
  simp only [modelScalarFirstPairing,modelScalarSecondPairing,mul_add,Finset.sum_add_distrib]

theorem modelScalarGreen_compact_integral
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (P : Set (Model n)) (hP : IsCompact P) (hB : ContinuousOn B P)
    (hskew : ∀ z ∈ P, ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0)
    (u : Fin n → Model n → W) (f : Model n → W)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ P) :
    IntegrableOn (modelScalarFirstPairing g B u f) P ∧
      IntegrableOn (modelScalarSecondPairing g B u f) P ∧
      (∫ z in P, modelScalarFirstPairing g B u f z) =
        -(∫ z in P, modelScalarSecondPairing g B u f z) := by
  have hD (a : Fin n) : ContinuousOn (modelScalarDerivative B f a) P :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).add
      ((hB.clm_apply continuousOn_const).clm_apply hf.continuous.continuousOn)
  have hL : ContinuousOn (modelScalarFirstPairing g B u f) P := by
    apply (modelVolumeDensity_contDiff g).continuous.continuousOn.mul
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro b _
    exact (modelInverseMetric_contDiff g a b).continuous.continuousOn.mul
      ((modelOneDerivative_continuousOn g B P hB u hu a b).inner hf.continuous.continuousOn)
  have hR : ContinuousOn (modelScalarSecondPairing g B u f) P := by
    apply (modelVolumeDensity_contDiff g).continuous.continuousOn.mul
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro b _
    exact (modelInverseMetric_contDiff g a b).continuous.continuousOn.mul
      ((hu b).continuous.continuousOn.inner (hD a))
  have hLI : IntegrableOn (modelScalarFirstPairing g B u f) P := hL.integrableOn_compact hP
  have hRI : IntegrableOn (modelScalarSecondPairing g B u f) P := hR.integrableOn_compact hP
  refine ⟨hLI,hRI,?_⟩
  let flux := modelRaisedFlux g (fun b y => inner ℝ (u b y) (f y))
  have hflux (i : Fin n) : ContDiff ℝ ∞ (flux i) := by
    apply (modelVolumeDensity_contDiff g).mul
    apply ContDiff.sum
    intro b _
    exact (modelInverseMetric_contDiff g i b).mul ((hu b).inner ℝ hf)
  have hs (i : Fin n) : tsupport (flux i) ⊆ P := by
    apply closure_minimal ?_ hP.isClosed
    intro z hz
    by_contra hzP
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzP (hfs h))
    apply hz
    simp only [flux,modelRaisedFlux,hf0,inner_zero_right,mul_zero,Finset.sum_const_zero]
  have hc (i : Fin n) : HasCompactSupport (flux i) := hP.of_isClosed_subset (isClosed_tsupport _) (hs i)
  have hI (i : Fin n) : IntegrableOn
      (fun z => fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) P :=
    (((hflux i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact hP
  have hz (i : Fin n) : (∫ z in P, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0 :=
    compact_partial_integral_zero (flux i) (hflux i) (hc i) P (hs i) _
  have hsum : (∫ z in P, modelScalarFirstPairing g B u f z + modelScalarSecondPairing g B u f z) = 0 := by
    calc
      _ = ∫ z in P, ∑ i : Fin n, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        apply setIntegral_congr_fun hP.measurableSet
        intro z hzP
        exact (modelScalarGreen_pointwise g B u f z
          (fun b => (hu b).differentiable (by simp) z) (hf.differentiable (by simp) z) (hskew z hzP)).symm
      _ = ∑ i : Fin n, ∫ z in P, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) :=
        integral_finset_sum _ (fun i _ => hI i)
      _ = 0 := by simp only [hz,Finset.sum_const_zero]
  rw [integral_add hLI hRI] at hsum
  linarith only [hsum]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

/-- The scalar row uses the SAME original density, reference and LC
coefficients, with all geometric hypotheses discharged internally. -/
theorem actualNormalScalarGreen_compact_integral
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPcover : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ P) :
    let g := actualAtlasCoverSmoothMetric S hS s
    let B := referenceCoverCoefficients S hS s
    let L := fun z => (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      ∑ a : Fin 4, ∑ b : Fin 4, modelInverseMetric g z a b * inner ℝ (modelOneDerivative g B u a b z) (f z)
    let R := fun z => (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      ∑ a : Fin 4, ∑ b : Fin 4, modelInverseMetric g z a b * inner ℝ (u b z) (modelScalarDerivative B f a z)
    IntegrableOn L P ∧ IntegrableOn R P ∧ (∫ z in P, L z) = -(∫ z in P, R z) := by
  have h := modelScalarGreen_compact_integral (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) P hP
    ((referenceCoverCoefficients_condition S hS s).1.continuousOn.mono hPcover)
    (fun z hz x y w => (referenceCoverCoefficients_condition S hS s).2.1 z (hPcover hz) w x y)
    u f hu hf hfs
  refine ⟨h.1.congr ?_,h.2.1.congr ?_,?_⟩
  · filter_upwards [] with z
    simp only [modelScalarFirstPairing,modelVolumeDensity,actualAtlasCoverSmoothMetric_sqrt_det]
  · filter_upwards [] with z
    simp only [modelScalarSecondPairing,modelVolumeDensity,actualAtlasCoverSmoothMetric_sqrt_det]
  · simpa only [modelScalarFirstPairing,modelScalarSecondPairing,modelVolumeDensity,
      actualAtlasCoverSmoothMetric_sqrt_det] using h.2.2

#print axioms modelScalarGreen_pointwise
#print axioms modelScalarGreen_compact_integral
#print axioms actualNormalScalarGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalScalarGreenIntegral
end
