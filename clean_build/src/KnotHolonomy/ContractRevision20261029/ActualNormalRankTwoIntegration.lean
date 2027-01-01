import KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen

/-! Compact rank-two integration by parts for the same metric and
connection. All integrability is supplied by smooth comparison fields on
the actual compact set; no weak unknown has a derivative as a premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem modelInverseMetric_contDiff
    (g : SmoothMetric (n := n) (Model n)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun z => modelInverseMetric g z i j) := by
  apply contDiffOn_univ.mp
  simpa only [modelInverseMetric,extChartAt_model_space_eq_id,PartialEquiv.refl_target] using
    nativeInverseChartMetricCoefficient_contDiffOn g (0 : Model n) i j

theorem modelVolumeDensity_contDiff (g : SmoothMetric (n := n) (Model n)) :
    ContDiff ℝ ∞ (modelVolumeDensity g) := by
  have hg : ContDiff ℝ ∞ (fun z => (chartMetric g (0 : Model n) z).det) := by
    apply contDiffOn_univ.mp
    simpa only [extChartAt_model_space_eq_id,PartialEquiv.refl_target] using
      nativeChartMetricDet_contDiffOn g (0 : Model n)
  exact hg.sqrt (fun z => (actualChartMetric_det_pos g (0 : Model n) z (by
    simp only [extChartAt_model_space_eq_id,PartialEquiv.refl_target,mem_univ])).ne')

theorem modelChristoffel_contDiff
    (g : SmoothMetric (n := n) (Model n)) (a b c : Fin n) :
    ContDiff ℝ ∞ (fun z => christoffel g (0 : Model n) z a b c) := by
  apply contDiffOn_univ.mp
  simpa only [extChartAt_model_space_eq_id,PartialEquiv.refl_target] using
    nativeChristoffel_contDiffOn g (0 : Model n) a b c

theorem modelRankTwoFlux_contDiff
    (g : SmoothMetric (n := n) (Model n))
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hv : ∀ c d, ContDiff ℝ ∞ (v c d)) (i : Fin n) :
    ContDiff ℝ ∞ (modelRaisedFlux g (modelRankTwoContraction g u v) i) := by
  apply (modelVolumeDensity_contDiff g).mul
  apply ContDiff.sum
  intro c _
  apply (modelInverseMetric_contDiff g i c).mul
  apply ContDiff.sum
  intro b _
  apply ContDiff.sum
  intro d _
  exact (modelInverseMetric_contDiff g b d).mul ((hu b).inner ℝ (hv c d))

theorem compact_partial_integral_zero
    (f : Model n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (P : Set (Model n)) (hsub : tsupport f ⊆ P) (e : Model n) :
    (∫ z in P, fderiv ℝ f z e) = 0 := by
  have hzero : (∫ z, fderiv ℝ f z e) = 0 := by
    have h := nativeLocalSmooth_partial_test_identity univ isOpen_univ
      (fun _ : Model n => (1 : ℝ)) contDiffOn_const e f hf hfc (subset_univ _)
    simpa using h.symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_),hzero]
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hsub h))]
  rfl

def modelRankTwoFirstPairing (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n) : ℝ :=
  modelVolumeDensity g z * ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
    (modelInverseMetric g z a c * modelInverseMetric g z b d) *
      inner ℝ (modelOneDerivative g B u a b z) (v c d z)

def modelRankTwoSecondPairing (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n) : ℝ :=
  modelVolumeDensity g z * ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
    (modelInverseMetric g z a c * modelInverseMetric g z b d) *
      inner ℝ (u b z) (modelTwoDerivative g B v a c d z)

theorem modelOneDerivative_continuousOn
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (P : Set (Model n)) (hB : ContinuousOn B P)
    (u : Fin n → Model n → W) (hu : ∀ b, ContDiff ℝ ∞ (u b)) (a b : Fin n) :
    ContinuousOn (modelOneDerivative g B u a b) P := by
  apply (((hu b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.add
      ((hB.clm_apply continuousOn_const).clm_apply (hu b).continuous.continuousOn) |>.sub
  apply continuousOn_finset_sum
  intro e _
  exact (modelChristoffel_contDiff g e a b).continuous.continuousOn.smul
    (hu e).continuous.continuousOn

theorem modelTwoDerivative_continuousOn
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (P : Set (Model n)) (hB : ContinuousOn B P)
    (v : Fin n → Fin n → Model n → W) (hv : ∀ c d, ContDiff ℝ ∞ (v c d)) (a c d : Fin n) :
    ContinuousOn (modelTwoDerivative g B v a c d) P := by
  have hbase : ContinuousOn (fun z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a) +
      B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v c d z)) P :=
    (((hv c d).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.add
    ((hB.clm_apply continuousOn_const).clm_apply (hv c d).continuous.continuousOn)
  have hfirst : ContinuousOn (fun z => ∑ e : Fin n,
      christoffel g (0 : Model n) z e a c • v e d z) P := by
    apply continuousOn_finset_sum
    intro e _
    exact (modelChristoffel_contDiff g e a c).continuous.continuousOn.smul
      (hv e d).continuous.continuousOn
  apply (hbase.sub hfirst).sub
  apply continuousOn_finset_sum
  intro e _
  exact (modelChristoffel_contDiff g e a d).continuous.continuousOn.smul
    (hv c e).continuous.continuousOn

/-- Genuine compact integration by parts, with L1 of both original
ordered contractions as part of the conclusion. P lies in the original
region where the connection is smooth and metric compatible. -/
theorem modelRankTwoGreen_compact_integral
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (P : Set (Model n)) (hP : IsCompact P) (hB : ContinuousOn B P)
    (hskew : ∀ z ∈ P, ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hv : ∀ c d, ContDiff ℝ ∞ (v c d))
    (hvs : ∀ c d, tsupport (v c d) ⊆ P) :
    IntegrableOn (modelRankTwoFirstPairing g B u v) P ∧
      IntegrableOn (modelRankTwoSecondPairing g B u v) P ∧
      (∫ z in P, modelRankTwoFirstPairing g B u v z) =
        -(∫ z in P, modelRankTwoSecondPairing g B u v z) := by
  have hL : ContinuousOn (modelRankTwoFirstPairing g B u v) P := by
    apply (modelVolumeDensity_contDiff g).continuous.continuousOn.mul
    apply continuousOn_finset_sum
    intro a _
    apply continuousOn_finset_sum
    intro c _
    apply continuousOn_finset_sum
    intro b _
    apply continuousOn_finset_sum
    intro d _
    exact ((modelInverseMetric_contDiff g a c).continuous.continuousOn.mul
      (modelInverseMetric_contDiff g b d).continuous.continuousOn).mul
      ((modelOneDerivative_continuousOn g B P hB u hu a b).inner
        (hv c d).continuous.continuousOn)
  have hR : ContinuousOn (modelRankTwoSecondPairing g B u v) P := by
    apply (modelVolumeDensity_contDiff g).continuous.continuousOn.mul
    apply continuousOn_finset_sum
    intro a _
    apply continuousOn_finset_sum
    intro c _
    apply continuousOn_finset_sum
    intro b _
    apply continuousOn_finset_sum
    intro d _
    exact ((modelInverseMetric_contDiff g a c).continuous.continuousOn.mul
      (modelInverseMetric_contDiff g b d).continuous.continuousOn).mul
      ((hu b).continuous.continuousOn.inner
        (modelTwoDerivative_continuousOn g B P hB v hv a c d))
  have hLI : IntegrableOn (modelRankTwoFirstPairing g B u v) P := hL.integrableOn_compact hP
  have hRI : IntegrableOn (modelRankTwoSecondPairing g B u v) P := hR.integrableOn_compact hP
  refine ⟨hLI,hRI,?_⟩
  let flux := modelRaisedFlux g (modelRankTwoContraction g u v)
  have hf (i : Fin n) : ContDiff ℝ ∞ (flux i) := modelRankTwoFlux_contDiff g u v hu hv i
  have hfs (i : Fin n) : tsupport (flux i) ⊆ P := by
    apply closure_minimal ?_ hP.isClosed
    intro z hz
    by_contra hzP
    have hvzero (c d : Fin n) : v c d z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hzP (hvs c d h))
    apply hz
    simp only [flux,modelRaisedFlux,modelRankTwoContraction,hvzero,inner_zero_right,
      mul_zero,Finset.sum_const_zero]
  have hfc (i : Fin n) : HasCompactSupport (flux i) :=
    hP.of_isClosed_subset (isClosed_tsupport _) (hfs i)
  have hdfI (i : Fin n) : IntegrableOn
      (fun z => fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) P :=
    (((hf i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact hP
  have hdf0 (i : Fin n) : (∫ z in P,
      fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0 :=
    compact_partial_integral_zero (flux i) (hf i) (hfc i) P (hfs i) _
  have hsum : (∫ z in P, modelRankTwoFirstPairing g B u v z + modelRankTwoSecondPairing g B u v z) = 0 := by
    calc
      _ = ∫ z in P, ∑ i : Fin n, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        apply setIntegral_congr_fun hP.measurableSet
        intro z hz
        have h := modelRankTwoGreen_pointwise g B u v z
          (fun b => (hu b).differentiable (by simp) z)
          (fun c d => (hv c d).differentiable (by simp) z) (hskew z hz)
        simpa only [modelRankTwoFirstPairing,modelRankTwoSecondPairing,mul_add,
          Finset.sum_add_distrib] using h.symm
      _ = ∑ i : Fin n, ∫ z in P,
          fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) :=
        integral_finset_sum _ (fun i _ => hdfI i)
      _ = 0 := by simp only [hdf0,Finset.sum_const_zero]
  rw [integral_add hLI hRI] at hsum
  linarith only [hsum]

#print axioms compact_partial_integral_zero
#print axioms modelRankTwoGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration
end
