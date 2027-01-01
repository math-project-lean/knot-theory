import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoIntegration

/-! Original ordinary-chart scalar Green identity, with the actual metric
density and Levi-Civita terms. Compact support in the original chart
removes off-chart values and supplies absolute L1 of both pairings. The
original-reference skew law will be supplied by the physical caller. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryScalarGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoGreen
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoIntegration

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def ordinaryScalarDerivative (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → W) (a : Fin n) (z : Model n) : W :=
  fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ a) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ a) (f z)

def ordinaryScalarFirstPairing (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (f : Model n → W) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z * ∑ a : Fin n, ∑ b : Fin n,
    ordinaryInverseMetric g q z a b * inner ℝ (ordinaryOneDerivative g q B u a b z) (f z)

def ordinaryScalarSecondPairing (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (f : Model n → W) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z * ∑ a : Fin n, ∑ b : Fin n,
    ordinaryInverseMetric g q z a b * inner ℝ (u b z) (ordinaryScalarDerivative B f a z)

theorem ordinaryScalarGreen_pointwise
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (f : Model n → W) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z) (hf : DifferentiableAt ℝ f z)
    (hskew : ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0) :
    (∑ i : Fin n, fderiv ℝ (ordinaryRaisedFlux g q (fun b y => inner ℝ (u b y) (f y)) i) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      ordinaryScalarFirstPairing g q B u f z + ordinaryScalarSecondPairing g q B u f z := by
  rw [ordinaryRaisedFlux_divergence g q _ z hz (fun b => (hu b).inner ℝ hf)]
  have hder (a b : Fin n) :
      fderiv ℝ (fun y => inner ℝ (u b y) (f y)) z (EuclideanSpace.basisFun (Fin n) ℝ a) -
        (∑ e : Fin n, christoffel g q z e a b * inner ℝ (u e z) (f z)) =
      inner ℝ (ordinaryOneDerivative g q B u a b z) (f z) +
        inner ℝ (u b z) (ordinaryScalarDerivative B f a z) := by
    rw [fderiv_inner_apply ℝ (hu b) hf]
    simp only [ordinaryOneDerivative,ordinaryScalarDerivative,inner_add_left,inner_sub_left,
      sum_inner,real_inner_smul_left,inner_add_right]
    linarith only [hskew (u b z) (f z) (EuclideanSpace.basisFun (Fin n) ℝ a)]
  simp_rw [hder]
  simp only [ordinaryScalarFirstPairing,ordinaryScalarSecondPairing,mul_add,Finset.sum_add_distrib]

theorem ordinaryScalarGreen_compact_integral
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (P : Set (Model n)) (hP : IsCompact P)
    (hPQ : P ⊆ (extChartAt (𝓡 n) q).target) (hB : ContinuousOn B P)
    (hskew : ∀ z ∈ P, ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0)
    (u : Fin n → Model n → W) (f : Model n → W)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ P) :
    IntegrableOn (ordinaryScalarFirstPairing g q B u f) P ∧
      IntegrableOn (ordinaryScalarSecondPairing g q B u f) P ∧
      (∫ z in P, ordinaryScalarFirstPairing g q B u f z) =
        -(∫ z in P, ordinaryScalarSecondPairing g q B u f z) := by
  have hD (a : Fin n) : ContinuousOn (ordinaryScalarDerivative B f a) P :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).add
      ((hB.clm_apply continuousOn_const).clm_apply hf.continuous.continuousOn)
  have hL : ContinuousOn (ordinaryScalarFirstPairing g q B u f) P := by
    apply ((ordinaryVolumeDensity_contDiffOn g q).continuousOn.mono hPQ).mul
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro b _
    exact ((ordinaryInverseMetric_contDiffOn g q a b).continuousOn.mono hPQ).mul
      ((ordinaryOneDerivative_continuousOn g q B P hPQ hB u hu a b).inner hf.continuous.continuousOn)
  have hR : ContinuousOn (ordinaryScalarSecondPairing g q B u f) P := by
    apply ((ordinaryVolumeDensity_contDiffOn g q).continuousOn.mono hPQ).mul
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro b _
    exact ((ordinaryInverseMetric_contDiffOn g q a b).continuousOn.mono hPQ).mul
      ((hu b).continuous.continuousOn.inner (hD a))
  have hLI : IntegrableOn (ordinaryScalarFirstPairing g q B u f) P := hL.integrableOn_compact hP
  have hRI : IntegrableOn (ordinaryScalarSecondPairing g q B u f) P := hR.integrableOn_compact hP
  refine ⟨hLI,hRI,?_⟩
  let flux := ordinaryRaisedFlux g q (fun b y => inner ℝ (u b y) (f y))
  have hfluxOn (i : Fin n) : ContDiffOn ℝ ∞ (flux i) (extChartAt (𝓡 n) q).target := by
    apply (ordinaryVolumeDensity_contDiffOn g q).mul
    apply ContDiffOn.sum
    intro b _
    exact (ordinaryInverseMetric_contDiffOn g q i b).mul ((hu b).contDiffOn.inner ℝ hf.contDiffOn)
  have hs (i : Fin n) : tsupport (flux i) ⊆ P := by
    apply closure_minimal ?_ hP.isClosed
    intro z hz
    by_contra hzP
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzP (hfs h))
    apply hz
    simp only [flux,ordinaryRaisedFlux,hf0,inner_zero_right,mul_zero,Finset.sum_const_zero]
  have hflux (i : Fin n) : ContDiff ℝ ∞ (flux i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ (extChartAt (𝓡 n) q).target
    · exact (hfluxOn i).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hz)
    · have hz0 : z ∉ tsupport (flux i) := fun hh => hz (hPQ (hs i hh))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (flux i)).isOpen_compl.mem_nhds hz0] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  have hc (i : Fin n) : HasCompactSupport (flux i) := hP.of_isClosed_subset (isClosed_tsupport _) (hs i)
  have hI (i : Fin n) : IntegrableOn
      (fun z => fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) P :=
    (((hflux i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact hP
  have hz (i : Fin n) : (∫ z in P, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0 :=
    compact_partial_integral_zero (flux i) (hflux i) (hc i) P (hs i) _
  have hsum : (∫ z in P, ordinaryScalarFirstPairing g q B u f z + ordinaryScalarSecondPairing g q B u f z) = 0 := by
    calc
      _ = ∫ z in P, ∑ i : Fin n, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        apply setIntegral_congr_fun hP.measurableSet
        intro z hzP
        exact (ordinaryScalarGreen_pointwise g q B u f z (hPQ hzP)
          (fun b => (hu b).differentiable (by simp) z) (hf.differentiable (by simp) z) (hskew z hzP)).symm
      _ = ∑ i : Fin n, ∫ z in P, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) :=
        integral_finset_sum _ (fun i _ => hI i)
      _ = 0 := by simp only [hz,Finset.sum_const_zero]
  rw [integral_add hLI hRI] at hsum
  linarith only [hsum]

#print axioms ordinaryScalarGreen_pointwise
#print axioms ordinaryScalarGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryScalarGreen
end
