import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoGreen
import KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoIntegration

/-! Genuine ordinary-chart compact integration by parts. Metric and
connection coefficients need only their actual original chart domain.
Closed compact support gives a globally smooth zero germ at every
point outside that domain. No arbitrary off-chart metric is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
open ActualOrdinaryRankTwoGreen ActualNormalRankTwoIntegration

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem ordinaryInverseMetric_contDiffOn
    (g : SmoothMetric (n := n) M) (q : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => ordinaryInverseMetric g q z i j) (extChartAt (𝓡 n) q).target :=
  nativeInverseChartMetricCoefficient_contDiffOn g q i j

theorem ordinaryVolumeDensity_contDiffOn (g : SmoothMetric (n := n) M) (q : M) :
    ContDiffOn ℝ ∞ (ordinaryVolumeDensity g q) (extChartAt (𝓡 n) q).target :=
  (nativeChartMetricDet_contDiffOn g q).sqrt
    (fun z hz => (actualChartMetric_det_pos g q z hz).ne')

theorem ordinaryChristoffel_contDiffOn
    (g : SmoothMetric (n := n) M) (q : M) (a b c : Fin n) :
    ContDiffOn ℝ ∞ (fun z => christoffel g q z a b c) (extChartAt (𝓡 n) q).target :=
  nativeChristoffel_contDiffOn g q a b c

theorem ordinaryRankTwoFlux_contDiffOn
    (g : SmoothMetric (n := n) M) (q : M)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hv : ∀ c d, ContDiff ℝ ∞ (v c d)) (i : Fin n) :
    ContDiffOn ℝ ∞ (ordinaryRaisedFlux g q (ordinaryRankTwoContraction g q u v) i)
      (extChartAt (𝓡 n) q).target := by
  apply (ordinaryVolumeDensity_contDiffOn g q).mul
  apply ContDiffOn.sum
  intro c _
  apply (ordinaryInverseMetric_contDiffOn g q i c).mul
  apply ContDiffOn.sum
  intro b _
  apply ContDiffOn.sum
  intro d _
  exact (ordinaryInverseMetric_contDiffOn g q b d).mul ((hu b).contDiffOn.inner ℝ (hv c d).contDiffOn)

def ordinaryRankTwoFirstPairing (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z * ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
    (ordinaryInverseMetric g q z a c * ordinaryInverseMetric g q z b d) *
      inner ℝ (ordinaryOneDerivative g q B u a b z) (v c d z)

def ordinaryRankTwoSecondPairing (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z * ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
    (ordinaryInverseMetric g q z a c * ordinaryInverseMetric g q z b d) *
      inner ℝ (u b z) (ordinaryTwoDerivative g q B v a c d z)

theorem ordinaryOneDerivative_continuousOn
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (P : Set (Model n)) (hPQ : P ⊆ (extChartAt (𝓡 n) q).target) (hB : ContinuousOn B P)
    (u : Fin n → Model n → W) (hu : ∀ b, ContDiff ℝ ∞ (u b)) (a b : Fin n) :
    ContinuousOn (ordinaryOneDerivative g q B u a b) P := by
  apply (((hu b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.add
      ((hB.clm_apply continuousOn_const).clm_apply (hu b).continuous.continuousOn) |>.sub
  apply continuousOn_finset_sum
  intro e _
  exact ((ordinaryChristoffel_contDiffOn g q e a b).continuousOn.mono hPQ).smul
    (hu e).continuous.continuousOn

theorem ordinaryTwoDerivative_continuousOn
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (P : Set (Model n)) (hPQ : P ⊆ (extChartAt (𝓡 n) q).target) (hB : ContinuousOn B P)
    (v : Fin n → Fin n → Model n → W) (hv : ∀ c d, ContDiff ℝ ∞ (v c d)) (a c d : Fin n) :
    ContinuousOn (ordinaryTwoDerivative g q B v a c d) P := by
  have hbase : ContinuousOn (fun z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a) +
      B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v c d z)) P :=
    (((hv c d).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.add
    ((hB.clm_apply continuousOn_const).clm_apply (hv c d).continuous.continuousOn)
  have hfirst : ContinuousOn (fun z => ∑ e : Fin n,
      christoffel g q z e a c • v e d z) P := by
    apply continuousOn_finset_sum
    intro e _
    exact ((ordinaryChristoffel_contDiffOn g q e a c).continuousOn.mono hPQ).smul
      (hv e d).continuous.continuousOn
  apply (hbase.sub hfirst).sub
  apply continuousOn_finset_sum
  intro e _
  exact ((ordinaryChristoffel_contDiffOn g q e a d).continuousOn.mono hPQ).smul
    (hv c e).continuous.continuousOn

/-- Genuine compact integration by parts, with L1 of both original
ordered contractions as part of the conclusion. P lies in the original
region where the connection is smooth and metric compatible. -/
theorem ordinaryRankTwoGreen_compact_integral
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (P : Set (Model n)) (hP : IsCompact P)
    (hPQ : P ⊆ (extChartAt (𝓡 n) q).target) (hB : ContinuousOn B P)
    (hskew : ∀ z ∈ P, ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hv : ∀ c d, ContDiff ℝ ∞ (v c d))
    (hvs : ∀ c d, tsupport (v c d) ⊆ P) :
    IntegrableOn (ordinaryRankTwoFirstPairing g q B u v) P ∧
      IntegrableOn (ordinaryRankTwoSecondPairing g q B u v) P ∧
      (∫ z in P, ordinaryRankTwoFirstPairing g q B u v z) =
        -(∫ z in P, ordinaryRankTwoSecondPairing g q B u v z) := by
  have hL : ContinuousOn (ordinaryRankTwoFirstPairing g q B u v) P := by
    apply ((ordinaryVolumeDensity_contDiffOn g q).continuousOn.mono hPQ).mul
    apply continuousOn_finset_sum
    intro a _
    apply continuousOn_finset_sum
    intro c _
    apply continuousOn_finset_sum
    intro b _
    apply continuousOn_finset_sum
    intro d _
    exact (((ordinaryInverseMetric_contDiffOn g q a c).continuousOn.mono hPQ).mul
      ((ordinaryInverseMetric_contDiffOn g q b d).continuousOn.mono hPQ)).mul
      ((ordinaryOneDerivative_continuousOn g q B P hPQ hB u hu a b).inner
        (hv c d).continuous.continuousOn)
  have hR : ContinuousOn (ordinaryRankTwoSecondPairing g q B u v) P := by
    apply ((ordinaryVolumeDensity_contDiffOn g q).continuousOn.mono hPQ).mul
    apply continuousOn_finset_sum
    intro a _
    apply continuousOn_finset_sum
    intro c _
    apply continuousOn_finset_sum
    intro b _
    apply continuousOn_finset_sum
    intro d _
    exact (((ordinaryInverseMetric_contDiffOn g q a c).continuousOn.mono hPQ).mul
      ((ordinaryInverseMetric_contDiffOn g q b d).continuousOn.mono hPQ)).mul
      ((hu b).continuous.continuousOn.inner
        (ordinaryTwoDerivative_continuousOn g q B P hPQ hB v hv a c d))
  have hLI : IntegrableOn (ordinaryRankTwoFirstPairing g q B u v) P := hL.integrableOn_compact hP
  have hRI : IntegrableOn (ordinaryRankTwoSecondPairing g q B u v) P := hR.integrableOn_compact hP
  refine ⟨hLI,hRI,?_⟩
  let flux := ordinaryRaisedFlux g q (ordinaryRankTwoContraction g q u v)
  have hfs (i : Fin n) : tsupport (flux i) ⊆ P := by
    apply closure_minimal ?_ hP.isClosed
    intro z hz
    by_contra hzP
    have hvzero (c d : Fin n) : v c d z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hzP (hvs c d h))
    apply hz
    simp only [flux,ordinaryRaisedFlux,ordinaryRankTwoContraction,hvzero,inner_zero_right,
      mul_zero,Finset.sum_const_zero]
  have hf (i : Fin n) : ContDiff ℝ ∞ (flux i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ (extChartAt (𝓡 n) q).target
    · exact (ordinaryRankTwoFlux_contDiffOn g q u v hu hv i).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz)
    · have hzero : z ∉ tsupport (flux i) := fun hh => hz (hPQ (hfs i hh))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (flux i)).isOpen_compl.mem_nhds hzero] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  have hfc (i : Fin n) : HasCompactSupport (flux i) :=
    hP.of_isClosed_subset (isClosed_tsupport _) (hfs i)
  have hdfI (i : Fin n) : IntegrableOn
      (fun z => fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) P :=
    (((hf i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact hP
  have hdf0 (i : Fin n) : (∫ z in P,
      fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) = 0 :=
    compact_partial_integral_zero (flux i) (hf i) (hfc i) P (hfs i) _
  have hsum : (∫ z in P, ordinaryRankTwoFirstPairing g q B u v z + ordinaryRankTwoSecondPairing g q B u v z) = 0 := by
    calc
      _ = ∫ z in P, ∑ i : Fin n, fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        apply setIntegral_congr_fun hP.measurableSet
        intro z hz
        have h := ordinaryRankTwoGreen_pointwise g q B u v z (hPQ hz)
          (fun b => (hu b).differentiable (by simp) z)
          (fun c d => (hv c d).differentiable (by simp) z) (hskew z hz)
        simpa only [ordinaryRankTwoFirstPairing,ordinaryRankTwoSecondPairing,mul_add,
          Finset.sum_add_distrib] using h.symm
      _ = ∑ i : Fin n, ∫ z in P,
          fderiv ℝ (flux i) z (EuclideanSpace.basisFun (Fin n) ℝ i) :=
        integral_finset_sum _ (fun i _ => hdfI i)
      _ = 0 := by simp only [hdf0,Finset.sum_const_zero]
  rw [integral_add hLI hRI] at hsum
  linarith only [hsum]

#print axioms ordinaryRankTwoGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoIntegration
end
