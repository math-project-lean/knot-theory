import KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeMetricNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! The original six-shuffle Cartan trace, original signed metric volume,
and original ordered tensor norm give the exact physical ASD energy density.
The same F is used throughout. Its L2 coefficient suffices for the resulting
ASD density's integrability; no moving-frame measurability is assumed. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeMetricCoordinates NativeCurvatureTraceBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

section Pairing
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Moving the actual exterior-square frame matrix through the actual real
inner product gives its actual transpose, without an orthogonality premise. -/
theorem coefficientPullback_inner_sum
    (R : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 6 → W) :
    (∑ k : Fin 6, inner ℝ (actualTwoFormCoefficientPullback R a k) (b k)) =
      ∑ k : Fin 6, inner ℝ (a k) (actualTwoFormCoefficientPullback Rᵀ b k) := by
  simp only [actualTwoFormCoefficientPullback, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end Pairing

universe u v
variable (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

def sixTrace (c : Fin 6 → AdjointFiber V) : ℝ :=
  ∑ k : Fin 6, realTraceProduct V (c k) (c (ASDGeometry.complementaryPair k))

/-- The same six-shuffle trace has precisely the four-frame determinant
factor under the actual exterior-square coefficient change. -/
theorem sixTrace_pullback (R : Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin 6 → AdjointFiber V) :
    sixTrace V (actualTwoFormCoefficientPullback R c) = R.det * sixTrace V c := by
  simp only [sixTrace, realTraceProduct_eq, ← Finset.mul_sum]
  change -2 * (∑ k : Fin 6,
    inner ℝ (actualTwoFormCoefficientPullback R c k)
      (actualTwoFormCoefficientHodge (actualTwoFormCoefficientPullback R c) k)) =
    R.det * (-2 * ∑ k : Fin 6, inner ℝ (c k) (actualTwoFormCoefficientHodge c k))
  rw [coefficientPullback_inner_sum]
  have h := actualTwoFormCoefficientPullback_hodge_transpose Rᵀ c
  simp only [Matrix.transpose_transpose, Matrix.det_transpose] at h
  rw [h]
  simp only [real_inner_smul_right, ← Finset.mul_sum]
  ring

/-- Exact Frobenius energy normalization on an actual anti-self-dual
coefficient array with the original orientation sign. -/
theorem sixTrace_sign_of_anti (s : ℝ) (c : Fin 6 → AdjointFiber V)
    (h : ∀ k, s • c (ASDGeometry.complementaryPair k) = -c k) :
    s * sixTrace V c = 2 * ∑ k : Fin 6, ‖c k‖^2 := by
  simp only [sixTrace, realTraceProduct_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    s * (-2 * inner ℝ (c k) (c (ASDGeometry.complementaryPair k))) =
        -2 * (s * inner ℝ (c k) (c (ASDGeometry.complementaryPair k))) := by ring
    _ = -2 * inner ℝ (c k) (s • c (ASDGeometry.complementaryPair k)) := by
      rw [real_inner_smul_right]
    _ = 2 * ‖c k‖^2 := by
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq]
      ring

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

def metricCurvatureSix (F : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    Fin 6 → Fiber E q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact actualTwoFormFrameCoefficient (F q) (CovariantSobolev.metricFrame g q)

theorem metricTrace_change_frame (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    sixTrace (E.Fiber q) (metricCurvatureSix E g F q) =
      ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹).det *
        ASDClosedGraph.traceWedgeCoefficient E F q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change sixTrace (E.Fiber q)
    (actualTwoFormFrameCoefficient (F q) (CovariantSobolev.metricFrame g q)) = _
  rw [nativeTwoForm_metricCoefficients, sixTrace_pullback,
    traceWedgeCoefficient_eq_six]
  rfl

/-- The original signed volume denominator cancels the actual inverse
square-root determinant. Only the original orientation sign remains. -/
theorem curvatureKappaDensity_metric_frame (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    ASDClosedGraph.curvatureKappaDensity E g F q =
      (nativeOrientationSign G q * sixTrace (E.Fiber q) (metricCurvatureSix E g F q)) /
        (8 * Real.pi^2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let t := ASDClosedGraph.traceWedgeCoefficient E F q
  let c := sixTrace (E.Fiber q) (metricCurvatureSix E g F q)
  let vol := ASDGeometry.volumeCoefficient G g q
  let det := ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹).det
  let s := nativeOrientationSign G q
  have hc : c = det * t := metricTrace_change_frame E g F q
  have hv : vol * det = s := nativeVolume_inverseSqrt_det G g q
  have hs : s * s = 1 := by simpa only [pow_two] using nativeOrientationSign_sq G q
  have hvol : vol ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hv
    rw [← hv, zero_mul] at hs
    norm_num at hs
  have ht : t = (s * c) * vol := by
    calc
      t = 1 * t := by ring
      _ = (s * s) * t := by rw [hs]
      _ = (s * (vol * det)) * t := by rw [hv]
      _ = (s * (det * t)) * vol := by ring
      _ = (s * c) * vol := by rw [hc]
  change t / (8 * Real.pi^2 * vol) = (s * c) / (8 * Real.pi^2)
  rw [ht]
  exact mul_div_mul_right _ _ hvol

theorem curvatureCoefficient_norm_sq (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun p => (F p).toContinuousMultilinearMap) q‖^2 =
      2 * ∑ k : Fin 6, ‖metricCurvatureSix E g F q k‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
    (fun p => (F p).toContinuousMultilinearMap) q‖^2 = _
  rw [actualWeightedTwoTensor_norm_sq]
  exact actualTwoForm_ordered_norm_sq (F q) (CovariantSobolev.metricFrame g q)

theorem abs_curvatureKappaDensity_le (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    |ASDClosedGraph.curvatureKappaDensity E g F q| ≤
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (fun p => (F p).toContinuousMultilinearMap) q‖^2 / (8 * Real.pi^2) := by
  rw [curvatureKappaDensity_metric_frame, abs_div, abs_mul,
    nativeOrientationSign_abs, one_mul,
    abs_of_pos (by positivity : 0 < (8 * Real.pi^2 : ℝ)), curvatureCoefficient_norm_sq]
  exact div_le_div_of_nonneg_right (abs_sixTrace_le (E.Fiber q)
    (metricCurvatureSix E g F q)) (by positivity)

/-- The density is the exact original ordered metric curvature energy,
with the factor 1/(8 pi²) forced by the original Frobenius normalization. -/
theorem curvatureKappaDensity_eq_energy_of_ASD (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (hF : ASDClosedGraph.selfDualPart E g F q = 0) :
    ASDClosedGraph.curvatureKappaDensity E g F q =
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (fun p => (F p).toContinuousMultilinearMap) q‖^2 / (8 * Real.pi^2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hstar : ASDGeometry.hodgeAt G g q (F q) = -(F q) := by
    change (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = 0 at hF
    have hadd : F q + ASDGeometry.hodgeAt G g q (F q) = 0 :=
      (smul_eq_zero.mp hF).resolve_left (by norm_num)
    exact eq_neg_of_add_eq_zero_right hadd
  have hanti : ∀ k, nativeOrientationSign G q •
      metricCurvatureSix E g F q (ASDGeometry.complementaryPair k) =
        -metricCurvatureSix E g F q k := by
    intro k
    have h := congrFun (nativeHodgeAt_metricCoefficients G g q (F q)) k
    rw [hstar] at h
    change -metricCurvatureSix E g F q k = nativeOrientationSign G q •
      metricCurvatureSix E g F q (ASDGeometry.complementaryPair k) at h
    exact h.symm
  rw [curvatureKappaDensity_metric_frame, sixTrace_sign_of_anti _ _ _ hanti,
    curvatureCoefficient_norm_sq]

include J in
theorem curvatureKappaDensity_nonneg_of_ASD (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) (hF : ASDClosedGraph.selfDualPart E g F q = 0) :
    0 ≤ ASDClosedGraph.curvatureKappaDensity E g F q := by
  rw [curvatureKappaDensity_eq_energy_of_ASD E J g F q hF]
  positivity

/-- Once the original ASD equation and actual L2 curvature have been
obtained, integrability follows for precisely that same physical curvature. -/
theorem curvatureKappaDensity_integrable_of_ASD_L2
    (μ : ASDGeometry.VolumeMeasure G) (F : ASDClosedGraph.TwoForm E)
    (hASD : ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0)
    (hL2 : MemLp (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (fun p => (F p).toContinuousMultilinearMap)) 2 μ) :
    Integrable (ASDClosedGraph.curvatureKappaDensity E g F) μ := by
  have hsq := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  apply (hsq.div_const (8 * Real.pi^2)).congr
  filter_upwards [hASD] with q hq
  exact (curvatureKappaDensity_eq_energy_of_ASD E J g F q hq).symm

#print axioms sixTrace_pullback
#print axioms curvatureKappaDensity_eq_energy_of_ASD
#print axioms curvatureKappaDensity_integrable_of_ASD_L2

end KnotHolonomy.ContractRevision20261020.NativeKappaEnergyIdentity
