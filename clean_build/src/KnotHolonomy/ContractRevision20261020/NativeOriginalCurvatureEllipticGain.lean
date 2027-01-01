import KnotHolonomy.ContractRevision20261020.NativeActualChartHodgeGain
import KnotHolonomy.ContractRevision20261020.NativeOriginalBianchiForcingRegularity
import KnotHolonomy.ContractRevision20261020.NativeCurvatureBianchiDistribution

/-! Actual elliptic gain for the SAME canonical curvature of the original
completed solution. All inputs to the variable-metric estimate are proved
from the original volume, native curvature, ASD, Bianchi and minimal-order
Sobolev hypotheses. No regularity premise is added to the contract. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter FourierTransform TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal SchwartzMap Matrix LineDeriv

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeFourierRegularity NativeSmoothBianchi
open NativeOriginalCanonicalWeakFamily NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature
open NativeOriginalCurvatureBianchi NativeOriginalASDCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (m : ℕ) (hm : 4 ≤ m)

/-- Every actual fixed-chart coefficient of the SAME canonical original
curvature has genuine H³ on a neighborhood of each original chart point.
This is a regularity conclusion about its distribution, before selecting
one continuous representative for the final contract. -/
theorem canonicalOriginalSolutionCurvature_localFourier_three_neighborhood
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (q : ASDGeometry.Complement G) (z₀ : Model 4) (out : Fin ASDDomains.coefficientDimension) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    z₀ ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
    ∃ Q : Set (Model 4), IsOpen Q ∧ z₀ ∈ Q ∧
      Q ⊆ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q ∧
      ∀ index : Fin 2 → Fin 4, nativeLocalFourierSobolev Q
        (tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
          (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
            (by omega) u x).toContinuousMultilinearMap) q index out) 3 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro hz₀
  let a := originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val
  let F := canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m (by omega) u
  let U : Set (Model 4) := chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
  let f := fun i j => tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    (fun x => (F x).toContinuousMultilinearMap) q ![i,j] out
  let source := fun i j k => nativeCurvatureBianchiSource E J Aref Dref
    ASDDomains.coefficientBasis a F q i j k out
  have hF := canonicalOriginalSolutionCurvature_coefficient_localFourier_two
    E J atlas g μ Aref Dref hμ m hm u q
  have hf : ∀ i j, nativeLocalFourierSobolev U (f i j) 2 := fun i j => hF ![i,j] out
  have hs : ∀ i j k, nativeLocalFourierSobolev U (source i j k) 2 := by
    intro i j k
    exact nativeLocalFourierSobolev_neg
      (canonicalOriginalSolutionCurvature_lowerCyclic_localFourier_two
        E J atlas g μ Aref Dref hμ m hm u q i j k out)
  have hB : nativeWeakCurvatureBianchi E J Aref Dref ASDDomains.coefficientBasis a F :=
    canonicalOriginalSolutionCurvature_weakBianchi E J atlas g μ Aref Dref m hμ (by omega) u
  have hphysical : ∀ᵐ x ∂μ, ASDClosedGraph.selfDualPart E g F x = 0 :=
    canonicalOriginalSolutionCurvature_asd E J atlas g μ Aref Dref m hμ (by omega) u
  have hchart := (NativeMetricVolume.actual_ae_iff_nativeWeakChart_ae
    G g μ ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) hμ
      (fun x => ASDClosedGraph.selfDualPart E g F x = 0)).mp hphysical q
  have hASD : ∀ᵐ z ∂volume, z ∈ U →
      (fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z) +
        nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g q z)
          (fun k => f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z) = 0 := by
    filter_upwards [hchart] with z hz
    intro hzU
    funext k
    exact nativeASD_chartCoefficient_relation G g E J ASDDomains.coefficientBasis F q z
      hzU (hz hzU) k out
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := nativeActualChartHodge_local_gain_two_to_three
    G g q z₀ U (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
    (fun _ hz => hz.1) hz₀ f source hf hs
    (fun i z hz => nativeTwoForm_tensorCoefficient_diagonal E J ASDDomains.coefficientBasis F q z hz i out)
    (fun i j z hz => nativeTwoForm_tensorCoefficient_skew E J ASDDomains.coefficientBasis F q z hz i j out)
    hASD
    (fun i j k test ht hc hsub => nativeWeakCurvatureBianchi_cyclic_test
      E J Aref Dref ASDDomains.coefficientBasis a F hB q i j k out test ht hc hsub)
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro index
  have hi : index = ![index 0,index 1] := by
    funext l
    fin_cases l <;> rfl
  rw [hi]
  exact hgain (index 0) (index 1)

end KnotHolonomy.ContractRevision20261020.NativeOriginalCanonicalChartSobolev
