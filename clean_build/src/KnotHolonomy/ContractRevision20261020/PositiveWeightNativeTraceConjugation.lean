import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorMetricNorms
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricContraction

/-!
The original inverse-metric scalar correction is the contraction of the same
actual covector and one-form in the same metric frame.  Its native coefficient
norm is controlled by the end rate.  This is the scalar component of the
original ordinary (-d_A*, d_A+) expression, with its original sign.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates



open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)

def nativeLogContraction (g : ASDGeometry.Metric G)
    (phi : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) : ASDAdjoint.Fiber E q :=
  ∑ i : Fin 4, ∑ j : Fin 4, (metricGram g q)⁻¹ i j •
    (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q (tangentFrame q i) • b q ![tangentFrame q j])

theorem nativeLogContraction_metricFrame (g : ASDGeometry.Metric G)
    (phi : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) :
    nativeLogContraction E g phi b q = ∑ i : Fin 4,
      mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q (metricFrame g q i) • b q ![metricFrame g q i] :=
  actualMetricContraction_eq_metricFrame g q
    (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q) (actualOneTensorLinear (b q))

def nativeLogContractionTensor (g : ASDGeometry.Metric G)
    (phi : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1) :
    ASDAdjoint.CovariantTensor E 0 := fun q =>
  ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
    (nativeLogContraction E g phi b q)

theorem nativeAdjointToEnd_sum_apply {ι : Type*} [Fintype ι]
    (q : ASDGeometry.Complement G) (f : ι → ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (∑ i, f i) s =
      ∑ i, ASDAdjoint.AdjointFiber.toEnd _ (f i) s := by
  change (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (∑ i, f i)) s = _
  rw [map_sum, ContinuousLinearMap.sum_apply]
  rfl

variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The scalar action correction is represented by the constructed actual
adjoint-valued scalar tensor, with the original positive trace sign. -/
theorem nativeNegativeCodifferentialAction_conjugated_tensor
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (s : E.Fiber q) :
    (phi q)⁻¹ • ASDLinearization.negativeCodifferentialAction E J g Aref Dref a
      (fun r => phi r • b r) q s =
      ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s +
        ASDAdjoint.AdjointFiber.toEnd _ (nativeLogContraction E g phi b q) s := by
  rw [nativeNegativeCodifferentialAction_conjugated E atlas J g Aref Dref a b hb h]
  simp only [nativeLogContraction, nativeAdjointToEnd_sum_apply, nativeAdjointToEnd_smul_apply]

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

include hD in
/-- Exact native scalar correction norm on each original tail. -/
theorem nativeLogContraction_end_sq_bound
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (b : ASDAdjoint.CovariantTensor E 1)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let q := ASDGeometry.endPoint G side p hp
    ‖nativeLogContraction E D.metric phi b q‖^2 ≤ (delta side)^2 *
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J D.metric b q‖^2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let q := ASDGeometry.endPoint G side p hp
  change ‖nativeLogContraction E D.metric phi b q‖^2 ≤ (delta side)^2 *
    ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel D.metric
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) b q‖^2
  rw [nativeLogContraction_metricFrame, actualWeightedOneTensor_norm_sq]
  exact (actualScalarVectorContraction_sq_bound
    (fun i : Fin 4 => mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q (metricFrame D.metric q i))
    (fun i : Fin 4 => b q ![metricFrame D.metric q i])).trans
      (mul_le_mul_of_nonneg_right
        (regularEndRescaling_log_metricFrame_sq_bound G D hD E atlas h side p ht hp)
        (Finset.sum_nonneg (fun i hi => sq_nonneg _)))

theorem nativeLogContractionTensor_coefficient_norm_sq
    (phi : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)
    (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeLogContractionTensor E g phi b) q‖^2 = ‖nativeLogContraction E g phi b q‖^2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (nativeLogContractionTensor E g phi b) q‖^2 = _
  rw [actualWeightedTensor_norm_sq]
  simp only [nativeLogContractionTensor, ContinuousMultilinearMap.constOfIsEmpty_apply,
    Fintype.sum_unique]

include hD in
theorem nativeLogContraction_nativeCoefficient_sq_bound
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (b : ASDAdjoint.CovariantTensor E 1)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let q := ASDGeometry.endPoint G side p hp
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J D.metric
      (nativeLogContractionTensor E D.metric phi b) q‖^2 ≤ (delta side)^2 *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J D.metric b q‖^2 := by
  dsimp only
  rw [nativeLogContractionTensor_coefficient_norm_sq]
  exact nativeLogContraction_end_sq_bound E atlas J D hD h b side p ht hp

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
