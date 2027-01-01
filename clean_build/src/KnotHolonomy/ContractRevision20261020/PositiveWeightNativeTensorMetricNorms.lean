import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricCoefficients
import KnotHolonomy.ContractRevision20261020.PositiveWeightEndLogMetricBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeExteriorConjugation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The original metric coefficient norm is identified with the original fiber
norms on its actual orthonormal frame.  Rank two retains every ordered pair.
The resulting exact coefficient estimate is for d(log phi) wedge b itself.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section HilbertAlgebra
variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The ordered-pair convention is explicit: the wedge norm has the factor
two dictated by summing both (i,j) and (j,i). -/
theorem actualScalarVectorWedge_ordered_sq_identity (a : ι → ℝ) (b : ι → W) :
    (∑ i, ∑ j, ‖a i • b j - a j • b i‖ ^ 2) =
      2 * (∑ i, (a i)^2) * (∑ j, ‖b j‖^2) - 2 * ‖∑ i, a i • b i‖^2 := by
  have hp (i j : ι) : ‖a i • b j - a j • b i‖ ^ 2 =
      (a i)^2 * ‖b j‖^2 + (a j)^2 * ‖b i‖^2 -
        2 * (a i * a j * inner ℝ (b i) (b j)) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (b j) (b i)]
    ring
  have hfirst : (∑ i, ∑ j, (a i)^2 * ‖b j‖^2) =
      (∑ i, (a i)^2) * (∑ j, ‖b j‖^2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hsecond : (∑ i, ∑ j, (a j)^2 * ‖b i‖^2) =
      (∑ i, (a i)^2) * (∑ j, ‖b j‖^2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hcross : (∑ i, ∑ j, a i * a j * inner ℝ (b i) (b j)) =
      ‖∑ i, a i • b i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring_nf
    simp only [real_inner_comm (b j) (b i)]
  calc
    (∑ i, ∑ j, ‖a i • b j - a j • b i‖ ^ 2) =
        (∑ i, ∑ j, (a i)^2 * ‖b j‖^2) + (∑ i, ∑ j, (a j)^2 * ‖b i‖^2) -
          2 * (∑ i, ∑ j, a i * a j * inner ℝ (b i) (b j)) := by
      simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [hfirst, hsecond, hcross]; ring

theorem actualScalarVectorWedge_ordered_sq_bound (a : ι → ℝ) (b : ι → W) :
    (∑ i, ∑ j, ‖a i • b j - a j • b i‖ ^ 2) ≤
      2 * (∑ i, (a i)^2) * (∑ j, ‖b j‖^2) := by
  rw [actualScalarVectorWedge_ordered_sq_identity]
  nlinarith [sq_nonneg ‖∑ i, a i • b i‖]

theorem actualScalarVectorContraction_sq_bound (a : ι → ℝ) (b : ι → W) :
    ‖∑ i, a i • b i‖ ^ 2 ≤ (∑ i, (a i)^2) * (∑ j, ‖b j‖^2) := by
  have hn : ‖∑ i, a i • b i‖ ≤ ∑ i, |a i| * ‖b i‖ := by
    calc
      ‖∑ i, a i • b i‖ ≤ ∑ i, ‖a i • b i‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs]
  have hs := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg
    (fun i hi => mul_nonneg (abs_nonneg (a i)) (norm_nonneg (b i))))).mpr hn
  exact hs.trans (by simpa only [sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖b i‖))

end HilbertAlgebra

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
universe u

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  {nu : ℕ} (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

include hD in
/-- The original metric frame gives the full squared covector norm, bounded
by delta squared.  It is deduced from the native quadratic estimate on every
vector, rather than from separate estimates on unrelated witnesses. -/
theorem regularEndRescaling_log_metricFrame_sq_bound
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let q := ASDGeometry.endPoint G side p hp
    (∑ i : Fin 4, (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
      (CovariantSobolev.metricFrame D.metric q i))^2) ≤ (delta side)^2 := by
  let q := ASDGeometry.endPoint G side p hp
  let L := mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
  let a : Fin 4 → ℝ := fun i => L (CovariantSobolev.metricFrame D.metric q i)
  let X : TangentSpace (𝓡 4) q := ∑ i : Fin 4, a i • CovariantSobolev.metricFrame D.metric q i
  have hL : L X = ∑ i : Fin 4, (a i)^2 := by
    simp only [X, map_sum, map_smul, smul_eq_mul, pow_two, a]
  have hg : D.metric.tensor q X X = ∑ i : Fin 4, (a i)^2 := by
    simp only [X, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul,
      actualMetricFrameIdentityGoal D.metric q]
    simp [Finset.mul_sum, pow_two]
  have hb := regularEndRescaling_log_native_metric_square_bound G D hD E atlas h side p ht hp X
  change (L X)^2 ≤ (delta side)^2 * D.metric.tensor q X X at hb
  rw [hL, hg] at hb
  have hs : 0 ≤ ∑ i : Fin 4, (a i)^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  change (∑ i : Fin 4, (a i)^2) ≤ (delta side)^2
  by_cases hz : (∑ i : Fin 4, (a i)^2) = 0
  · rw [hz]
    exact sq_nonneg _
  · have hpos : 0 < ∑ i : Fin 4, (a i)^2 := lt_of_le_of_ne hs (Ne.symm hz)
    nlinarith

variable (J : ASDAdjoint.Geometry E)

include hD in
/-- A bound in the exact original coefficient norms on the exact original
adjoint-valued two-form and one-form.  Every ordered two-form entry is retained. -/
theorem nativeLogWedge_nativeCoefficient_sq_bound
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (b : ASDAdjoint.CovariantTensor E 1)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let q := ASDGeometry.endPoint G side p hp
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J D.metric
        (fun r => (nativeLogWedge E phi b r).toContinuousMultilinearMap) q‖^2 ≤
      2 * (delta side)^2 *
        ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J D.metric b q‖^2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let q := ASDGeometry.endPoint G side p hp
  change ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel D.metric
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1)
      (fun r => (nativeLogWedge E phi b r).toContinuousMultilinearMap) q‖^2 ≤
    2 * (delta side)^2 * ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel D.metric
      KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) b q‖^2
  rw [actualWeightedTwoTensor_norm_sq, actualWeightedOneTensor_norm_sq]
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, nativeLogWedge_apply]
  have hw := actualScalarVectorWedge_ordered_sq_bound
    (fun i : Fin 4 => mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
      (CovariantSobolev.metricFrame D.metric q i))
    (fun i : Fin 4 => b q ![CovariantSobolev.metricFrame D.metric q i])
  apply hw.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (regularEndRescaling_log_metricFrame_sq_bound G D hD E atlas h
      side p ht hp) (by norm_num)) (Finset.sum_nonneg (fun i hi => sq_nonneg _))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
