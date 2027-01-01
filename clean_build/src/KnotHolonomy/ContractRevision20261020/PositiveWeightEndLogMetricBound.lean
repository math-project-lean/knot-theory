import KnotHolonomy.ContractRevision20261020.PositiveWeightExactTailDerivative
import KnotHolonomy.ContractRevision20261020.PositiveWeightEndParameterDerivative

/-!
Quantitative end estimate for the same admitted positive weight and the same
original four-dimensional metric.  End vectors span the actual tangent space;
consequently the exact time-component formula gives a metric covector estimate
on every native tangent vector, not merely on a selected coordinate family.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualOpenEnd_mfderiv_bijective (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Bijective (mfderiv Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hi := (actualOpenEnd_isImmersion G side).mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (ASDGeometry.openEndMap (d := d) side p)) := by
    change Module.finrank ℝ ((Model 3) × ℝ) = Module.finrank ℝ (Model 4)
    simp [Model, Module.finrank_prod]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- Every native vector is represented by the original endVector, whose
inclusion inverse has already been proved to be the actual inverse. -/
theorem actualEndVector_surjective (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    Surjective (ASDGeometry.endVector G side p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X
  let q := ASDGeometry.endPoint G side p hp
  obtain ⟨v, hv⟩ := (actualOpenEnd_mfderiv_bijective G side p).2
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q X)
  refine ⟨v, ?_⟩
  change (mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).inverse
      (mfderiv Completion.ambientEndModel (𝓡 4)
        (ASDGeometry.openEndMap (d := d) side) p v) = X
  rw [hv]
  exact (actualComplement_inclusion_isInvertible G q).inverse_apply_self X

theorem actualPatchedConeInner_self_nonneg
    (J : Representative) {c : ℝ} (hc : c ≠ 0)
    (p : KnotHolonomy.Family.KnotComplement.Complement J)
    (v : TangentSpace (𝓡 3) p) :
    0 ≤ KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner J c p v v := by
  by_cases hv : v = 0
  · subst v
    rw [actualPatchedConeInner_zero_left]
  · exact (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner_self_pos
      J hc p v hv).le

variable {nu : ℕ} (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.MetricConditions G nu D)

include hD in
/-- The original product normal form controls the literal outward time
component by the SAME original metric's quadratic form. -/
theorem actualProductEndMetric_time_square_bound (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    v.2 ^ 2 ≤ D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp v) (ASDGeometry.endVector G side p hp v) := by
  have hnu : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD.1)
  have hc := actualPatchedConeInner_self_nonneg (ASDGeometry.endKnot (K := K) side) hnu
    (ASDGeometry.endBoundaryPoint G side p hp) (ASDGeometry.endSpatialVector G side p hp v)
  rw [hD.2.2 side p ht hp v v]
  nlinarith

include hD in
/-- The same original time direction is exactly a unit vector in the product
metric.  This also records that the estimate has no hidden chart constant. -/
theorem actualProductEndMetric_time_unit (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp (0, 1))
      (ASDGeometry.endVector G side p hp (0, 1)) = 1 := by
  rw [hD.2.2 side p ht hp (0, 1) (0, 1)]
  simp only [ASDGeometry.endSpatialVector, map_zero, actualPatchedConeInner_zero_left,
    one_mul, add_zero]

variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

theorem actualEndLogRate_sq_le_delta_sq
    (reducible : Bool → Prop) (delta : Bool → ℝ) (side : Bool) :
    actualEndLogRate reducible delta side ^ 2 ≤ delta side ^ 2 := by
  classical
  by_cases hr : reducible side
  · simp [actualEndLogRate, hr]
  · simpa only [actualEndLogRate, if_neg hr, zero_pow (by decide : 2 ≠ 0)]
      using sq_nonneg (delta side)

include hD in
/-- Sharp metric estimate with the actual branch rate. -/
theorem regularEndRescaling_log_endVector_rate_square_bound
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    (mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp v)) ^ 2 ≤
      actualEndLogRate reducible delta side ^ 2 *
        D.metric.tensor (ASDGeometry.endPoint G side p hp)
          (ASDGeometry.endVector G side p hp v) (ASDGeometry.endVector G side p hp v) := by
  rw [regularEndRescaling_log_endVector G E atlas h side p ht hp v, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (actualProductEndMetric_time_square_bound G D hD side p ht hp v)
    (sq_nonneg (actualEndLogRate reducible delta side))

include hD in
/-- Uniform bound for EVERY original native tangent vector on every literal
t > 1 tail, and for EVERY originally admitted weight phi. -/
theorem regularEndRescaling_log_native_metric_square_bound
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :
    (mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (ASDGeometry.endPoint G side p hp) X) ^ 2 ≤
      delta side ^ 2 * D.metric.tensor (ASDGeometry.endPoint G side p hp) X X := by
  obtain ⟨v, rfl⟩ := actualEndVector_surjective G side p hp X
  have htbound := actualProductEndMetric_time_square_bound G D hD side p ht hp v
  have hg : 0 ≤ D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp v) (ASDGeometry.endVector G side p hp v) :=
    (sq_nonneg v.2).trans htbound
  exact (regularEndRescaling_log_endVector_rate_square_bound G D hD E atlas h
    side p ht hp v).trans (mul_le_mul_of_nonneg_right
      (actualEndLogRate_sq_le_delta_sq reducible delta side) hg)

/-- Equality on the same native unit time vector identifies the precise
zeroth-order shift on each reducible/irreducible branch. -/
theorem regularEndRescaling_log_native_time_unit
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp (0, 1)) = actualEndLogRate reducible delta side := by
  rw [regularEndRescaling_log_endVector G E atlas h side p ht hp (0, 1), mul_one]

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
