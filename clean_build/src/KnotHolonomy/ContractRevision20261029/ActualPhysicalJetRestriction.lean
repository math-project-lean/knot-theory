import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich

/-! Actual restriction of an original completed physical jet. The target
is the SAME E21 Borel metric coefficient L2 class, with the original
physical measure restricted to the specified patch. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear

/-- A norm comparison with an actual compact map transfers total
boundedness. Later actual chart estimates discharge this comparison. -/
theorem isCompactOperator_of_norm_le_compact
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (hA : IsCompactOperator A)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ v, ‖B v‖ ≤ C * ‖A v‖) :
    IsCompactOperator B := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_ball B.toLinearMap (r := 1) zero_lt_one).mpr
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro epsilon hepsilon
  have hCp : 0 < C+1 := by linarith
  obtain ⟨t,htsub,htfinite,htcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure
      (hA.isCompact_closure_image_ball (f := A.toLinearMap) 1)
      (div_pos hepsilon hCp)
  letI : Finite t := htfinite.to_subtype
  choose x hx hxA using (fun y : t => htsub y.property)
  refine ⟨Set.range (fun y : t => B (x y)),Set.finite_range _,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨y,hyt,hy⟩ := Set.mem_iUnion₂.mp (htcover ⟨v,hv,rfl⟩)
  let yy : t := ⟨y,hyt⟩
  refine Set.mem_iUnion₂.mpr ⟨B (x yy),⟨yy,rfl⟩,?_⟩
  have hdist : ‖A (v-x yy)‖ < epsilon/(C+1) := by
    have hxy : A (x yy) = y := hxA yy
    rw [map_sub,hxy]
    simpa only [Metric.mem_ball,dist_eq_norm,ContinuousLinearMap.coe_coe] using hy
  rw [Metric.mem_ball,dist_eq_norm]
  change ‖B v - B (x yy)‖ < epsilon
  rw [←map_sub]
  calc
    _ ≤ C * ‖A (v-x yy)‖ := hbound _
    _ ≤ (C+1) * ‖A (v-x yy)‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C+1) * (epsilon/(C+1)) := mul_lt_mul_of_pos_left hdist hCp
    _ = epsilon := by field_simp

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

variable (degree k : ℕ) (j : Fin (k+1))
  (V : Set (ASDGeometry.Complement S.completion))

abbrev ActualJetValue := JetValue (n := 4)
  (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) degree j.val

def actualPhysicalJetRestrict : ActualSobolev S degree k →L[ℝ]
    Lp (ActualJetValue degree k j) 2 (S.measure.restrict V) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := S.measure) (s := V)))) ∘L
    (PiLp.proj 2 _ j) ∘L
      (revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k).subtypeL

theorem actualPhysicalJetRestrict_ae (v : ActualSobolev S degree k) :
    (actualPhysicalJetRestrict S degree k j V v : ASDGeometry.Complement S.completion → _)
      =ᵐ[S.measure.restrict V] (v.val j) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using (Measure.restrict_le_self (μ := S.measure) (s := V))) (v.val j)

theorem actualPhysicalJetRestrict_norm (v : ActualSobolev S degree k) :
    ‖actualPhysicalJetRestrict S degree k j V v‖ =
      (eLpNorm (v.val j) 2 (S.measure.restrict V)).toReal := by
  rw [Lp.norm_def,eLpNorm_congr_ae (actualPhysicalJetRestrict_ae S degree k j V v)]

#print axioms actualPhysicalJetRestrict_norm
#print axioms isCompactOperator_of_norm_le_compact

end KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
end
