import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure

noncomputable section
open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
universe u

/-- The exact end charts in the original contract contain a point at time
three. In particular the original four-dimensional complement required by
the native body-return lemmas is nonempty, without a new assumption. -/
theorem same_given_actual_end_charts_supply_points_in_the_original_complement
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (K := K) (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) e z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      Nonempty P ∧ ∀ e : Bool, ∃ q : P, q ∈ endRegion e ∧ r e q = 3 := by
  intro G P
  letI : MeasurableSpace P := borel P
  intro endRegion r hOpen hRegion hTime
  obtain ⟨cyl,_hCylinder,hRead,_hMeasures⟩ :=
    OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure.same_given_original_end_regions_have_their_actual_product_measure_and_coefficient_Lp_norms.{u,0}
      S hGeom endRegion r hOpen hRegion hTime
  have hPoint (e : Bool) : ∃ q : P, q ∈ endRegion e ∧ r e q = 3 := by
    let b := KnotHolonomy.Family.KnotComplement.chosenPoint (ASDGeometry.endKnot (K := K) e)
    let t : ↥(Set.Ioi (1 : ℝ)) := ⟨3,by norm_num⟩
    refine ⟨(cyl e (b,t)).val,(cyl e (b,t)).property,?_⟩
    exact hRead e (b,t)
  obtain ⟨q,hq,_⟩ := hPoint false
  exact ⟨⟨q⟩,hPoint⟩

#print axioms same_given_actual_end_charts_supply_points_in_the_original_complement
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
