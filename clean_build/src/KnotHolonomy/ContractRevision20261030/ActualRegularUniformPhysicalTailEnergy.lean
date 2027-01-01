import KnotHolonomy.ContractRevision20261030.ActualRegularPhysicalTailEnergy

/-! Choose the original geometry epsilon and c(delta) ONCE, before every
admitted Regular profile. Only the physical conjugated output is then read
using withWeight S delta phi. The full original core, time carrier, graph,
reference and variation readout are unchanged definitionally.

SOURCE_ONLY pending kernel verification. In particular the proof below
does not reselect an existential epsilon separately for each profile.
No Fredholm, cokernel, numerical index, or global coercivity claim is made.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationLocalizedTimeEnergy
open ActualVariationPhysicalTimeForcing ActualRegularPhysicalTailEnergy ActualElectricCutoffTime
open TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualGeometryConditions_withWeight (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ) :
    (withWeight S delta phi).GeometryConditions := {
  order_admissible := hS.order_admissible
  metric := hS.metric
  volume := hS.volume
  ambient_smooth := hS.ambient_smooth
  ambient_su2 := hS.ambient_su2
  parallelReduction := hS.parallelReduction
  angular := hS.angular
  normalReference := hS.normalReference
  ends := hS.ends
  atlasReduction := hS.atlasReduction
  coverConnection := hS.coverConnection
}

theorem actualCoreVariationHilbert_withWeight (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ) (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) (z0 : Circle) (side : Bool) :
    actualCoreVariationHilbert (withWeight S delta phi) k b z0 side =
      actualCoreVariationHilbert S k b z0 side := rfl

theorem actualCoreVariationCutoffForcing_withWeight (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ) (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ) :
    actualCoreVariationCutoffForcing (withWeight S delta phi)
        (actualGeometryConditions_withWeight S hS delta phi) k b z0 side delta chi =
      actualCoreVariationCutoffForcing S hS k b z0 side delta chi := rfl

include hS in
/-- Exact profile-uniform quantifier order for this physical tail estimate.
The geometry witness is taken from the base S Localized theorem before phi.
The actual phi-dependent physical source is identified only afterwards. -/
theorem exists_actualRegularUniformCorePhysicalTailEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (k : ℕ)
            (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 (k+1))
            (a : CovariantTensor S.bundle 1) (side : Bool)
            (anchor : physicalEndOpen S.completion side) (R : ℕ),
            c side * (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualCoreVariationHilbert S (k+1) b z0 side t)
              2 nativeEndTailTimeMeasure).toReal ≤
            (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualCoreVariationPhysicalForcingHilbert
                (withWeight S delta phi) k b a z0 side t)
              2 nativeEndTailTimeMeasure).toReal +
            (eLpNorm (fun t : Completion.PositiveTime =>
              deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S (k+1) b z0 side t)
              2 nativeEndTailTimeMeasure).toReal := by
  obtain ⟨epsilon,hepsilon,hbase⟩ := exists_actualCoreVariationLocalizedTimeEnergy S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hcompact⟩ := hbase delta hdelta
  refine ⟨c,hc,?_⟩
  intro phi hphi k b a side anchor R
  have hSphi := actualGeometryConditions_withWeight S hS delta phi
  have hU := (actualCoreVariationHilbert_fields_memLp_two S hS k b z0 side).1
  have hQ := actualRegularPhysicalForcingHilbert_memLp_two
    (withWeight S delta phi) hSphi hphi k b a z0 side
  apply positiveTime_tail_energy_of_compact R (c side) _ _ hU hQ
  intro n
  have he : c side * (eLpNorm (originalTimeCutoff (compactTimeTailCutoff R n)
      (actualCoreVariationHilbert (withWeight S delta phi) (k+1) b z0 side)) 2 volume).toReal ≤
      (eLpNorm (actualCoreVariationCutoffForcing (withWeight S delta phi) hSphi k b z0 side
        delta (compactTimeTailCutoff R n)) 2 volume).toReal := by
    rw [actualCoreVariationHilbert_withWeight S delta phi,
      actualCoreVariationCutoffForcing_withWeight S hS delta phi]
    exact hcompact k b side anchor (compactTimeTailCutoff R n)
      (compactTimeTailCutoff_contDiff R n) (compactTimeTailCutoff_hasCompactSupport R n)
      (compactTimeTailCutoff_tsupport_tail R n)
  simpa only [actualCoreVariationHilbert_withWeight S delta phi] using
    actualRegularPhysical_compactTime_bound (withWeight S delta phi) hSphi delta hphi
      k b a z0 side (c side) (compactTimeTailCutoff R n) (compactTimeTailCutoff_contDiff R n)
      (compactTimeTailCutoff_hasCompactSupport R n) (compactTimeTailCutoff_tsupport_tail R n) he

#print axioms actualGeometryConditions_withWeight
#print axioms actualCoreVariationHilbert_withWeight
#print axioms actualCoreVariationCutoffForcing_withWeight
#print axioms exists_actualRegularUniformCorePhysicalTailEnergy
end KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy
end
