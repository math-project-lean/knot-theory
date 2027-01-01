import KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalTimeForcing
import KnotHolonomy.ContractRevision20261030.TimeTailL2Limit

/-! The actual physical end source in the original positive-time L2
estimate, followed by removal of the far cutoff only. The near cutoff
derivative remains as the compact-slab term. The final actual theorem
supplies every compact estimate internally and keeps epsilon before the
deltas and admitted profile proof. SOURCE_ONLY pending kernel validation.
No perturbation absorption, global Fredholmness or index is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualRegularPhysicalTailEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationLocalizedTimeEnergy
open ActualVariationPhysicalTimeForcing ActualElectricCutoffTime
open TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

attribute [local irreducible] actualCoreVariationHilbert actualCoreVariationTimeHilbert
  actualCoreVariationPhysicalForcingHilbert
set_option backward.isDefEq.respectTransparency true

include hS in
/-- A measure/readout receiver for one actual compact estimate. Its
energy premise is supplied below by the proved original shifted graph;
it is not an input of the final actual tail theorem. -/
theorem actualRegularPhysical_compactTime_bound
    (delta : Bool → ℝ)
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas (fun _ => True) delta S.weight)
    (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) (c : ℝ)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (htail : tsupport chi ⊆ Ioi (1 : ℝ))
    (henergy : c * (eLpNorm
      (originalTimeCutoff chi (actualCoreVariationHilbert S (k+1) b z0 side)) 2 volume).toReal ≤
      (eLpNorm (actualCoreVariationCutoffForcing S hS k b z0 side delta chi) 2 volume).toReal) :
    c * (eLpNorm (fun t => chi t.val • actualCoreVariationHilbert S (k+1) b z0 side t)
      2 nativeEndTailTimeMeasure).toReal ≤
    (eLpNorm (fun t => chi t.val • actualCoreVariationPhysicalForcingHilbert S k b a z0 side t)
      2 nativeEndTailTimeMeasure).toReal +
    (eLpNorm (fun t => deriv chi t.val • actualCoreVariationHilbert S (k+1) b z0 side t)
      2 nativeEndTailTimeMeasure).toReal := by
  let U := actualCoreVariationHilbert S (k+1) b z0 side
  let Q := actualCoreVariationPhysicalForcingHilbert S k b a z0 side
  let F := actualCoreVariationCutoffForcing S hS k b z0 side delta chi
  have hU := (actualCoreVariationHilbert_fields_memLp_two S hS k b z0 side).1
  have hQ := actualRegularPhysicalForcingHilbert_memLp_two S hS hphi k b a z0 side
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hchi.continuous
  obtain ⟨D,hD⟩ := hc.deriv.exists_bound_of_continuous (hchi.continuous_deriv (by simp))
  have hchiBound (t : ℝ) : |chi t| ≤ max 0 C := by
    have hm : |chi t| ≤ C := by simpa only [Real.norm_eq_abs] using hC t
    exact hm.trans (le_max_right _ _)
  have hdchiBound (t : ℝ) : |deriv chi t| ≤ max 0 D := by
    have hm : |deriv chi t| ≤ D := by simpa only [Real.norm_eq_abs] using hD t
    exact hm.trans (le_max_right _ _)
  have hCQ := positiveTime_memLp_scalar_mul Q hQ chi hchi.continuous (max 0 C)
    (le_max_left _ _) hchiBound
  have hdCU := positiveTime_memLp_scalar_mul U hU (deriv chi)
    (hchi.continuous_deriv (by simp)) (max 0 D) (le_max_left _ _)
    hdchiBound
  have he := actualRegularPhysicalCutoffForcing_eq_ae S hS hphi k b a z0 side chi
  have hFpos : MemLp (fun t : Completion.PositiveTime => F t.val) 2 nativeEndTailTimeMeasure :=
    (memLp_congr_ae he).mpr (hCQ.add hdCU)
  have hzero : ∀ t, t ∉ Ioi (1 : ℝ) → F t = 0 := by
    intro t ht
    simp only [F,actualCoreVariationCutoffForcing,Pi.add_apply,Pi.smul_apply]
    rw [originalTimeCutoff_zero chi _ htail t ht,
      originalTimeCutoff_zero (deriv chi) _ (tsupport_deriv_subset.trans htail) t ht,
      originalTimeCutoff_zero chi _ htail t ht,zero_add,smul_zero,add_zero]
  have hFNorm := (positiveTimeTail_memLp_norm F hzero hFpos).2
  have hUNorm := (originalTimeCutoff_memLp_norm chi hchi.continuous hc htail U hU).2
  have hbound := henergy
  change c * (eLpNorm (originalTimeCutoff chi U) 2 volume).toReal ≤
    (eLpNorm F 2 volume).toReal at hbound
  rw [hUNorm,hFNorm,eLpNorm_congr_ae he] at hbound
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hCQ.eLpNorm_ne_top,hdCU.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := fun t : Completion.PositiveTime => chi t.val • Q t)
      (g := fun t : Completion.PositiveTime => deriv chi t.val • U t)
      (p := 2) (μ := nativeEndTailTimeMeasure) (by norm_num))
  rw [ENNReal.toReal_add hCQ.eLpNorm_ne_top hdCU.eLpNorm_ne_top] at htri
  exact hbound.trans htri

include hS in
/-- The far cutoff has been removed for the SAME full original core and
actual physical source. Every compact energy premise is supplied inside
this proof. The surviving near-cutoff derivative is deliberately explicit. -/
theorem exists_actualRegularCorePhysicalTailEnergy (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta S.weight)
            (k : ℕ)
            (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 (k+1))
            (a : CovariantTensor S.bundle 1) (side : Bool)
            (anchor : physicalEndOpen S.completion side) (R : ℕ),
            c side * (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualCoreVariationHilbert S (k+1) b z0 side t)
              2 nativeEndTailTimeMeasure).toReal ≤
            (eLpNorm (fun t : Completion.PositiveTime =>
              timeTailCutoff R t.val • actualCoreVariationPhysicalForcingHilbert S k b a z0 side t)
              2 nativeEndTailTimeMeasure).toReal +
            (eLpNorm (fun t : Completion.PositiveTime =>
              deriv (timeTailCutoff R) t.val • actualCoreVariationHilbert S (k+1) b z0 side t)
              2 nativeEndTailTimeMeasure).toReal := by
  obtain ⟨epsilon,hepsilon,henergy⟩ := exists_actualCoreVariationLocalizedTimeEnergy S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hcompact⟩ := henergy delta hdelta
  refine ⟨c,hc,?_⟩
  intro hphi k b a side anchor R
  have hU := (actualCoreVariationHilbert_fields_memLp_two S hS k b z0 side).1
  have hQ := actualRegularPhysicalForcingHilbert_memLp_two S hS hphi k b a z0 side
  apply positiveTime_tail_energy_of_compact R (c side) _ _ hU hQ
  intro n
  exact actualRegularPhysical_compactTime_bound S hS delta hphi k b a z0 side (c side)
    (compactTimeTailCutoff R n) (compactTimeTailCutoff_contDiff R n)
    (compactTimeTailCutoff_hasCompactSupport R n) (compactTimeTailCutoff_tsupport_tail R n)
    (hcompact k b side anchor (compactTimeTailCutoff R n) (compactTimeTailCutoff_contDiff R n)
      (compactTimeTailCutoff_hasCompactSupport R n) (compactTimeTailCutoff_tsupport_tail R n))

#print axioms actualRegularPhysical_compactTime_bound
#print axioms exists_actualRegularCorePhysicalTailEnergy
end KnotHolonomy.ContractRevision20261030.ActualRegularPhysicalTailEnergy
end
