import KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRowBounds
import KnotHolonomy.ContractRevision20261030.TimeTailL2Limit

set_option maxHeartbeats 8000000

/-! The SAME physical bracket rows, read in the unchanged original
time Hilbert space. Their smallness is supplied from the original
Solution and holds for every physical representative of that Solution.
One tail location is selected before all representatives and variations.

SOURCE_ONLY pending kernel validation. The final cutoff estimate contains
no new boundedness, measurability, convergence, or decay premise.
No first Fredholm or numerical index theorem is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualSolutionPhysicalBracketTime
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceHilbert ProductL2SliceConvergence NativeConeHilbertSeparable ActualWeakEndBandTime
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRows ActualVariationPhysicalRowBounds
open TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualCoreBracketPhysicalHilbert
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side)

include hS in
theorem actualCoreBracketPhysicalHilbert_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreBracketPhysicalHilbert S b a z0 side) 2 nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  exact productL2Slice_memLp_two _ (actualCoreBracketPhysicalRows_memLp_two S hS u a ha b z0 side)

include hS in
theorem exists_actualSolutionTimeTail_bracketHilbert_small
    {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas (fun _ => True) delta phi)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) (z0 : Circle) :
    ∃ R : ℝ, 2 < R ∧
      ∀ (a : CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u.val a →
        ∀ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order) (side : Bool),
          ∀ᵐ t ∂nativeEndTailTimeMeasure, R ≤ t.val →
            ‖actualCoreBracketPhysicalHilbert S b a z0 side t‖ ≤
              eta * ‖actualCoreVariationHilbert S S.order b z0 side t‖ := by
  obtain ⟨R,hR,hsmall⟩ := exists_actualSolutionTimeTail_physicalRows_small S hS hphi u eta heta z0
  refine ⟨R,hR,?_⟩
  intro a ha b side
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let B := actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side
  let U := actualCoreVariationReadout S S.order b z0 side
  have hB : MemLp B 2 (mu.prod nativeEndTailTimeMeasure) :=
    actualCoreBracketPhysicalRows_memLp_two S hS u a ha b z0 side
  have hU : MemLp U 2 (mu.prod nativeEndTailTimeMeasure) :=
    actualCoreVariationReadout_memLp_two S hS S.order b z0 side
  have hprod : ∀ᵐ p ∂mu.prod nativeEndTailTimeMeasure,
      R ≤ p.2.val → ‖B p‖ ≤ eta * ‖U p‖ :=
    (hsmall a ha side).mono (fun p hp htail => hp htail S.order b)
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := nativeEndTailTimeMeasure) (ν := mu)).quasiMeasurePreserving.ae hprod)
  have hbs := product_memLp_two_slices mu nativeEndTailTimeMeasure hB
  have hus := product_memLp_two_slices mu nativeEndTailTimeMeasure hU
  filter_upwards [hs,hbs,hus] with t hst hbt hut
  intro htail
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbt.aestronglyMeasurable
    (hst.mono (fun x hx => hx htail)) 2
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hut.eLpNorm_ne_top) hnorm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal heta.le] at hreal
  change ‖productL2Slice mu B t‖ ≤ eta * ‖productL2Slice mu U t‖
  rw [productL2Slice_eq (f := B) (t := t) mu hbt,
    productL2Slice_eq (f := U) (t := t) mu hut,Lp.norm_toLp,Lp.norm_toLp]
  exact hreal

include hS in
/-- The actual fixed tail scalar gives a small perturbation of the SAME
full original Hilbert-valued variation. The location precedes all physical
representatives and all original core variations. -/
theorem exists_actualSolutionTailCutoff_bracketTimeL2_small
    {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas (fun _ => True) delta phi)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) (z0 : Circle) :
    ∃ R : ℕ, ∀ (a : CovariantTensor S.bundle 1),
      KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order u.val a →
      ∀ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order) (side : Bool),
        (eLpNorm (fun t : Completion.PositiveTime =>
          timeTailCutoff R t.val • actualCoreBracketPhysicalHilbert S b a z0 side t)
          2 nativeEndTailTimeMeasure).toReal ≤
        eta * (eLpNorm (fun t : Completion.PositiveTime =>
          timeTailCutoff R t.val • actualCoreVariationHilbert S S.order b z0 side t)
          2 nativeEndTailTimeMeasure).toReal := by
  obtain ⟨r,hr,hsmall⟩ := exists_actualSolutionTimeTail_bracketHilbert_small S hS hphi u eta heta z0
  obtain ⟨R,hR⟩ := exists_nat_gt r
  refine ⟨R,?_⟩
  intro a ha b side
  let U := actualCoreVariationHilbert S S.order b z0 side
  let B := actualCoreBracketPhysicalHilbert S b a z0 side
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  have hU : MemLp U 2 nativeEndTailTimeMeasure :=
    productL2Slice_memLp_two _ (actualCoreVariationReadout_memLp_two S hS S.order b z0 side)
  have hB : MemLp B 2 nativeEndTailTimeMeasure :=
    actualCoreBracketPhysicalHilbert_memLp_two S hS u a ha b z0 side
  have hbound (t : ℝ) : |timeTailCutoff R t| ≤ 1 := by
    rw [abs_of_nonneg (timeTailCutoff_bounds R t).1]
    exact (timeTailCutoff_bounds R t).2
  have hCU := positiveTime_memLp_scalar_mul U hU (timeTailCutoff R)
    (timeTailCutoff_contDiff R).continuous 1 (by norm_num) hbound
  have hCB := positiveTime_memLp_scalar_mul B hB (timeTailCutoff R)
    (timeTailCutoff_contDiff R).continuous 1 (by norm_num) hbound
  have hp : ∀ᵐ t ∂nativeEndTailTimeMeasure,
      ‖timeTailCutoff R t.val • B t‖ ≤ eta * ‖timeTailCutoff R t.val • U t‖ := by
    filter_upwards [hsmall a ha b side] with t ht
    by_cases hz : timeTailCutoff R t.val = 0
    · simp only [hz,zero_smul,norm_zero,mul_zero,le_refl]
    · have htail : r ≤ t.val := by
        by_contra hlt
        have hh : t.val ≤ (R : ℝ)+2 := by
          have htlt := lt_of_not_ge hlt
          linarith
        exact hz (timeTailCutoff_eq_zero R t.val hh)
      have hb := mul_le_mul_of_nonneg_left (ht htail) (norm_nonneg (timeTailCutoff R t.val))
      simpa only [norm_smul,mul_left_comm,mul_assoc] using hb
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hCB.aestronglyMeasurable hp 2
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCU.eLpNorm_ne_top) hnorm
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal heta.le] using hreal

#print axioms actualCoreBracketPhysicalHilbert_memLp_two
#print axioms exists_actualSolutionTimeTail_bracketHilbert_small
#print axioms exists_actualSolutionTailCutoff_bracketTimeL2_small
end KnotHolonomy.ContractRevision20261030.ActualSolutionPhysicalBracketTime
end
