import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionProductPairing

/-! The SAME two original boundary suspensions and their full sources
are read in the actual PositiveTime tail measure t>1. This transports the
proved product L2/L1 and the genuine chi*chiTime cancellation, with no
spatial compactness, replacement measure or graph symmetry assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTailPairing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualMaximalEndTailWeak ActualEndSuspensionL2 ActualBoundarySuspensionProductPairing

variable {K : Representative} {nu : ℕ} (side : Bool)

/-- Exact original product-tail inclusion for an already integrable
function supported in the original real-time tail. -/
theorem actualEndTail_integral_eq_full_of_zero_off_tail
    (f : Complement (ASDGeometry.endKnot (K := K) side) × ℝ → ℝ)
    (hf : Integrable f ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
      (volume : Measure ℝ)))
    (hz : ∀ p, p ∉ univ ×ˢ Ioi (1 : ℝ) → f p = 0) :
    Integrable (fun p : NativeEndProduct K side => f (p.1,p.2.val))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    (∫ p : NativeEndProduct K side, f (p.1,p.2.val) ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      ∫ p, f p ∂(patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod (volume : Measure ℝ) := by
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  have hmu : mu.prod ((volume : Measure ℝ).restrict (Ioi 1)) =
      (mu.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi 1) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := mu) (ν := (volume : Measure ℝ))
        (univ : Set (Complement (ASDGeometry.endKnot (K := K) side))) (Ioi 1))
  have hm := actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side
  have hem : MeasurableEmbedding (fun p : NativeEndProduct K side => (p.1,p.2.val)) :=
    (Topology.IsOpenEmbedding.id.prodMap
      Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal).measurableEmbedding
  refine ⟨actualEndProduct_integrable_restrict_realTime side f hf,?_⟩
  calc
    _ = ∫ p, f p ∂mu.prod ((volume : Measure ℝ).restrict (Ioi 1)) := hm.integral_comp hem f
    _ = _ := by rw [hmu,setIntegral_eq_integral_of_forall_compl_eq_zero hz]

theorem actualBoundarySuspension_productTail_L2
    (hnu : 0 < nu)
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (sigma : ℝ) :
    MemLp (fun p : NativeEndProduct K side => actualConeProductField _ u chi (p.1,p.2.val)) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    MemLp (fun p : NativeEndProduct K side => actualConeProductField _ v chi (p.1,p.2.val)) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    MemLp (fun p : NativeEndProduct K side => actualConeProductSource _ u w chi chiTime sigma (p.1,p.2.val)) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    MemLp (fun p : NativeEndProduct K side => actualConeProductTransposeSource _ v y chi chiTime sigma
      (p.1,p.2.val)) 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let Kn := ASDGeometry.endKnot (K := K) side
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have ht {f : Complement Kn × ℝ → RealForm}
      (hf : MemLp f 2 ((patchedConeMeasure Kn (nu : ℝ)).prod (volume : Measure ℝ))) :
      MemLp (fun p : NativeEndProduct K side => f (p.1,p.2.val)) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    (hf.mono_measure (Measure.prod_mono (le_refl _)
      (Measure.restrict_le_self (s := Ioi (1 : ℝ))))).comp_measurePreserving
        (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)
  exact ⟨ht (actualConeProductField_compact_memLp Kn (Nat.cast_pos.mpr hnu) u chi hcont hc),
    ht (actualConeProductField_compact_memLp Kn (Nat.cast_pos.mpr hnu) v chi hcont hc),
    ht (actualConeProductSource_memLp Kn (Nat.cast_pos.mpr hnu) u w chi chiTime hchi hchiTime hc sigma),
    ht (actualConeProductTransposeSource_memLp Kn (Nat.cast_pos.mpr hnu) v y chi chiTime hchi hchiTime hc sigma)⟩

/-- Both original tail pairings are absolutely L1 and the SAME cutoff's
true derivative cancels. No equality of the two spatial pairings is
asserted: that is the subsequent genuine rough Green/gluing obligation. -/
theorem actualBoundarySuspension_productTail_pairings
    (hnu : 0 < nu)
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ)) (sigma : ℝ) :
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductSource _ u w chi chiTime sigma (p.1,p.2.val))
        (actualConeProductField _ v chi (p.1,p.2.val))) (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualConeProductTransposeSource _ v y chi chiTime sigma (p.1,p.2.val)))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    (∫ p : NativeEndProduct K side,
      inner ℝ (actualConeProductSource _ u w chi chiTime sigma (p.1,p.2.val))
        (actualConeProductField _ v chi (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      sigma * (∫ t, chi t ^ 2) * inner ℝ w v ∧
    (∫ p : NativeEndProduct K side,
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualConeProductTransposeSource _ v y chi chiTime sigma (p.1,p.2.val))
      ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      sigma * (∫ t, chi t ^ 2) * inner ℝ u y := by
  let Kn := ASDGeometry.endKnot (K := K) side
  have hA := actualConeProductSource_suspension_pairing Kn (Nat.cast_pos.mpr hnu)
    u w v chi chiTime hchi hchiTime hc sigma
  have hB := actualConeProductTransposeSource_suspension_pairing Kn (Nat.cast_pos.mpr hnu)
    u v y chi chiTime hchi hchiTime hc sigma
  have hAtail := actualEndTail_integral_eq_full_of_zero_off_tail side _ hA.1 (by
    intro p hp
    have hn : ¬ 1 < p.2 := fun ht => hp ⟨mem_univ _,ht⟩
    have hz := (actualTimeCutoff_zero_off_tail chi chiTime hchi hs p.2 hn).1
    simp only [actualConeProductField,hz,zero_smul,inner_zero_right])
  have hBtail := actualEndTail_integral_eq_full_of_zero_off_tail side _ hB.1 (by
    intro p hp
    have hn : ¬ 1 < p.2 := fun ht => hp ⟨mem_univ _,ht⟩
    have hz := (actualTimeCutoff_zero_off_tail chi chiTime hchi hs p.2 hn).1
    simp only [actualConeProductField,hz,zero_smul,inner_zero_left])
  exact ⟨hAtail.1,hBtail.1,hAtail.2.trans hA.2,hBtail.2.trans hB.2⟩

#print axioms actualEndTail_integral_eq_full_of_zero_off_tail
#print axioms actualBoundarySuspension_productTail_L2
#print axioms actualBoundarySuspension_productTail_pairings
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTailPairing
end
