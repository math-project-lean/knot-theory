import KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff

/-! Uniform bounds for every actual scalar jet of the constructed moving
band, on the exact all-reducible accepted 03.06 call site. All constants
are derived from the original metric and one compact AMBIENT band.
The divisor is not deleted when compactness is used. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualRegularBandBounds

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndTranslation NativeEndPhysicalInverse NativeEndTranslationGeometry
open NativeEndTranslationSlabs NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021
open ScalarNativeJets ScalarJetAlgebra ActualEndLocalIsometry
open RegularWeightLogJetBounds AmbientScalarCompactBounds
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

include hS hphi in
/-- One initial shift works for every derivative order. For each finite
order the bound precedes every further outward shift and every point.
No multiplier norm or tail derivative bound is an input. -/
theorem actualRegularBand_allOrders_uniform_bound :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let M := max (delta false) (delta true)
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ c : ℝ, c₀ ≤ c → ∀ q : ASDGeometry.Complement S.completion,
        scalarJetNorm S.metricData.metric (actualRegularBand S (phi := phi) M c)
          (actualRegularBand_contMDiff S hphi M c) j q ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let M := max (delta false) (delta true)
  have hd (side : Bool) : 0 < delta side := hphi.1.2.2.1 side trivial
  have hMside (side : Bool) : delta side ≤ M := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : 0 ≤ M := (hd false).le.trans (hMside false)
  let A : Set (Completion.Ambient d) := {p | actualAttachedTime d p ≤ 2}
  obtain ⟨c₀,hc₀,hcMiddle⟩ := actualOrbifoldScalar_ambientCompact_allOrders_bound S hS
    (fun q => Real.log (phi q)) (actualRegularWeight_log_orbifoldScalar S hphi)
    A (nativeAttachedTime_sublevel_isCompact d 2)
    (actualRegularWeight_log_contMDiff S hphi) 0
  have hmiddle (q : ASDGeometry.Complement S.completion)
      (hq : actualAttachedTime d q.val ≤ 2) : |Real.log (phi q)| ≤ c₀ := by
    simpa only [scalarJetNorm_zero] using hcMiddle q hq
  let T := max ((M+3)/delta false) ((M+3)/delta true)
  have hTside (side : Bool) : (M+3)/delta side ≤ T := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨c₀,hc₀,?_⟩
  intro j
  let C : Set (Completion.Ambient d) := {p | actualAttachedTime d p ≤ T}
  obtain ⟨B,hB,hbase⟩ := actualOrbifoldScalar_ambientCompact_allOrders_bound S hS
    (actualRegularBand S (phi := phi) M 0) (actualRegularBand_orbifoldScalar S hphi M 0)
    C (nativeAttachedTime_sublevel_isCompact d T)
    (actualRegularBand_contMDiff S hphi M 0) j
  refine ⟨B,hB,?_⟩
  intro c hc q
  by_cases hq : Real.log (phi q)+c ∈ tsupport (bandBump M)
  · obtain ⟨hlo,hhi⟩ := bandBump_support_bounds M _ hq
    have hqt : 2 < actualAttachedTime d q.val := by
      by_contra hn
      have hlog := (abs_le.mp (hmiddle q (le_of_not_gt hn))).1
      linarith
    rcases nativeComplement_middle_or_exact_tail S.completion q with hm |
      ⟨side,p,ht,hp,heq⟩
    · linarith
    · have htime : actualAttachedTime d q.val = p.2.val := by
        rw [heq]
        exact actualAttachedTime_openEnd_all d side p
      have hlog : Real.log (phi q) = -(delta side)*actualAttachedTime d q.val := by
        rw [htime,heq,hphi.1.2.2.2 side p ht hp]
        simp only [ite_true,Real.log_exp]
      have hcancel : delta side * (c / delta side) = c :=
        mul_div_cancel₀ c (hd side).ne'
      have hshift : 0 ≤ c / delta side := div_nonneg (hc₀.trans hc) (hd side).le
      have hback : 1 < actualAttachedTime d q.val - c / delta side := by
        have hpositive : delta side < delta side *
            (actualAttachedTime d q.val - c / delta side) := by
          rw [mul_sub,hcancel]
          nlinarith [hMside side]
        exact (mul_lt_mul_iff_right₀ (hd side)).mp (by simpa [mul_comm] using hpositive)
      have hshiftlt : c / delta side < actualAttachedTime d q.val := by linarith
      let anchor : endSource (G := S.completion) side := ⟨p,hp⟩
      have hend : q.val ∈ actualEndOpen S.completion side :=
        ⟨p,(congrArg Subtype.val heq).symm⟩
      obtain ⟨r,hr,htr,hmap⟩ := nativePhysicalEndTranslation_has_preimage
        S.completion side anchor (c / delta side) hshift q hend hshiftlt
      have hrtail : r ∈ actualPhysicalEndTail S.completion side :=
        ⟨hr,by rw [htr]; exact hback⟩
      have hrtime : actualAttachedTime d r.val ≤ (M+3)/delta side := by
        apply (le_div_iff₀ (hd side)).mpr
        rw [htr,sub_mul]
        have hcancel' : c / delta side * delta side = c :=
          div_mul_cancel₀ c (hd side).ne'
        rw [hcancel']
        nlinarith
      have hn := actualRegularBand_scalarJetNorm_physicalTranslation S hphi hS M
        side anchor (c / delta side) hshift j r hrtail
      rw [hcancel,hmap] at hn
      exact hn.trans_le (hbase r (hrtime.trans (hTside side)))
  · rw [actualRegularBand_jetNorm_zero_of_notMem S hphi M c j q hq]
    exact hB

#print axioms actualRegularBand_allOrders_uniform_bound

end KnotHolonomy.ContractRevision20261029.ActualRegularBandBounds
end
