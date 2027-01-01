import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The narrow finite gluing step for the same local scalar L2 values.
Compact local readouts on a compact cover control an already bounded
readout on the whole compact set. No global Sobolev regularity, derivative
selection, maximal-domain equality, or new PDE hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.FiniteLocalSameValueRellich
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich

private theorem globalLp_finite_cover
    {Y F I : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] [Fintype I]
    (mu : Measure Y) (f : Y → F) (hf : MemLp f 2 mu)
    (P : Set Y) (hP : MeasurableSet P) (C : I → Set Y)
    (hC : ∀ i, MeasurableSet (C i)) (hcover : P ⊆ ⋃ i, C i) :
    eLpNorm f 2 (mu.restrict P) ≤ ∑ i, eLpNorm f 2 (mu.restrict (C i)) := by
  classical
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hP]
  calc
    _ ≤ eLpNorm (fun y => ∑ i, ‖(C i).indicator f y‖) 2 mu := by
      apply eLpNorm_mono (hf.indicator hP).aestronglyMeasurable
      intro y
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
      by_cases hy : y ∈ P
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hy)
        rw [Set.indicator_of_mem hy]
        calc
          _ = ‖(C i).indicator f y‖ := by rw [Set.indicator_of_mem hi]
          _ ≤ _ := Finset.single_le_sum (fun j _ => norm_nonneg ((C j).indicator f y))
            (Finset.mem_univ i)
      · rw [Set.indicator_of_notMem hy,norm_zero]
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ ∑ i, eLpNorm (fun y => ‖(C i).indicator f y‖) 2 mu := by
      have he : (fun y => ∑ i, ‖(C i).indicator f y‖) =
          ∑ i, (fun y => ‖(C i).indicator f y‖) := by
        funext y
        simp only [Finset.sum_apply]
      rw [he]
      exact eLpNorm_sum_le (by norm_num)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [eLpNorm_norm ((C i).indicator f) (hf.indicator (hC i)).aestronglyMeasurable,
        eLpNorm_indicator_eq_eLpNorm_restrict (hC i)]

/-- The function only needs L2 on the compact set being covered. -/
theorem restrictedLp_finite_cover
    {Y F I : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] [Fintype I]
    (mu : Measure Y) (f : Y → F)
    (P : Set Y) (hP : MeasurableSet P) (hf : MemLp f 2 (mu.restrict P))
    (C : I → Set Y) (hC : ∀ i, MeasurableSet (C i))
    (hcover : P ⊆ ⋃ i, C i) :
    eLpNorm f 2 (mu.restrict P) ≤ ∑ i, eLpNorm f 2 (mu.restrict (C i)) := by
  have hm : MemLp (P.indicator f) 2 mu := (memLp_indicator_iff_restrict hP).mpr hf
  have hb := globalLp_finite_cover mu (P.indicator f) hm P hP C hC hcover
  have he : (P.indicator f) =ᵐ[mu.restrict P] f := by
    filter_upwards [ae_restrict_mem hP] with y hy
    exact Set.indicator_of_mem hy f
  rw [eLpNorm_congr_ae he] at hb
  exact hb.trans (Finset.sum_le_sum (fun i _ => eLpNorm_indicator_le f hP))

/-- Local same-value compact readouts suffice for any already bounded
scalar L2 readout on an entire compact set. The compact sets in the
finite cover and all maps are chosen before the vector `x`. -/
theorem isCompactOperator_of_local_sameValue
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set (Model 4)) (F : X → Model 4 → ℝ)
    (hmem : ∀ (C : Set (Model 4)), IsCompact C → C ⊆ U →
      ∀ x, MemLp (F x) 2 (volume.restrict C))
    (hlocal : ∀ z ∈ U, ∃ Q : Set (Model 4),
      IsOpen Q ∧ z ∈ Q ∧ Q ⊆ U ∧
        ∀ (C : Set (Model 4)), IsCompact C → C ⊆ Q →
          ∃ J : X →L[ℝ] Lp ℂ 2 (nativeCompactSubsetVolume C),
            IsCompactOperator J ∧ ∀ x,
              (J x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C]
                (fun z => (F x z.val : ℂ)))
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U)
    (T : X →L[ℝ] Lp ℝ 2 (volume.restrict P))
    (hT : ∀ x, (T x : Model 4 → ℝ) =ᵐ[volume.restrict P] F x) :
    IsCompactOperator T := by
  classical
  choose Q hQo hzQ hQU hlocalQ using (fun z : P => hlocal z.val (hPU z.property))
  choose C hCc hzC hCQ using (fun z : P => exists_compact_subset (hQo z) (hzQ z))
  obtain ⟨t,ht⟩ := hP.elim_finite_subcover (fun z : P => interior (C z))
    (fun _ => isOpen_interior) (by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hzC ⟨z,hz⟩⟩)
  choose J hJc hJa using (fun i : t => hlocalQ i.val (C i.val) (hCc i.val) (hCQ i.val))
  let D := ContinuousLinearMap.pi J
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi J hJc
  apply isCompactOperator_of_norm_le_compact D T hDc (Fintype.card t) (by positivity)
  intro x
  have hnorm (i : t) : ‖J i x‖ =
      (eLpNorm (F x) 2 (volume.restrict (C i.val))).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hJa i x)]
    have hm := hmem (C i.val) (hCc i.val) ((hCQ i.val).trans (hQU i.val)) x
    have hmc : MemLp (fun z => (F x z : ℂ)) 2 (volume.restrict (C i.val)) := hm.ofReal
    have hp := eLpNorm_comp_measurePreserving (p := 2) hmc.aestronglyMeasurable
      (nativeSubsetVolumePreserving (C i.val) (hCc i.val).measurableSet)
    have he : eLpNorm (fun z => (F x z : ℂ)) 2 (volume.restrict (C i.val)) =
        eLpNorm (F x) 2 (volume.restrict (C i.val)) :=
      eLpNorm_congr_norm_ae hmc.aestronglyMeasurable hm.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => Complex.norm_real _))
    exact congrArg ENNReal.toReal (hp.trans he)
  have hcoeff (i : t) : eLpNorm (F x) 2 (volume.restrict (C i.val)) ≤ ‖D x‖ₑ := by
    rw [←ENNReal.ofReal_toReal
      (hmem (C i.val) (hCc i.val) ((hCQ i.val).trans (hQU i.val)) x).ne,
      ←hnorm i,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D x) i)
  have hcover : P ⊆ ⋃ i : t, C i.val := by
    intro z hz
    obtain ⟨i,hit,hi⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact Set.mem_iUnion.mpr ⟨⟨i,hit⟩,interior_subset hi⟩
  have hb := restrictedLp_finite_cover volume (F x) P hP.measurableSet (hmem P hP hPU x)
    (fun i : t => C i.val) (fun i => (hCc i.val).measurableSet) hcover
  have hs : (∑ i : t, eLpNorm (F x) 2 (volume.restrict (C i.val))) ≤
      (Fintype.card t : ℝ≥0∞)*‖D x‖ₑ := by
    calc
      _ ≤ ∑ _i : t, ‖D x‖ₑ := Finset.sum_le_sum (fun i _ => hcoeff i)
      _ = _ := by simp
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top) (hb.trans hs)
  rw [Lp.norm_def,eLpNorm_congr_ae (hT x)]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm] using hr

#print axioms restrictedLp_finite_cover
#print axioms isCompactOperator_of_local_sameValue
end KnotHolonomy.ContractRevision20261030.FiniteLocalSameValueRellich
end
