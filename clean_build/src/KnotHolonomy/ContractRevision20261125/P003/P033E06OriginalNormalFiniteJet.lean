import KnotHolonomy.ContractRevision20261125.P003.P033E06CompactStages
import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCoverActual

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open scoped Topology ENNReal BigOperators ContDiff Manifold
open Set MeasureTheory Filter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeMollifierApproximation
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
open KnotHolonomy.ContractRevision20261125.P003.P033E06CompactStages

namespace KnotHolonomy.ContractRevision20261125.P003.P033E06OriginalNormalFiniteJet

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

private theorem originalNormalNormalizedCover_restrict_le
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (L : Set (NativeE 4)) (hL : IsCompact L) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      (originalNormalNormalizedCoverMeasure S p).restrict L ≤
        c • (volume : Measure (NativeE 4)) := by
  let ρ : NativeE 4 → ℝ := originalFullCoverGramDensity S p
  let V : Set (NativeE 4) :=
    ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)
  have hV : MeasurableSet V :=
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
      (S.metricData.normalCharts p).chart.open_source.measurableSet
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn
    (originalFullCoverGramDensity_continuous S hS p).continuousOn
  let c₀ : ℝ≥0∞ := (nu : ℝ≥0∞)⁻¹
  let C : ℝ≥0∞ := ENNReal.ofReal (max 0 B)
  have hnu : (nu : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.metric.1.ne'
  have hc₀ : c₀ ≠ ⊤ := ENNReal.inv_ne_top.mpr hnu
  refine ⟨c₀*C, ENNReal.mul_ne_top hc₀ ENNReal.ofReal_ne_top, ?_⟩
  apply Measure.le_iff.mpr
  intro T hT
  have hTL := hT.inter hL.isClosed.measurableSet
  have hTLV := hTL.inter hV
  change ((c₀ • ((volume : Measure (NativeE 4)).withDensity
    (fun z => ENNReal.ofReal (ρ z))).restrict V).restrict L) T ≤
      ((c₀*C) • (volume : Measure (NativeE 4))) T
  rw [Measure.restrict_smul, Measure.smul_apply, Measure.restrict_apply hT,
    Measure.restrict_apply hTL, withDensity_apply _ hTLV]
  simp only [Measure.smul_apply, smul_eq_mul]
  have hInt : (∫⁻ z in (T ∩ L) ∩ V, ENNReal.ofReal (ρ z)) ≤
      C * (volume : Measure (NativeE 4)) ((T ∩ L) ∩ V) := by
    calc
      _ ≤ ∫⁻ _ in (T ∩ L) ∩ V, C := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (NativeE 4))) hTLV] with z hz
        apply ENNReal.ofReal_le_ofReal
        have hbz : |ρ z| ≤ B := by
          change |originalFullCoverGramDensity S p z| ≤ B
          simpa only [Real.norm_eq_abs] using hB z hz.1.2
        exact (le_abs_self (ρ z)).trans (hbz.trans (le_max_right 0 B))
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  calc
    _ ≤ c₀ * (C * (volume : Measure (NativeE 4)) ((T ∩ L) ∩ V)) :=
      by gcongr
    _ ≤ c₀ * (C * (volume : Measure (NativeE 4)) T) := by
      have ht : (volume : Measure (NativeE 4)) ((T ∩ L) ∩ V) ≤ volume T :=
        measure_mono (inter_subset_left.trans inter_subset_left)
      gcongr
    _ = _ := (mul_assoc _ _ _).symm

private theorem error_ae_slot_sub
    (r m : ℕ) (δ : ℝ) (hδ : 0 < δ) (J : WeakJetData 4 r m) (a : JetIndex 4 m) (N : ℕ) :
    (fun x => smoothSlotCandidate 4 r m δ hδ J a N x - J.slot a x) =ᵐ[volume]
      (fun x => (slotApproximation 4 r m δ hδ J a N - J.slot a) x) := by
  have h₁ : (fun x => slotApproximation 4 r m δ hδ J a N x) =ᵐ[volume]
      smoothSlotCandidate 4 r m δ hδ J a N :=
    l2Mollify_ae_smoothTest 4 r (approximationRadius δ N) (approximationRadius_pos δ hδ N) (J.slot a)
  have h₂ := Lp.coeFn_sub (slotApproximation 4 r m δ hδ J a N) (J.slot a)
  filter_upwards [h₁,h₂] with x hx hy
  change smoothSlotCandidate 4 r m δ hδ J a N x - J.slot a x =
    (slotApproximation 4 r m δ hδ J a N - J.slot a) x
  exact (congrArg (fun v => v - J.slot a x) hx.symm).trans hy.symm

def originalNormalFiniteJetError {ι : Type*} [Fintype ι] {r m : ℕ}
    (S : ASDSetup.Raw.{u} d nu omega) (p : ι → Completion.Surface d)
    (L : ι → Set (NativeE 4)) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (J : ι → WeakJetData 4 r m) (N : ℕ) : ℝ :=
  ∑ i : ι, ∑ a : JetIndex 4 m,
    (eLpNorm (fun x => smoothSlotCandidate 4 r m (δ i) (hδ i) (J i) a N x - (J i).slot a x)
      2 ((originalNormalNormalizedCoverMeasure S (p i)).restrict (L i))).toReal ^ 2

theorem originalNormalFiniteJet_memLp {ι : Type*} {r m : ℕ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : ι → Completion.Surface d) (L : ι → Set (NativeE 4)) (hL : ∀ i, IsCompact (L i))
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (J : ι → WeakJetData 4 r m)
    (i : ι) (a : JetIndex 4 m) (N : ℕ) :
    MemLp (fun x => smoothSlotCandidate 4 r m (δ i) (hδ i) (J i) a N x - (J i).slot a x)
      2 ((originalNormalNormalizedCoverMeasure S (p i)).restrict (L i)) := by
  obtain ⟨c,hc,hle⟩ := originalNormalNormalizedCover_restrict_le S hS (p i) (L i) (hL i)
  have h := error_ae_slot_sub r m (δ i) (hδ i) (J i) a N
  have hvol := MemLp.ae_eq h.symm
    (Lp.memLp (slotApproximation 4 r m (δ i) (hδ i) (J i) a N - (J i).slot a))
  exact MemLp.of_measure_le_smul hc hle hvol

private theorem originalNormalSlotError_tendsto
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (L : Set (NativeE 4)) (hL : IsCompact L)
    (r m : ℕ) (δ : ℝ) (hδ : 0 < δ) (J : WeakJetData 4 r m) (a : JetIndex 4 m) :
    Tendsto (fun N => (eLpNorm
      (fun x => smoothSlotCandidate 4 r m δ hδ J a N x - J.slot a x) 2
      ((originalNormalNormalizedCoverMeasure S p).restrict L)).toReal) atTop (𝓝 0) := by
  let μ := (originalNormalNormalizedCoverMeasure S p).restrict L
  obtain ⟨c,hc,hle⟩ := originalNormalNormalizedCover_restrict_le S hS p L hL
  have hAC : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  let U : ℕ → ChartL2 4 r := fun N => slotApproximation 4 r m δ hδ J a N - J.slot a
  let b : ℝ≥0∞ := c ^ ((1 / (2 : ℝ≥0∞)).toReal)
  have hb : b ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc).ne
  have hs (N : ℕ) :
      (eLpNorm (fun x => smoothSlotCandidate 4 r m δ hδ J a N x - J.slot a x) 2 μ).toReal
        ≤ b.toReal * ‖U N‖ := by
    have hEq := (error_ae_slot_sub r m δ hδ J a N).filter_mono hAC.ae_le
    rw [eLpNorm_congr_ae hEq]
    have hu := Lp.memLp (U N)
    have hle' := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) (fun x => U N x) hle
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hu.aestronglyMeasurable] at hle'
    change eLpNorm (fun x => U N x) 2 μ ≤ b * eLpNorm (fun x => U N x) 2 volume at hle'
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hb hu.eLpNorm_ne_top) hle'
    simpa only [ENNReal.toReal_mul, Lp.norm_def] using hreal
  have hu : Tendsto U atTop (𝓝 0) := by
    simpa only [U, sub_self] using (slotApproximation_tendsto 4 r m δ hδ J a).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => J.slot a) atTop (𝓝 (J.slot a)))
  have htop : Tendsto (fun N => b.toReal * ‖U N‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using tendsto_const_nhds.mul hu.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun _ => ENNReal.toReal_nonneg) hs

theorem originalNormalFiniteJet_tendsto {ι : Type*} [Fintype ι] {r m : ℕ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : ι → Completion.Surface d) (L : ι → Set (NativeE 4)) (hL : ∀ i, IsCompact (L i))
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (J : ι → WeakJetData 4 r m)
    (hLV : ∀ i, L i ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts (p i)))
    (K₀ : ι → Set (NativeE 4))
    (hmargin : ∀ i, ∀ x ∉ L i, ∀ z ∈ K₀ i, δ i ≤ ‖x-z‖)
    (hsupport : ∀ i, (K₀ i).indicator (fun x => (J i).slot (zeroJetIndex 4 m) x)
      =ᵐ[volume] fun x => (J i).slot (zeroJetIndex 4 m) x) :
    (∀ i N, ∃ F : testStage 4 r (L i),
      F.val = smoothSlotCandidate 4 r m (δ i) (hδ i) (J i) (zeroJetIndex 4 m) N ∧
      ∀ n (hn : n ≤ m) (a : Fin n → Fin 4) x,
        smoothSlotCandidate 4 r m (δ i) (hδ i) (J i) ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩ N x =
          iteratedFDeriv ℝ n F.val x (reverseBasisTuple 4 n a)) ∧
    Tendsto (originalNormalFiniteJetError S p L δ hδ J) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro i N
    exact ⟨compactE06Stage 4 r m (J i) (K₀ i) (L i) (δ i) (hδ i) (hmargin i) (hsupport i) N,
      rfl, compactE06Stage_orderedReadback 4 r m (J i) (K₀ i) (L i) (δ i) (hδ i)
        (hmargin i) (hsupport i) N⟩
  · have hslot (i : ι) (a : JetIndex 4 m) := originalNormalSlotError_tendsto S hS
      (p i) (L i) (hL i) r m (δ i) (hδ i) (J i) a
    have hp (i : ι) (a : JetIndex 4 m) := (hslot i a).pow 2
    have hi (i : ι) := tendsto_finsetSum Finset.univ (fun a _ => hp i a)
    have h := tendsto_finsetSum Finset.univ (fun i _ => hi i)
    unfold originalNormalFiniteJetError
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero] using h

#check originalNormalFiniteJetError
#check originalNormalFiniteJet_memLp
#check originalNormalFiniteJet_tendsto
#print axioms originalNormalFiniteJetError
#print axioms originalNormalFiniteJet_memLp
#print axioms originalNormalFiniteJet_tendsto

end KnotHolonomy.ContractRevision20261125.P003.P033E06OriginalNormalFiniteJet
