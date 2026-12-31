import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators KnotHolonomy.ProofExecution20261113.S4RoundVolume
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport

open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry

private theorem originalRoundZero_openEmbedding : IsOpenEmbedding chartZero := by
  rw [← show (chartZeroOPH.symm : E4 → S4) = chartZero from
    funext chartZeroOPH_inverse_literal]
  exact chartZeroOPH.symm.isOpenEmbedding chartZero_target

def omittedRoundPoint : S4 := ⟨-north, by
  simpa [Metric.mem_sphere, dist_zero_right] using neg_north_norm⟩

theorem originalRoundZero_range : range chartZero = {omittedRoundPoint}ᶜ := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have hm : chartZeroOPH.symm x ∈ chartZeroOPH.source :=
      chartZeroOPH.map_target (by rw [chartZero_target]; exact mem_univ x)
    rw [chartZeroOPH_inverse_literal] at hm
    intro h
    exact (chartZero_source _).mp hm (congrArg Subtype.val (mem_singleton_iff.mp h))
  · intro hp
    have hn : (p : E5) ≠ -north := by
      intro hh
      exact hp (mem_singleton_iff.mpr (Subtype.ext hh))
    exact ⟨chartZeroOPH p, chartZero_leftInverse p hn⟩

/-- The Euclidean read, not a subtraction of point masses in the punctured chart. -/
def nativeFiniteRead (L : FiniteMeasure S4) : FiniteMeasure E4 := L.comap chartZero

/-- Local Portmanteau inequalities for the same native measures. -/
def NativeLocalMassBounds (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) : Prop :=
  (∀ K : Set E4, IsCompact K →
    atTop.limsup (fun n => (m n : Measure E4) K) ≤ (L : Measure E4) K) ∧
  (∀ U : Set E4, IsOpen U →
    (L : Measure E4) U ≤ atTop.liminf (fun n => (m n : Measure E4) U))

private theorem normalize_open_mass_lower {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] [Nonempty X]
    {m : ℕ → FiniteMeasure X} {M : ℝ≥0} {P : ProbabilityMeasure X}
    (hM : Tendsto (fun n => (m n).mass) atTop (𝓝 M))
    (hP : Tendsto (fun n => (m n).normalize) atTop (𝓝 P))
    {U : Set X} (hU : IsOpen U) :
    ((M • P.toFiniteMeasure : FiniteMeasure X) : Measure X) U ≤
      atTop.liminf (fun n => (m n : Measure X) U) := by
  have hm : Tendsto (fun n => ((m n).mass : ℝ≥0∞)) atTop (𝓝 (M : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.tendsto M).comp hM
  have hs (n : ℕ) : (m n : Measure X) U =
      ((m n).mass : ℝ≥0∞) * ((m n).normalize : Measure X) U := by
    nth_rw 1 [(m n).self_eq_mass_smul_normalize]
    rfl
  simp only [FiniteMeasure.toMeasure_smul, Measure.smul_apply]
  change (M : ℝ≥0∞) * (P : Measure X) U ≤ _
  simp_rw [hs]
  calc
    _ ≤ (M : ℝ≥0∞) * atTop.liminf (fun n => ((m n).normalize : Measure X) U) :=
      by simpa only [mul_comm] using
        (mul_le_mul_left (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hU) (M : ℝ≥0∞))
    _ ≤ _ := by
      rw [← hm.liminf_eq]
      exact ENNReal.le_liminf_mul (f := atTop)

/-- Select the two weak limits on the original round compactification simultaneously. No
positive lower bound or tightness of the mass in the uncompactified charts is assumed. -/
def ExpectedB2809JointRoundFiniteMassSubsequence : Prop :=
  ∀ (m₀ m₁ : ℕ → FiniteMeasure E4) (C : ℝ≥0)
    (hC : ∀ n, (m₀ n).mass ≤ C)
    (hSame : ∀ n, (m₁ n).mass = (m₀ n).mass) ,
    ∃ (κ : ℕ → ℕ) (L₀ L₁ : FiniteMeasure S4),
      StrictMono κ ∧
      Tendsto (fun n => (m₀ (κ n)).map chartZero) atTop (𝓝 L₀) ∧
      Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 L₁) ∧
      L₀.mass = L₁.mass ∧ L₀.mass ≤ C ∧
      NativeLocalMassBounds (m₀ ∘ κ) (nativeFiniteRead L₀) ∧
      NativeLocalMassBounds (m₁ ∘ κ) (nativeFiniteRead L₁) ∧
      (∀ L ∈ ({L₀, L₁} : Set (FiniteMeasure S4)),
        (L : Measure S4) univ = (nativeFiniteRead L : Measure E4) univ +
          (L : Measure S4) {omittedRoundPoint})

theorem actual_joint_round_finite_mass_subsequence :
    ExpectedB2809JointRoundFiniteMassSubsequence := by
  intro m₀ m₁ C hC hSame
  classical
  letI : CompactSpace S4 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E5) 1)
  letI : Nonempty S4 := ⟨omittedRoundPoint⟩
  let hEmb : MeasurableEmbedding chartZero :=
    by
      rw [← show (chartZeroOPH.symm : E4 → S4) = chartZero from
        funext chartZeroOPH_inverse_literal]
      exact KnotHolonomy.ProofExecution20261113.S4RoundVolume.inverse_chart_embedding chartZeroOPH chartZero_target
  let a₀ := fun n => (m₀ n).map chartZero
  let a₁ := fun n => (m₁ n).map chartZero
  have mass_map (m : FiniteMeasure E4) : (m.map chartZero).mass = m.mass := by
    apply ENNReal.coe_inj.mp
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
      (m.map_apply' hEmb.measurable.aemeasurable MeasurableSet.univ), preimage_univ]
  have hm₀ (n : ℕ) : (a₀ n).mass = (m₀ n).mass := mass_map (m₀ n)
  have hm₁ (n : ℕ) : (a₁ n).mass = (m₀ n).mass := (mass_map (m₁ n)).trans (hSame n)
  let seq : ℕ → ℝ≥0 × (ProbabilityMeasure S4 × ProbabilityMeasure S4) :=
    fun n => ((m₀ n).mass, (a₀ n).normalize, (a₁ n).normalize)
  have hK : IsCompact (Icc (0 : ℝ≥0) C ×ˢ
      (univ : Set (ProbabilityMeasure S4 × ProbabilityMeasure S4))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨M,P₀,P₁⟩, hmem, κ, hκ, hlim⟩ :=
    hK.isSeqCompact (x := seq) (fun n => ⟨⟨bot_le,hC n⟩,mem_univ _⟩)
  have hM : Tendsto (fun n => (m₀ (κ n)).mass) atTop (𝓝 M) :=
    (continuous_fst.tendsto (M,P₀,P₁)).comp hlim
  have hP₀ : Tendsto (fun n => (a₀ (κ n)).normalize) atTop (𝓝 P₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hP₁ : Tendsto (fun n => (a₁ (κ n)).normalize) atTop (𝓝 P₁) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have complete (m : ℕ → FiniteMeasure E4) (P : ProbabilityMeasure S4)
      (hm : ∀ n, ((m n).map chartZero).mass = (m₀ n).mass)
      (hp : Tendsto (fun n => ((m (κ n)).map chartZero).normalize) atTop (𝓝 P)) :
      let L : FiniteMeasure S4 := M • P.toFiniteMeasure
      Tendsto (fun n => (m (κ n)).map chartZero) atTop (𝓝 L) ∧ L.mass = M ∧
        NativeLocalMassBounds (m ∘ κ) (nativeFiniteRead L) := by
    let a := fun n => (m (κ n)).map chartZero
    have haM : Tendsto (fun n => (a n).mass) atTop (𝓝 M) := by
      simpa only [a, hm] using hM
    have hpf : Tendsto (fun n => (a n).normalize.toFiniteMeasure) atTop
        (𝓝 P.toFiniteMeasure) :=
      (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hp
    let L : FiniteMeasure S4 := M • P.toFiniteMeasure
    have ha : Tendsto a atTop (𝓝 L) :=
      (haM.smul hpf).congr (fun n => (a n).self_eq_mass_smul_normalize.symm)
    have hMass : L.mass = M := tendsto_nhds_unique ha.mass haM
    refine ⟨ha, hMass, ?_, ?_⟩
    all_goals
      intro W hW
      have haW (n : ℕ) :
          (a n : Measure S4) (chartZero '' W) = (m (κ n) : Measure E4) W := by
        rw [FiniteMeasure.toMeasure_map, hEmb.map_apply, preimage_image_eq _ hEmb.injective]
      have hLW : (nativeFiniteRead (M • P.toFiniteMeasure) : Measure E4) W =
          (L : Measure S4) (chartZero '' W) := by
        exact hEmb.comap_apply (L : Measure S4) W
      change _ ≤ _ 
      simp only [Function.comp_apply, hLW, ← haW]
    · exact FiniteMeasure.limsup_measure_closed_le_of_tendsto ha
        (hW.image originalRoundZero_openEmbedding.continuous).isClosed
    · exact normalize_open_mass_lower haM hp
        (originalRoundZero_openEmbedding.isOpenMap _ hW)
  let L₀ : FiniteMeasure S4 := M • P₀.toFiniteMeasure
  let L₁ : FiniteMeasure S4 := M • P₁.toFiniteMeasure
  have hc₀ := complete m₀ P₀ hm₀ hP₀
  have hc₁ := complete m₁ P₁ hm₁ hP₁
  refine ⟨κ,L₀,L₁,hκ,hc₀.1,hc₁.1,hc₀.2.1.trans hc₁.2.1.symm,
    hc₀.2.1.trans_le hmem.1.2,hc₀.2.2,hc₁.2.2,?_⟩
  intro L _
  change (L : Measure S4) univ = ((L : Measure S4).comap chartZero) univ +
    (L : Measure S4) {omittedRoundPoint}
  rw [hEmb.comap_apply, image_univ, originalRoundZero_range, add_comm]
  exact (measure_add_measure_compl (measurableSet_singleton omittedRoundPoint)).symm


private def τbuffer (δ : ℝ) (n : ℕ) : ℝ := δ / ((n : ℝ) + 1)

private theorem τbuffer_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 < τbuffer δ n ∧ τbuffer δ n ≤ δ := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have hi : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact ⟨div_pos hδ (by positivity), div_le_self hδ.le hn⟩

private theorem τbuffer_tendsto (δ : ℝ) : Tendsto (τbuffer δ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    by
      refine tendsto_atTop.2 ?_
      intro x
      obtain ⟨N,hN⟩ := exists_nat_gt x
      filter_upwards [eventually_ge_atTop N] with n hh
      have hm : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh
      linarith
  have hinv := tendsto_inv_atTop_zero.comp h
  change Tendsto (fun n : ℕ => δ / ((n : ℝ)+1)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
    (tendsto_const_nhds.mul hinv : Tendsto
      (fun n : ℕ => δ * ((n : ℝ)+1)⁻¹) atTop (𝓝 (δ*0)))

set_option maxHeartbeats 350000 in
private theorem actual_native_round_diffuse_read_on_compact
    (m : ℕ → FiniteMeasure E4) (L ν : FiniteMeasure E4)
    (H : Finset E4) (hb : NativeLocalMassBounds m L)
    (hread : ∀ K : Set E4, IsCompact K → Disjoint K (H : Set E4) →
      Tendsto (fun n => (m n : Measure E4) K) atTop (𝓝 ((ν : Measure E4) K)))
    (K : Set E4) (hK : IsCompact K) (hKH : Disjoint K (H : Set E4)) :
    (L : Measure E4) K = (ν : Measure E4) K := by
  have hOutside : K ⊆ (H : Set E4)ᶜ := disjoint_left.mp hKH
  have hOpen : IsOpen ((H : Set E4)ᶜ) := H.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hδH⟩ := hK.exists_cthickening_subset_open hOpen hOutside
  apply le_antisymm
  swap
  · rw [← (hread K hK hKH).limsup_eq]
    exact hb.1 K hK
  have hT :
      Tendsto (fun n => (ν : Measure E4) (Metric.cthickening (τbuffer δ n) K))
        atTop (𝓝 ((ν : Measure E4) K)) :=
    (tendsto_measure_cthickening_of_isClosed
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ hK.isClosed).comp (τbuffer_tendsto δ)
  apply ge_of_tendsto hT
  apply Eventually.of_forall
  intro n
  have hsmall := τbuffer_le hδ n
  let O := Metric.thickening (τbuffer δ n) K
  let F := Metric.cthickening (τbuffer δ n) K
  have hF : IsCompact F := hK.cthickening
  have hFH : Disjoint F (H : Set E4) := by
    apply disjoint_left.mpr
    exact ((Metric.cthickening_mono hsmall.2 K).trans hδH)
  have hOF : O ⊆ F := Metric.thickening_subset_cthickening _ _
  have htest := (hread F hF hFH).limsup_eq
  calc
    _ ≤ (L : Measure E4) O := measure_mono (Metric.self_subset_thickening hsmall.1 K)
    _ ≤ atTop.liminf (fun n => (m n : Measure E4) O) := hb.2 O Metric.isOpen_thickening
    _ ≤ atTop.limsup (fun n => (m n : Measure E4) O) :=
      Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ atTop.limsup (fun n => (m n : Measure E4) F) :=
      Filter.limsup_le_limsup (Eventually.of_forall (fun n => measure_mono hOF))
    _ = _ := htest

set_option maxHeartbeats 350000 in
theorem original_finite_punctures_account_for_the_entire_local_measure
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (H : Finset E4)
    (f : E4 → ℝ) (hfi : Integrable f (volume : Measure E4))
    (hf : 0 ≤ᵐ[(volume : Measure E4)] f)
    (hb : NativeLocalMassBounds m L)
    (hread : ∀ K : Set E4, IsCompact K → Disjoint K (H : Set E4) →
      Tendsto (fun n => (m n : Measure E4) K) atTop
        (𝓝 (ENNReal.ofReal (∫ x in K, f x ∂(volume : Measure E4))))) :
    let diffuse := (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
    (L : Measure E4) = diffuse + Measure.sum
      (fun p : (H : Set E4) => ((L : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (∀ p : E4, p ∉ H → (L : Measure E4) {p} = 0) := by
  classical
  let diffuse := (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
  have hread' (W : Set E4) (hW : MeasurableSet W) :
      diffuse W = ENNReal.ofReal (∫ x in W, f x ∂(volume : Measure E4)) := by
    rw [withDensity_apply _ hW,
      ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
        (ae_restrict_of_ae hf)]
  let ν : FiniteMeasure E4 := ⟨diffuse, ⟨by
    rw [hread' univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩⟩
  letI : IsFiniteMeasure diffuse := ν.2
  have hComp (K : Set E4) (hk : IsCompact K) (hd : Disjoint K (H : Set E4)) :
      (L : Measure E4) K = diffuse K :=
    actual_native_round_diffuse_read_on_compact m L ν H hb
      (fun W hw hwd => by
        change Tendsto (fun n => (m n : Measure E4) W) atTop (𝓝 (diffuse W))
        rw [hread' W hw.measurableSet]
        exact hread W hw hwd)
      K hk hd
  have hH : MeasurableSet (H : Set E4) := H.finite_toSet.measurableSet
  have hR : (L : Measure E4).restrict (H : Set E4)ᶜ = diffuse.restrict (H : Set E4)ᶜ := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hm : MeasurableSet (A ∩ (H : Set E4)ᶜ) := hA.inter hH.compl
    have h₁ := hm.measure_eq_iSup_isCompact (L : Measure E4)
    have h₂ := hm.measure_eq_iSup_isCompact diffuse
    rw [h₁, h₂]
    exact iSup_congr (fun K => iSup_congr (fun hKA => iSup_congr (fun hK =>
      hComp K hK (disjoint_left.mpr (fun _ hx => (hKA hx).2)))))
  have hNull : diffuse (H : Set E4) = 0 :=
    (withDensity_absolutelyContinuous _ _) (H.finite_toSet.measure_zero _)
  have hD : diffuse.restrict (H : Set E4)ᶜ = diffuse := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hNull
  have hS : (L : Measure E4).restrict (H : Set E4) =
      Measure.sum (fun p : (H : Set E4) => ((L : Measure E4) {p.1}) • Measure.dirac p.1) := by
    have hU : (⋃ p ∈ (H : Set E4), ({p} : Set E4)) = (H : Set E4) := by ext; simp
    calc
      (L : Measure E4).restrict (H : Set E4) =
          (L : Measure E4).restrict (⋃ p ∈ (H : Set E4), ({p} : Set E4)) := by rw [hU]
      _ = _ := by
        simpa only [Measure.restrict_singleton] using
          (Measure.restrict_biUnion (μ := (L : Measure E4)) (T := (H : Set E4))
            (s := fun p => ({p} : Set E4)) H.finite_toSet.countable
            (fun _ _ _ _ hxy => disjoint_singleton.mpr hxy) measurableSet_singleton)
  refine ⟨?_,?_⟩
  · nth_rw 1 [← Measure.restrict_compl_add_restrict (μ := (L : Measure E4)) hH]
    rw [hR, hD, hS]
  · intro p hp
    rw [hComp {p} isCompact_singleton (by simpa using hp)]
    exact (withDensity_absolutelyContinuous _ _) (measure_singleton p)

set_option maxHeartbeats 350000 in
private theorem actual_native_match_one_sided_mass
    (m₀ m₁ : ℕ → FiniteMeasure E4) (L₀ L₁ : FiniteMeasure E4)
    (T : ℕ → E4 ≃ₜ E4) (T₀ : E4 ≃ₜ E4)
    (h₀ : NativeLocalMassBounds m₀ L₀) (h₁ : NativeLocalMassBounds m₁ L₁)
    (hT : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist (T n x) (T₀ x) < ε)
    (hStage : ∀ n (W : Set E4), MeasurableSet W →
      (m₁ n : Measure E4) W = (m₀ n : Measure E4) (T n '' W))
    (K : Set E4) (hK : IsCompact K) :
    (L₁ : Measure E4) K ≤ (L₀ : Measure E4) (T₀ '' K) := by
  let J : Set E4 := T₀ '' K
  have hJ : IsCompact J := hK.image T₀.continuous
  have hTend : Tendsto (fun n => (L₀ : Measure E4) (Metric.cthickening (τbuffer 1 n) J))
      atTop (𝓝 ((L₀ : Measure E4) J)) :=
    (tendsto_measure_cthickening_of_isClosed
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ hJ.isClosed).comp (τbuffer_tendsto 1)
  apply ge_of_tendsto hTend
  apply Eventually.of_forall
  intro k
  let ε := τbuffer 1 k
  have hε : 0 < ε := (τbuffer_le zero_lt_one k).1
  let O := Metric.thickening 1 K ∩ T₀ ⁻¹' Metric.thickening (ε / 2) J
  have hO : IsOpen O :=
    Metric.isOpen_thickening.inter (Metric.isOpen_thickening.preimage T₀.continuous)
  have hKO : K ⊆ O := fun x hx => ⟨Metric.self_subset_thickening zero_lt_one K hx,
    Metric.self_subset_thickening (half_pos hε) J (mem_image_of_mem T₀ hx)⟩
  have hb := (hK.cthickening (r := 1)).isBounded
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0 : E4)
  let F := Metric.cthickening ε J
  have hF : IsCompact F := hJ.cthickening
  have hNear : ∀ᶠ n in atTop, (T n '' O) ⊆ F := by
    filter_upwards [hT R (ε / 2) (half_pos hε)] with n hn
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hy
    have hx₁ : x ∈ Metric.thickening (1:ℝ) K := hx.1
    have hx₂ : T₀ x ∈ Metric.thickening (ε/2) J := hx.2
    have hx₃ : x ∈ Metric.cthickening (1:ℝ) K :=
      Metric.thickening_subset_cthickening 1 K hx₁
    have hd : dist (T n x) (T₀ x) < ε/2 := hn x (hR hx₃)
    have hw : ∃ z : E4, z ∈ J ∧ dist (T₀ x) z < ε/2 :=
      (Metric.mem_thickening_iff (E := J) (x := T₀ x)).mp hx₂
    obtain ⟨z,hz,hz'⟩ := hw
    have hsz : dist (T n x) (T₀ x) + dist (T₀ x) z < ε/2 + ε/2 := add_lt_add hd hz'
    have heq : ε/2 + ε/2 = ε := by ring
    rw [heq] at hsz
    have hY : T n x ∈ Metric.thickening ε J :=
      (Metric.mem_thickening_iff (E := J) (x := T n x)).mpr
        ⟨z,hz,(dist_triangle (T n x) (T₀ x) z).trans_lt hsz⟩
    rw [← hxy]
    exact Metric.thickening_subset_cthickening ε J hY
  calc
    _ ≤ (L₁ : Measure E4) O := measure_mono hKO
    _ ≤ atTop.liminf (fun n => (m₁ n : Measure E4) O) := h₁.2 _ hO
    _ ≤ atTop.limsup (fun n => (m₁ n : Measure E4) O) :=
      Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ atTop.limsup (fun n => (m₀ n : Measure E4) F) := by
      have hMono : ∀ᶠ n in atTop, (m₁ n : Measure E4) O ≤ (m₀ n : Measure E4) F := by
        filter_upwards [hNear] with n hn
        rw [hStage n O hO.measurableSet]
        exact measure_mono hn
      exact Filter.limsup_le_limsup hMono (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ _ := h₀.1 F hF

set_option maxHeartbeats 350000 in
theorem actual_native_affines_transport_the_full_local_defect_measure
    (m₀ m₁ : ℕ → FiniteMeasure E4) (L₀ L₁ : FiniteMeasure E4)
    (T : ℕ → E4 ≃ₜ E4) (T₀ : E4 ≃ₜ E4)
    (h₀ : NativeLocalMassBounds m₀ L₀) (h₁ : NativeLocalMassBounds m₁ L₁)
    (hT : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist (T n x) (T₀ x) < ε)
    (hInv : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      dist ((T n).symm x) (T₀.symm x) < ε)
    (hStage : ∀ n (W : Set E4), MeasurableSet W →
      (m₁ n : Measure E4) W = (m₀ n : Measure E4) (T n '' W)) :
    (L₁ : Measure E4) = (L₀ : Measure E4).map T₀.symm ∧
    (∀ p : E4, (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p}) := by
  have hSwap (n : ℕ) (W : Set E4) (hW : MeasurableSet W) :
      (m₀ n : Measure E4) W = (m₁ n : Measure E4) ((T n).symm '' W) := by
    rw [hStage _ _ ((T n).symm.measurableEmbedding.measurableSet_image.mpr hW),
      Set.image_image]
    simp
  have hComp (K : Set E4) (hK : IsCompact K) :
      (L₁ : Measure E4) K = (L₀ : Measure E4) (T₀ '' K) := by
    apply le_antisymm
    · exact actual_native_match_one_sided_mass m₀ m₁ L₀ L₁ T T₀ h₀ h₁ hT hStage K hK
    · have h := actual_native_match_one_sided_mass m₁ m₀ L₁ L₀
        (fun n => (T n).symm) T₀.symm h₁ h₀ hInv hSwap (T₀ '' K) (hK.image T₀.continuous)
      simpa [Set.image_image, Function.comp_def] using h
  refine ⟨?_, fun p => by simpa using hComp {p} isCompact_singleton⟩
  let L : FiniteMeasure E4 := L₀.map T₀.symm
  ext A hA
  change (L₁ : Measure E4) A = (L : Measure E4) A
  rw [hA.measure_eq_iSup_isCompact (L₁ : Measure E4),hA.measure_eq_iSup_isCompact (L : Measure E4)]
  refine iSup_congr (fun K => iSup_congr (fun _ => iSup_congr (fun hK => ?_)))
  change (L₁ : Measure E4) K = ((L₀.map T₀.symm : FiniteMeasure E4) : Measure E4) K
  rw [hComp K hK, FiniteMeasure.toMeasure_map, Measure.map_apply T₀.symm.continuous.measurable hK.measurableSet]
  rw [← T₀.image_eq_preimage_symm K]

/-- The positive native density as a finite measure on the actual affine coordinate space. -/
def nativeFiniteDensity (q : E4 → ℝ) (hiq : Integrable q (volume : Measure E4))
    (hpos : 0 ≤ᵐ[(volume : Measure E4)] q) : FiniteMeasure E4 :=
  ⟨(volume : Measure E4).withDensity (fun x => ENNReal.ofReal (q x)),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hiq hpos]
      exact ENNReal.ofReal_lt_top⟩⟩

theorem nativeFiniteDensity_measure (q : E4 → ℝ) (hq : Integrable q (volume : Measure E4))
    (hp : 0 ≤ᵐ[(volume : Measure E4)] q) (W : Set E4) (hW : MeasurableSet W) :
    (nativeFiniteDensity q hq hp : Measure E4) W = ENNReal.ofReal (∫ x in W, q x) := by
  change ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (q x))) W = _
  rw [withDensity_apply _ hW,
    ← ofReal_integral_eq_lintegral_ofReal hq.integrableOn (ae_restrict_of_ae hp)]

private theorem choose_successively_above (N : ℕ → ℕ) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∀ n, N n ≤ ι n := by
  let ι : ℕ → ℕ := Nat.rec (N 0) (fun n a => max (a + 1) (N (n+1)))
  refine ⟨ι, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    change ι n < max (ι n+1) (N (n+1))
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  · intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _

set_option maxHeartbeats 350000 in
theorem every_finite_true_atom_set_retains_its_full_masses_in_shrinking_windows
    (m : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4) (hLocal : NativeLocalMassBounds m L)
    (P : Finset E4) (hP : ∀ p ∈ P, 0 < (L : Measure E4) {p})
    (good : ℕ → Prop) (hg : ∀ᶠ n in atTop, good n) :
    ∃ (ι : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ι ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ d n ≤ 1 ∧ good (ι n)) ∧
      (∀ n, (P : Set E4).Pairwise
          (fun p q => Disjoint (Metric.closedBall p (d n)) (Metric.closedBall q (d n)))) ∧
      ∀ p ∈ P, Tendsto (fun n => (m (ι n) : Measure E4) (Metric.closedBall p (d n)))
        atTop (𝓝 ((L : Measure E4) {p})) := by
  classical
  let e := τbuffer 1
  let ε := fun n => ENNReal.ofReal (e n)
  have he (n : ℕ) : 0 < e n ∧ e n ≤ 1 := τbuffer_le zero_lt_one n
  have he' (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (he n).1
  have hδ (k : ℕ) : ∃ r : ℝ, (0 < r ∧ r < e k) ∧
      (P : Set E4).Pairwise
        (fun p q => Disjoint (Metric.closedBall p r) (Metric.closedBall q r)) ∧
      ∀ p ∈ P, (L : Measure E4) (Metric.closedBall p r) < (L : Measure E4) {p} + ε k := by
    have hpair (p q : E4) (hpq : p ≠ q) :
        ∀ᶠ r in 𝓝[>] (0:ℝ), Disjoint (Metric.closedBall p r) (Metric.closedBall q r) := by
      have hd : 0 < dist p q := dist_pos.mpr hpq
      have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r < dist p q / 2 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hd))
      exact hr.mono fun r hr => Metric.closedBall_disjoint_closedBall (by linarith)
    have hpairs : ∀ᶠ r in 𝓝[>] (0:ℝ),
        (P : Set E4).Pairwise
          (fun p q => Disjoint (Metric.closedBall p r) (Metric.closedBall q r)) := by
      exact (eventually_all_finset P).2 fun p _ =>
        (eventually_all_finset P).2 fun q _ => by
          by_cases h : p = q
          · exact Eventually.of_forall (fun _ hn => (hn h).elim)
          · exact (hpair p q h).mono (fun _ hp => fun _ => hp)
    have hupper (p : E4) :
        ∀ᶠ r in 𝓝[>] (0:ℝ),
          (L : Measure E4) (Metric.closedBall p r) < (L : Measure E4) {p} + ε k := by
      have hT : Tendsto (fun r : ℝ => (L : Measure E4) (Metric.cthickening r {p}))
          (𝓝[>] (0:ℝ)) (𝓝 ((L : Measure E4) {p})) :=
        (tendsto_measure_cthickening_of_isClosed
        (μ := (L : Measure E4)) (s := ({p} : Set E4))
        ⟨1,zero_lt_one,measure_ne_top _ _⟩ isClosed_singleton).mono_left nhdsWithin_le_nhds
      have hP : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
      filter_upwards [hP, hT.eventually_lt_const
        (ENNReal.lt_add_right (measure_ne_top _ _) (he' k).ne')] with r hr hgood
      rwa [← Metric.cthickening_singleton p hr.le]
    have hr0 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    have hr1 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < e k :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (he k).1)
    exact (by
      filter_upwards [hr0,hr1,hpairs,(eventually_all_finset P).2 (fun p _ => hupper p)]
        with r hr hr' hpair hmass
      exact ⟨⟨hr,hr'⟩,hpair,hmass⟩ :
      ∀ᶠ r in 𝓝[>] (0:ℝ), (0 < r ∧ r < e k) ∧
        (P : Set E4).Pairwise
          (fun p q => Disjoint (Metric.closedBall p r) (Metric.closedBall q r)) ∧
        ∀ p ∈ P, (L : Measure E4) (Metric.closedBall p r) < (L : Measure E4) {p} + ε k).exists
  choose d hd using hδ
  have hrow (k : ℕ) (p : E4) (hp : p ∈ P) :
      ∀ᶠ n in atTop, ((L : Measure E4) {p} - ε k <
        (m n : Measure E4) (Metric.closedBall p (d k))) ∧
        (m n : Measure E4) (Metric.closedBall p (d k)) < (L : Measure E4) {p} + ε k := by
    have hu := eventually_lt_of_limsup_lt
      ((hLocal.1 _ (isCompact_closedBall _ _)).trans_lt ((hd k).2.2 p hp))
    have hOpen := hLocal.2 (Metric.ball p (d k)) Metric.isOpen_ball
    have hl : (L : Measure E4) {p} ≤
        atTop.liminf (fun n => (m n : Measure E4) (Metric.ball p (d k))) := by
      exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (hd k).1.1))).trans hOpen
    have hlt : (L : Measure E4) {p} - ε k < (L : Measure E4) {p} :=
      ENNReal.sub_lt_self (measure_ne_top _ _) (hP p hp).ne' (he' k).ne'
    have hlo := eventually_lt_of_lt_liminf (hlt.trans_le hl)
    filter_upwards [hu,hlo] with n hU hL
    exact ⟨hL.trans_le (measure_mono Metric.ball_subset_closedBall),hU⟩
  have hevent (k : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → good n ∧
      ∀ p ∈ P, ((L : Measure E4) {p} - ε k <
        (m n : Measure E4) (Metric.closedBall p (d k))) ∧
        (m n : Measure E4) (Metric.closedBall p (d k)) < (L : Measure E4) {p} + ε k :=
    eventually_atTop.mp (hg.and ((eventually_all_finset P).2 (hrow k)))
  choose N hN using hevent
  obtain ⟨ι, hι, hιN⟩ := choose_successively_above N
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (τbuffer_tendsto 1) (fun n => (hd n).1.1.le) (fun n => (hd n).1.2.le)
  refine ⟨ι,d,hι,hd0,fun n => ⟨(hd n).1.1,(hd n).1.2.le.trans (he n).2,
    (hN n _ (hιN n)).1⟩,fun n => (hd n).2.1,?_⟩
  intro p hp
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, e, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp (τbuffer_tendsto 1)
  let A := (L : Measure E4) {p}
  have hlow : Tendsto (fun n => A - ε n) atTop (𝓝 A) := by
    simpa [Function.comp_def, A] using ((ENNReal.continuous_sub_left (measure_ne_top (L : Measure E4) {p})).tendsto
      (0:ℝ≥0∞)).comp hε
  have hup : Tendsto (fun n => A + ε n) atTop (𝓝 A) := by
    simpa using tendsto_const_nhds.add hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun n => ((hN n _ (hιN n)).2 p hp).1.le) (fun n => ((hN n _ (hιN n)).2 p hp).2.le)





#print axioms actual_joint_round_finite_mass_subsequence
#print axioms original_finite_punctures_account_for_the_entire_local_measure
#print axioms actual_native_affines_transport_the_full_local_defect_measure
#print axioms every_finite_true_atom_set_retains_its_full_masses_in_shrinking_windows
#print axioms nativeFiniteDensity_measure

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
