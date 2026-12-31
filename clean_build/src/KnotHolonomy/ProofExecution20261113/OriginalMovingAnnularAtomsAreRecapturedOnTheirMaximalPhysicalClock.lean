import KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedDisksRealizeTheirJointPhysicalDefect
import KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks
import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
import KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
import KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
import KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal NNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingAnnularAtomsAreRecapturedOnTheirMaximalPhysicalClock
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation actualLargeWeakLogClosedSupport actualLargeWeakLogNormalizedClip)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedQuantumIsChargedToItsOwnParentAtom
open OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
open OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
open OriginalJointPhysicalBubbleChargesControlRelativeScales
open OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
open OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks
open OriginalMaximalRetainedDisksRealizeTheirJointPhysicalDefect
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904Index)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure

/-- Normalize only after cutting down to the old physical ball. The extra singleton
keeps the zero rows; no positive old atom is required. Compare the probability
compactness argument of OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms:59–98. -/
private theorem oldClock (W : Set E4) (hW : IsCompact W)
    (pad : ℕ → FiniteMeasure E4) (E : ℝ)
    (hm : ∀ n, (pad n : Measure E4) Set.univ ≤ ENNReal.ofReal E)
    (hs : ∀ n, (pad n : Measure E4) Wᶜ = 0) :
    ∃ (clock : ℕ → ℕ) (Λ : FiniteMeasure E4),
      StrictMono clock ∧ Tendsto (pad ∘ clock) atTop (𝓝 Λ) := by
  classical
  let P : ℕ → ProbabilityMeasure E4 := fun n => (pad n).normalize
  let S : Set (ProbabilityMeasure E4) := {q | ∀ _n : ℕ, q Wᶜ ≤ 0}
  have hS : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _n : ℕ => (0 : ℝ≥0)) (K := fun _n : ℕ => W)
      tendsto_const_nhds (fun _ => hW) (Or.inr monotone_const)
  have hP (n : ℕ) : P n ∈ S ∪ {(0 : FiniteMeasure E4).normalize} := by
    by_cases h : pad n = 0
    · right
      simp [P, h]
    left
    have hz : pad n Wᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (hs n)
    intro j
    change (pad n).normalize Wᶜ ≤ 0
    simp [(pad n).normalize_eq_of_nonzero h, hz]
  have hmB (n : ℕ) : (pad n).mass ≤ E.toNNReal := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass]
    simpa only [ENNReal.ofNNReal_toNNReal] using hm n
  let seq : ℕ → ℝ≥0 × ProbabilityMeasure E4 := fun n => ((pad n).mass, P n)
  have hprod : IsCompact (Set.Icc (0 : ℝ≥0) E.toNNReal ×ˢ
      (S ∪ {(0 : FiniteMeasure E4).normalize})) := isCompact_Icc.prod (hS.union isCompact_singleton)
  obtain ⟨⟨M,Q⟩,_,clock,hmn,hl⟩ :=
    hprod.isSeqCompact (x := seq) (fun n => ⟨⟨bot_le,hmB n⟩,hP n⟩)
  have hm' : Tendsto (fun n => (pad (clock n)).mass) atTop (𝓝 M) :=
    (continuous_fst.tendsto (M,Q)).comp hl
  have hq : Tendsto (P ∘ clock) atTop (𝓝 Q) :=
    (continuous_snd.tendsto (M,Q)).comp hl
  have hq' : Tendsto (fun n => (P (clock n)).toFiniteMeasure) atTop (𝓝 Q.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hq
  refine ⟨clock,M • Q.toFiniteMeasure,hmn,(hm'.smul hq').congr ?_⟩
  exact fun n => ((pad (clock n)).self_eq_mass_smul_normalize).symm

private theorem cutoffPortion (raw e : E4 → ℝ) (U : Set E4) (phys : Measure E4) [IsFiniteMeasure phys]
    (h : phys = (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x)))
    (hi : Integrable e (volume : Measure E4)) (hp : ∀ x, 0 ≤ e x)
    (he : EqOn e raw U) (B : Set E4) (hB : MeasurableSet B) (hU : B ⊆ U) :
    phys B = ENNReal.ofReal (∫ x in B, raw x) := by
  have hm : phys B = ∫⁻ x in B, ENNReal.ofReal (e x) := by
    rw [h,withDensity_apply _ hB]
  have hne : (∫⁻ x in B, ENNReal.ofReal (e x)) ≠ ⊤ := hm ▸ measure_ne_top phys B
  have hr : (∫ x in B, e x) = ∫ x in B, raw x :=
    setIntegral_congr_fun hB (fun x hx => he (hU hx))
  have heq := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp)
    ((hi.integrableOn : IntegrableOn e B (volume : Measure E4))).aestronglyMeasurable
  rw [hm,← hr,heq,ENNReal.ofReal_toReal hne]

private theorem readWindow (phys : Measure E4) (P : FiniteMeasure E4)
    (K : Set E4) (Y : E4) (s : ℝ) (hs : 0 < s)
    (hP : (P : Measure E4) = (Measure.map
      (actualLargeWeakLogInverseDilation Y s) phys).restrict K)
    (B : Set E4) (hb : MeasurableSet B) (hbk : B ⊆ K) :
    MeasurableSet ((fun z : E4 => Y + s • z) '' B) ∧
      (P : Measure E4) B = phys ((fun z : E4 => Y + s • z) '' B) := by
  let f := actualLargeWeakLogInverseDilation Y s
  have hf : Measurable f := by
    change Measurable (fun x : E4 => s⁻¹ • (x-Y))
    fun_prop
  have hi : (fun z : E4 => Y + s • z) '' B = f ⁻¹' B := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change s⁻¹ • (Y + s • x - Y) ∈ B
      rwa [add_sub_cancel_left,inv_smul_smul₀ hs.ne']
    · intro h
      refine ⟨f z,h,?_⟩
      change Y + s • s⁻¹ • (z - Y) = z
      rw [smul_inv_smul₀ hs.ne',add_comm,sub_add_cancel]
  rw [hi,hP,Measure.restrict_apply hb,Set.inter_eq_self_of_subset_left hbk,
    Measure.map_apply hf hb]
  exact ⟨hf hb,rfl⟩

private theorem zeroRead (phys : Measure E4) (W : Set E4) :
    phys.restrict W =
      (Measure.map (actualLargeWeakLogInverseDilation 0 1) phys).restrict W := by
  have he : actualLargeWeakLogInverseDilation 0 1 = id := by
    funext z
    change (1 : ℝ)⁻¹ • (z - 0) = z
    simp
  rw [he,Measure.map_id]

/-- Rebase every test, not only the scale of the new child. The observation
radius pays for the entire moving window, and all protected reads are on the
same old density, including the pre-tail rows. -/
private theorem registerInPhysicalBall
    {x₀ p : E4} {W U K : Set E4} {δ : ℝ} {j : ℕ → ℕ}
    {Y : ℕ → E4} {s : ℕ → ℝ} {raw : ℕ → E4 → ℝ}
    {P : ℕ → FiniteMeasure E4} {L : FiniteMeasure E4}
    (w : B2895NativeRetainedChildRead x₀ p K U δ j Y s raw P L)
    (phys pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (rad : ℕ → ℝ) (hj : StrictMono j) (hs : ∀ n, 0 < s n)
    (hr : Tendsto rad atTop (𝓝 0)) (hw : W ⊆ U)
    (hb : ∀ n, 0 < rad n ∧ Metric.closedBall x₀ (rad n) ⊆ interior W ∧
      (fun x : E4 => Y n + s n • x) '' K ⊆ Metric.closedBall x₀ (rad n))
    (hP : ∀ n, (P n : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n))
        (phys (j n) : Measure E4)).restrict K)
    (hW : ∀ n, (pad n : Measure E4) = (phys n : Measure E4).restrict W)
    (hRaw : ∀ n B, MeasurableSet B → B ⊆ U →
      (phys n : Measure E4) B = ENNReal.ofReal (∫ x in B, raw n x))
    (hl : Tendsto (pad ∘ j) atTop (𝓝 Λ)) :
    ∃ w₀ : B2895NativeRetainedChildRead x₀ x₀ W U δ id
        (fun _ => 0) (fun _ => 1) raw pad Λ,
      let b := w₀.parameter
      let c := w.parameter
      b.parentAt = j ∘ c.parentAt ∧ b.retainedMass = c.retainedMass ∧
      b.inheritedCenters = c.center Y s ∧
      b.inheritedScales = (fun n => s (c.parentAt n) * c.inheritedScales n) ∧
      b.center (fun _ => 0) (fun _ => 1) = c.center Y s ∧
      b.scale (fun _ => 1) = c.scale s := by
  let c := w.parameter
  let Z : ℕ → E4 := fun _ => 0
  let one : ℕ → ℝ := fun _ => 1
  let b : B2895NativeRetainedChildParameters :=
    ⟨j ∘ c.observed,rad ∘ c.observed,c.childSubsequence,c.center Y s,
      fun n => s (c.parentAt n) * c.inheritedScales n,c.retainedMass⟩
  have hc : b.center Z one = c.center Y s := by
    funext n
    change 0 + (1 : ℝ) • c.center Y s n = _
    simp
  have hsc : b.scale one = c.scale s := by
    funext n
    change 1 * (8 * (s (c.parentAt n) * c.inheritedScales n)) =
      s (c.parentAt n) * (8 * c.inheritedScales n)
    ring
  have hchart (n : ℕ) : b.chart Z one n = c.chart Y s n := by
    unfold B2895NativeRetainedChildParameters.chart
    rw [hc,hsc]
  have hchart' (n : ℕ) : b.parentChart n = c.chart Y s n := by
    rw [← hchart n]
    funext z
    change _ = (0:E4) + (1:ℝ) • b.inheritedCenters n + (1 * (8 * b.inheritedScales n)) • z
    simp [B2895NativeRetainedChildParameters.parentChart]
  have hden (n : ℕ) : b.density Z one id raw n = c.density Y s j raw n := by
    funext z
    unfold B2895NativeRetainedChildParameters.density
    rw [hsc,hchart]
    <;> rfl
  have hsub (n : ℕ) (S : Set E4) (hs' : c.parentChart n '' S ⊆ interior K) :
      b.parentChart n '' S ⊆ interior W := by
    rw [hchart',show c.chart Y s n =
        (fun x : E4 => Y (c.parentAt n) + s (c.parentAt n) • x) ∘ c.parentChart n
        from (w.exact_scale_chart n).2.2.2,Set.image_comp]
    exact (Set.image_mono (hs'.trans interior_subset)).trans
      ((hb _).2.2.trans (hb _).2.1)
  have hs' (n : ℕ) : 0 < b.inheritedScales n :=
    mul_pos (hs _) (w.exact_scale_chart n).1
  have ht : Tendsto b.inheritedScales atTop (𝓝 0) := by
    have hz := w.scale_limit
    have h8 : b.inheritedScales = fun n => c.scale s n / 8 := by
      funext n
      change s (c.parentAt n) * c.inheritedScales n =
        s (c.parentAt n) * (8 * c.inheritedScales n) / 8
      ring
    rw [h8]
    simpa using hz.div_const 8
  refine ⟨⟨b,hj.comp w.observed_strict,w.child_strict,w.physical_strict,
    hr.comp w.observed_strict.tendsto_atTop,?_,w.positive_mass,w.center_limit,ht,?_,?_,?_,
    hl.comp (w.observed_strict.comp w.child_strict).tendsto_atTop,?_,?_⟩,
    rfl,rfl,rfl,rfl,hc,hsc⟩
  · intro n
    let a := c.observed n
    let B := Metric.closedBall x₀ (rad a)
    let I := Metric.closedBall p (c.observedRadius n)
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hbw : B ⊆ W := (hb a).2.1.trans interior_subset
    have hz : (fun z : E4 => (0:E4) + (1:ℝ) • z) '' B = B := by simp
    have hm : (pad (j a) : Measure E4) B = (phys (j a) : Measure E4) B := by
      rw [hW,Measure.restrict_apply hB,Set.inter_eq_self_of_subset_left hbw]
    have hi : I ⊆ K := (w.observed_ball n).2.1.trans interior_subset
    have hp := (readWindow (phys (j a)) (P a) K (Y a) (s a) (hs a) (hP a)
      I Metric.isClosed_closedBall.measurableSet hi).2
    change 0 < rad a ∧ B ⊆ interior W ∧
      (fun z : E4 => (0:E4) + (1:ℝ) • z) '' B ⊆ U ∧
      (pad (j a) : Measure E4) B = ENNReal.ofReal
        (∫ x in (fun z : E4 => (0:E4) + (1:ℝ) • z) '' B, raw (j a) x) ∧
      ENNReal.ofReal (δ/2) ≤ (pad (j a) : Measure E4) B
    rw [hz,hm]
    refine ⟨(hb a).1,(hb a).2.1,hbw.trans hw,hRaw _ B hB (hbw.trans hw),?_⟩
    exact (w.observed_ball n).2.2.2.2.trans
      (hp.le.trans (measure_mono ((Set.image_mono hi).trans (hb a).2.2)))
  · change Tendsto (b.center Z one) atTop _
    rw [hc]
    exact w.center_limit
  · change Tendsto (b.scale one) atTop _
    rw [hsc]
    exact w.scale_limit
  · intro n
    refine ⟨hs' n,?_,?_,?_⟩
    · exact show 0 < (1:ℝ) * (8 * b.inheritedScales n) from
        mul_pos one_pos (mul_pos (by norm_num) (hs' n))
    · change (1:ℝ) * (8 * b.inheritedScales n) / 1 = _
      simp
    · change b.chart Z one n = (fun z : E4 => (0:E4) + (1:ℝ) • z) ∘ b.parentChart n
      rw [hchart, hchart']
      funext z; simp
  · intro n
    obtain ⟨ha,hu,hI,hInt,hM,hM',hN⟩ := w.original_protected_read n
    refine ⟨hsub n _ ha,?_,?_,?_,?_,?_,?_⟩
    · rw [hchart]; exact hu
    · rw [hchart,hc]
      simpa only [one,one_mul] using hI
    · rw [hden]; exact hInt
    · rw [hden]; exact hM
    · rw [hchart]; exact hM'
    · rw [hden]; exact hN
  · intro K' hK'
    filter_upwards [w.exact_compact_ball_energy K' hK'] with n h
    intro z hz t ht ht'
    obtain ⟨ha,hu,he,he'⟩ := h z hz t ht ht'
    refine ⟨hsub n _ ha,?_,?_,?_⟩
    · rw [hchart]; exact hu
    · rw [hchart,hden]; exact he
    · rw [hchart]; exact he'

/-- The same charge, not a new blow-up. Keep the original absolute row, glued
field, inversion periods and all protected-test limits. Only the containing
balls have changed. Tuple unpacking follows the B2976 annular consumer. -/
private theorem transportQuantum
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V} {X : Submodule ℝ (Jet 2)}
    {δ E Q C₃ C₆ Csec M E₀ : ℝ} {U K W : Set E4} {g : MetricField}
    {A : ℕ → Fin 4 → E4 → V} {J : ℕ → Fin 4 → Fin 4 → E4 → V}
    {e raw : ℕ → E4 → ℝ} {source j : ℕ → ℕ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {P pad : ℕ → FiniteMeasure E4} {Lpad Λ : FiniteMeasure E4} {p x₀ : E4}
    {margin δp : ℝ} (d : ℝ) {c b₀ : B2895NativeRetainedChildParameters}
    {t : ℕ → ℕ} {ν : Measure E4} {k : ℤ}
    (w : B2895NativeRetainedChildRead x₀ p K U δp j Y s raw P Lpad)
    (hc : w.parameter = c)
    (hw₀ : B2895NativeRetainedChildRead x₀ x₀ W U δp id
      (fun _ => 0) (fun _ => 1) raw pad Λ)
    (hb₀ : hw₀.parameter = b₀)
    (hrow : b₀.parentAt = j ∘ c.parentAt) (hmass : b₀.retainedMass = c.retainedMass)
    (hy : b₀.center (fun _ => 0) (fun _ => 1) = c.center Y s)
    (hscale : b₀.scale (fun _ => 1) = c.scale s)
    (hm : 0 < margin) (hK : Metric.closedBall p margin ⊆ K)
    (hsub : ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
      (fun z : E4 => Y n + s n • z) '' K ⊆ Metric.closedBall x₀ a ∧
      (P n : Measure E4) Set.univ ≤ (pad (j n) : Measure E4) (Metric.closedBall x₀ a))
    (hcharge : (Lpad : Measure E4) {p} ≤ (Λ : Measure E4) {x₀})
    (hq : RetainedQuantumOf b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
      P Lpad p margin c t ν k) :
    RetainedQuantumOf b X δ E Q C₃ C₆ Csec M E₀ U g A J e source id
      (fun _ => 0) (fun _ => 1) pad Λ x₀ d b₀ t ν k := by
  classical
  subst c
  subst b₀
  let c := w.parameter
  let b₀ := hw₀.parameter
  have hphys : hw₀.parameter.physicalRow id = w.parameter.physicalRow j := hrow
  have hchart (n : ℕ) : b₀.parentChart n =
      (fun z : E4 => Y (c.parentAt n) + s (c.parentAt n) • z) ∘ c.parentChart n := by
    have h₁ : b₀.parentChart n = b₀.chart (fun _ => 0) (fun _ => 1) n := by
      rw [(hw₀.exact_scale_chart n).2.2.2]
      funext z
      simp [b₀]
    rw [h₁,← (w.exact_scale_chart n).2.2.2]
    unfold B2895NativeRetainedChildParameters.chart
    rw [hy,hscale]
  unfold RetainedQuantumOf
  rw [hphys, hy, hscale, hmass]
  obtain ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,hTests⟩ := hq
  refine ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hw₀.exact_same_pad_limit.comp hseq.tendsto_atTop,?_⟩
  let seq := fun n => t (r (q (a n))) + C.sup d₀.N
  have hmono : StrictMono (c.parentAt ∘ seq) := (w.observed_strict.comp w.child_strict).comp hseq
  intro I
  refine ⟨(hTests I).1,(hTests I).2.1.trans hcharge,?_⟩
  intro a₀ ha₀ _
  filter_upwards [(hTests I).2.2 margin hm le_rfl,
    hmono.tendsto_atTop.eventually (hsub a₀ ha₀)] with n hn hsubn
  constructor
  · rw [hchart,Set.image_comp]
    exact (Set.image_mono (hn.1.trans hK)).trans hsubn.1
  · rw [hrow]
    exact hn.2.trans ((measure_mono (Set.subset_univ _)).trans hsubn.2)

private theorem physicalClockOfChild
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V} {X : Submodule ℝ (Jet 2)}
    {δ E Q C₃ C₆ Csec M E₀ : ℝ} {U K W : Set E4} {g : MetricField}
    {A : ℕ → Fin 4 → E4 → V} {J : ℕ → Fin 4 → Fin 4 → E4 → V}
    {e raw : ℕ → E4 → ℝ} {source j : ℕ → ℕ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {P : ℕ → FiniteMeasure E4} {Lpad : FiniteMeasure E4} {p x₀ : E4}
    {margin δp : ℝ} {ν : Measure E4} {k : ℤ}
    (w : B2895NativeRetainedChildRead x₀ p K U δp j Y s raw P Lpad)
    (phys pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (d : ℝ) (hd : 0 < d) (hdW : Metric.closedBall x₀ d ⊆ interior W)
    (hU : IsOpen U) (hw : W ⊆ U) (hK' : IsCompact K)
    (hm : 0 < margin) (hK : Metric.closedBall p margin ⊆ K)
    (rad : ℕ → ℝ) (hj : StrictMono j) (hs : ∀ n, 0 < s n)
    (hr : Tendsto rad atTop (𝓝 0))
    (hb : ∀ n, 0 < rad n ∧ Metric.closedBall x₀ (rad n) ⊆ interior W ∧
      (fun x : E4 => Y n + s n • x) '' K ⊆ Metric.closedBall x₀ (rad n))
    (hP : ∀ n, (P n : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n))
        (phys (j n) : Measure E4)).restrict K)
    (hW : ∀ n, (pad n : Measure E4) = (phys n : Measure E4).restrict W)
    (hRaw : ∀ n B, MeasurableSet B → B ⊆ U →
      (phys n : Measure E4) B = ENNReal.ofReal (∫ x in B, raw n x))
    (hPhys : ∀ n, (phys n : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (e (source n) x)))
    (hnn : ∀ n x, x ∈ U → 0 ≤ raw n x)
    (hl : Tendsto (pad ∘ j) atTop (𝓝 Λ)) (hpl : Tendsto P atTop (𝓝 Lpad))
    (hat : 0 < (Lpad : Measure E4) {p})
    (hq : RetainedQuantumOf b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
      P Lpad p margin w.parameter id ν k)
    (hk : k < 0) (hpay : jointCharge k = (ν Set.univ).toReal)
    (hf : 4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal)
    (hall : ν Set.univ ≤ (Lpad : Measure E4) {p}) :
    ∃ (b₀ : B2895NativeRetainedChildParameters) (seq β : ℕ → ℕ),
      StrictMono β ∧ synchronousPhysicalRead source id e raw (fun _ => 0) (fun _ => 1)
        x₀ U W pad Λ x₀ (j ∘ β) b₀ seq ν k ∧
      Tendsto (fun n => (s (β n))⁻¹ • (b₀.inheritedCenters (seq n) - Y (β n))) atTop (𝓝 p) ∧
      Tendsto (fun n => 8 * b₀.inheritedScales (seq n) / s (β n)) atTop (𝓝 0) := by
  classical
  have hsub (a : ℝ) (ha : 0 < a) : ∀ᶠ n in atTop,
      (fun z : E4 => Y n + s n • z) '' K ⊆ Metric.closedBall x₀ a ∧
      (P n : Measure E4) Set.univ ≤ (pad (j n) : Measure E4) (Metric.closedBall x₀ a) := by
    filter_upwards [hr.eventually (gt_mem_nhds ha)] with n hn
    have hsmall : Metric.closedBall x₀ (rad n) ⊆ Metric.closedBall x₀ a :=
      Metric.closedBall_subset_closedBall (le_of_lt hn)
    have hB := (hb n).2.2
    refine ⟨hB.trans hsmall,?_⟩
    have hmass : (P n : Measure E4) Set.univ = (P n : Measure E4) K := by
      rw [hP n,Measure.restrict_apply MeasurableSet.univ,
        Measure.restrict_apply hK'.isClosed.measurableSet,Set.univ_inter,Set.inter_self]
    rw [hmass,(readWindow (phys (j n)) (P n) K (Y n) (s n) (hs n) (hP n)
      K hK'.isClosed.measurableSet Set.Subset.rfl).2,hW,Measure.restrict_apply
        Metric.isClosed_closedBall.measurableSet]
    exact measure_mono (Set.subset_inter (hB.trans hsmall)
      (hB.trans ((hb n).2.1.trans interior_subset)))
  have htot : Tendsto (fun n => (P n : Measure E4) Set.univ) atTop
      (𝓝 ((Lpad : Measure E4) Set.univ)) := by
    simp only [← FiniteMeasure.ennreal_mass]
    exact (ENNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto _).comp hpl)
  have hcharge : (Lpad : Measure E4) {p} ≤ (Λ : Measure E4) {x₀} :=
    (measure_mono (Set.subset_univ _)).trans (late_tests_are_charged_to_the_singleton
      (pad ∘ j) Λ x₀ d _ _ hd hl htot (fun a ha _ => (hsub a ha).mono (fun _ h => h.2)))
  obtain ⟨w₀,hrow,hmass,hc,hsc,hy,hscale⟩ :=
    registerInPhysicalBall w phys pad Λ rad hj hs hr hw hb hP hW hRaw hl
  have hq₀ := transportQuantum d w rfl w₀ rfl hrow hmass hy hscale hm hK hsub hcharge hq
  let Z : ℕ → E4 := fun _ => 0
  let one : ℕ → ℝ := fun _ => 1
  let μ : ℕ → Measure E4 := fun n => (phys n : Measure E4)
  have hp₀ (n : ℕ) : (pad n : Measure E4) =
      (Measure.map (actualLargeWeakLogInverseDilation (Z n) (one n)) (μ n)).restrict W :=
    (hW n).trans (zeroRead _ _)
  have hread : ∀ᶠ n in atTop, (fun z : E4 => Z n + one n • z) '' W ⊆ U ∧
      ∀ B : Set E4, MeasurableSet B → B ⊆ W →
        (pad n : Measure E4) B = ENNReal.ofReal
         (∫ x in (fun z : E4 => Z n + one n • z) '' B, raw (id n) x) := by
    refine Eventually.of_forall fun n => ⟨by simpa [Z,one] using hw,?_⟩
    intro B hB hBW
    rw [hW,Measure.restrict_apply hB,Set.inter_eq_self_of_subset_left hBW]
    simpa [Z,one] using hRaw n B hB (hBW.trans hw)
  have hdom := hall.trans hcharge
  have hAnn := (the_retained_measure_reads_its_annulus_on_the_exact_same_sequence
    x₀ W δp raw μ w₀ rfl (fun _ => one_pos) hU hd hdW (hat.trans_le hcharge)
    hPhys hp₀ hnn hread hq₀ hpay hdom).2
  obtain ⟨seq,hJoint,_⟩ := the_retained_annular_witness_supplies_its_exact_clock
    x₀ W δp raw μ w₀ rfl (fun _ => one_pos) hd hdW hPhys hp₀ strictMono_id hk hpay hf hdom hAnn
  let β := w.parameter.parentAt ∘ seq
  have hstrict : StrictMono seq := hJoint.1
  refine ⟨w₀.parameter,seq,β,(w.observed_strict.comp w.child_strict).comp hstrict,
    ⟨seq,id,hJoint,strictMono_id,rfl,?_⟩,?_,?_⟩
  · rw [hrow]
    rfl
  · refine (w.parent_center_limit.comp hstrict.tendsto_atTop).congr ?_
    intro n
    rw [hc]
    change w.parameter.inheritedCenters (seq n) = (s (β n))⁻¹ •
      (Y (β n) + s (β n) • w.parameter.inheritedCenters (seq n) - Y (β n))
    rw [add_sub_cancel_left,inv_smul_smul₀ (hs _).ne']
  · have h' := w.parent_scale_limit.comp hstrict.tendsto_atTop
    have h8 : Tendsto (fun n => 8 * w.parameter.inheritedScales (seq n)) atTop (𝓝 0) := by
      simpa using h'.const_mul 8
    refine h8.congr ?_
    intro n
    rw [hsc]
    change _ = 8 * (s (β n) * w.parameter.inheritedScales (seq n)) / s (β n)
    field_simp [(hs _).ne']

private theorem compareFixedSlot
    (b c : B2895NativeRetainedChildParameters) (l i : ℕ → ℕ)
    (Y : ℕ → E4) (s : ℕ → ℝ) (p : E4) (z k : ℤ) (D C : ℝ)
    (hs : ∀ m, 0 < s m)
    (hb : ∀ m, 0 < b.inheritedScales (l m)) (hc : ∀ m, 0 < c.inheritedScales (i m))
    (hlink : ∀ m, centreRate b c l i m ≤ D ∧ linkedAt b c l i z k D C m)
    (hplace : Tendsto (fun m => (s m)⁻¹ • (b.inheritedCenters (l m) - Y m)) atTop (𝓝 p))
    (hscale : Tendsto (fun m => 8 * b.inheritedScales (l m) / s m) atTop (𝓝 0)) :
    Tendsto (fun m => (s m)⁻¹ • (c.inheritedCenters (i m) - Y m)) atTop (𝓝 p) ∧
    Tendsto (fun m => 8 * c.inheritedScales (i m) / s m) atTop (𝓝 0) := by
  let B := fun m => b.inheritedScales (l m)
  let A := fun m => c.inheritedScales (i m)
  have ha : Tendsto (fun m => 8 * A m / s m) atTop (𝓝 0) := by
    have hhi : Tendsto (fun m => C * (8 * B m / s m)) atTop (𝓝 0) := by
      simpa using hscale.const_mul C
    refine squeeze_zero (fun m => div_nonneg (mul_nonneg (by norm_num) (hc m).le) (hs m).le)
      (fun m => ?_) hhi
    calc
      _ ≤ (8 * (C * B m)) / s m :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlink m).2.2.2.1 (by norm_num)) (hs m).le
      _ = _ := by ring
  refine ⟨?_,ha⟩
  let u := fun m => (s m)⁻¹ • (b.inheritedCenters (l m) - Y m)
  let v := fun m => (s m)⁻¹ • (c.inheritedCenters (i m) - Y m)
  have hhi : Tendsto (fun m => D / 8 * (8 * B m / s m + 8 * A m / s m)) atTop (𝓝 0) := by
    simpa using (hscale.add ha).const_mul (D / 8)
  have hdiff : Tendsto (fun m => u m - v m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hhi
    dsimp only [u,v]
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (hs m).le),← dist_eq_norm]
    have he := (div_le_iff₀ (add_pos (hb m) (hc m))).mp (hlink m).1
    calc
      _ ≤ (s m)⁻¹ * (D * (B m + A m)) :=
        mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (hs m).le)
      _ = _ := by ring
  have h := hplace.sub hdiff
  rw [sub_zero] at h
  exact h.congr fun m => sub_sub_cancel (u m) (v m)

private theorem separatedLimit
    (C Y : ℕ → E4) (s a : ℕ → ℝ) (p : E4) (u : ℕ → ℕ)
    (hp : p ≠ 0) (hs : ∀ m, 0 < s m) (hu : StrictMono u)
    (hplace : Tendsto ((fun m => (s m)⁻¹ • (C m - Y m)) ∘ u) atTop (𝓝 p))
    (hscale : Tendsto (a ∘ u) atTop (𝓝 0))
    (hsep : Tendsto (fun m => dist (C m) (Y m) / s m) atTop (𝓝 0) ∨
      (∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d ≤ a m) ∨
      Tendsto (fun m => dist (C m) (Y m) / s m) atTop atTop) : False := by
  have hr : Tendsto (fun m => dist (C (u m)) (Y (u m)) / s (u m)) atTop (𝓝 ‖p‖) := by
    refine hplace.norm.congr fun m => ?_
    simp only [Function.comp_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hs _).le),
      dist_eq_norm,div_eq_mul_inv,mul_comm]
  rcases hsep with h | ⟨d,hd,h⟩ | h
  · exact (norm_ne_zero_iff.mpr hp) (tendsto_nhds_unique hr (h.comp hu.tendsto_atTop))
  · obtain ⟨m,h₁,h₂⟩ := ((hscale.eventually (gt_mem_nhds hd)).and
      (hu.tendsto_atTop.eventually h)).exists
    exact (not_lt_of_ge h₂) h₁
  · obtain ⟨m,h₁,h₂⟩ := ((hr.eventually (gt_mem_nhds (lt_add_one ‖p‖))).and
      ((h.comp hu.tendsto_atTop).eventually (eventually_ge_atTop (‖p‖ + 1)))).exists
    exact (not_lt_of_ge h₂) h₁

/-- The maximum is chosen before the annulus, including all subsequent shifts.
The three edge tests mention only positions and lengths of old roster entries. -/
theorem every_actual_moving_annular_atom_is_paid_by_the_fixed_maximal_roster_on_a_subsequence :
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (x₀ : E4) (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M E₀ R : ℝ) (source : ℕ → ℕ) (phys : ℕ → FiniteMeasure E4),
    let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let W := Metric.closedBall x₀ R
    let pad : ℕ → FiniteMeasure E4 := fun n => ⟨(phys n : Measure E4).restrict W, inferInstance⟩
    IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    g x₀ = 1 → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
    0 ≤ E₀ → (∀ n, (∫ x in K₀, raw n x) ≤ E₀) →
    0 < R → W ⊆ U →
    (∀ n, (phys n : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (e (source n) x))) →
    ∃ (clock a : ℕ → ℕ) (Λ : FiniteMeasure E4) (n : ℕ)
      (c : ℕ → B2895NativeRetainedChildParameters) (i : ℕ → ℕ → ℕ)
      (ν : ℕ → Measure E4) (k : ℕ → ℤ),
      let h := clock ∘ a
      let Δ := ((Λ : Measure E4) {x₀}).toReal - ∑ r ∈ Finset.range n, jointCharge (k r)
      StrictMono clock ∧ Tendsto (pad ∘ clock) atTop (𝓝 Λ) ∧
      maximalPhysicalRoster source id e raw (fun _ => 0) (fun _ => 1)
        x₀ U W pad Λ x₀ clock a n c i ν k ∧
      0 ≤ Δ ∧ physicalRosterLaw id (fun _ => 0) (fun _ => 1) raw pad W U x₀ h n c i Δ ∧
      ∀ (τ : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (K : Set E4)
        (P : ℕ → FiniteMeasure E4) (L : FiniteMeasure E4),
        let distRatio := fun r m => dist ((c r).inheritedCenters (i r (τ m))) (Y m) / s m
        let scaleRatio := fun r m => 8 * (c r).inheritedScales (i r (τ m)) / s m
        let place := fun r m => (s m)⁻¹ • ((c r).inheritedCenters (i r (τ m)) - Y m)
        StrictMono τ → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
        (∀ j, 0 < s j) → IsCompact K →
        (∀ j, (P j : Measure E4) =
          (Measure.map (actualLargeWeakLogInverseDilation (Y j) (s j))
            (phys (h (τ j)) : Measure E4)).restrict K) →
        Tendsto P atTop (𝓝 L) →
        (∀ p ∈ interior K, 0 < (L : Measure E4) {p} →
          ∃ (r : ℕ) (b : B2895NativeRetainedChildParameters) (l β u : ℕ → ℕ)
            (μ : Measure E4) (z : ℤ) (D C : ℝ),
            let t := τ ∘ β
            r < n ∧ StrictMono β ∧ StrictMono u ∧ 0 < D ∧ 1 ≤ C ∧
            synchronousPhysicalRead source id e raw (fun _ => 0) (fun _ => 1)
              x₀ U W pad Λ x₀ (h ∘ t) b l μ z ∧
            (∀ j, centreRate b (c r) l (i r ∘ t) (u j) ≤ D ∧
              linkedAt b (c r) l (i r ∘ t) z (k r) D C (u j)) ∧
            z = k r ∧ z < 0 ∧ jointCharge z = (μ Set.univ).toReal ∧
            4 * Real.pi ^ 2 ≤ jointCharge z ∧ μ Set.univ ≤ (L : Measure E4) {p} ∧
            Tendsto (place r ∘ β ∘ u) atTop (𝓝 p) ∧
            Tendsto (scaleRatio r ∘ β ∘ u) atTop (𝓝 0)) ∧
        ((∀ r < n, Tendsto (distRatio r) atTop (𝓝 0) ∨
          (∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d ≤ scaleRatio r m) ∨
          Tendsto (distRatio r) atTop atTop) →
          ∀ p ∈ interior K, p ≠ 0 → (L : Measure E4) {p} = 0) := by
  classical
  intro m basis x₀ K₀ O U θ g A J M E₀ R source phys raw e W pad
    hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
    hE₀ hbudget hR hW hphys
  obtain ⟨hi,heq,hnn,hcap⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J source hK₀ hU (hUO.trans hOK) hθ hθK hθU hgc hgp hweak hA
  have hCut (n : ℕ) : (∫ x, e (source n) x) ≤ E₀ := (hcap n).trans (hbudget n)
  have hnn' (n : ℕ) (x : E4) (hx : x ∈ U) : 0 ≤ raw n x :=
    (hnn n x).trans_eq (heq n hx)
  have hRaw (n : ℕ) (B : Set E4) (hb : MeasurableSet B) (hu : B ⊆ U) :
      (phys n : Measure E4) B = ENNReal.ofReal (∫ x in B, raw n x) :=
    cutoffPortion _ _ _ _ (hphys n) (hi n).1 (hnn n) (heq n) B hb hu
  have hCap (n : ℕ) : (pad n : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ := by
    refine (Measure.restrict_apply_le _ _).trans ?_
    have hId := cutoffPortion (e (source n)) _ Set.univ _ (hphys n) (hi n).1 (hnn n)
      (fun _ _ => rfl) Set.univ MeasurableSet.univ Set.Subset.rfl
    rw [hId,setIntegral_univ]
    exact ENNReal.ofReal_le_ofReal (hCut n)
  have hWc : IsCompact W := isCompact_closedBall _ _
  have hSup (n : ℕ) : (pad n : Measure E4) Wᶜ = 0 := by
    change ((phys n : Measure E4).restrict W) Wᶜ = 0
    rw [Measure.restrict_apply hWc.isClosed.measurableSet.compl]
    simp
  obtain ⟨clock,Λ,hclock,hlim⟩ := oldClock W hWc pad E₀ hCap hSup
  let Z : ℕ → E4 := fun _ => 0
  let one : ℕ → ℝ := fun _ => 1
  have hread : ∀ᶠ m in atTop, (fun x : E4 => Z (clock m) + one (clock m) • x) '' W ⊆ U ∧
      ∀ B : Set E4, MeasurableSet B → B ⊆ W →
        (pad (clock m) : Measure E4) B = ENNReal.ofReal
          (∫ x in (fun z : E4 => Z (clock m) + one (clock m) • z) '' B, raw (clock m) x) := by
    refine Eventually.of_forall fun n => ⟨by simpa [Z,one] using hW,?_⟩
    intro B hb hw
    change ((phys (clock n) : Measure E4).restrict W) B = _
    rw [Measure.restrict_apply hb,Set.inter_eq_self_of_subset_left hw]
    simpa [Z,one] using hRaw (clock n) B hb (hw.trans hW)
  obtain ⟨a,n,c,i,ν,k,hmax,hΔ,hlaw⟩ :=
    a_maximal_retained_family_realizes_the_actual_joint_residual source id e raw Z one
      x₀ U W pad Λ x₀ clock R hclock hlim hR Set.Subset.rfl hU hnn' hread
  refine ⟨clock,a,Λ,n,c,i,ν,k,hclock,hlim,hmax,hΔ,hlaw,?_⟩
  let h := clock ∘ a
  have hh := hclock.comp hmax.1
  have hΛ : Tendsto (pad ∘ h) atTop (𝓝 Λ) := hlim.comp hmax.1.tendsto_atTop
  have hd : 0 < R/2 := half_pos hR
  have hdW : Metric.closedBall x₀ (R/2) ⊆ interior W :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  intro τ Y s K P L distRatio scaleRatio place hτ hY hs hsP hK hP hL
  have capture : (∀ p ∈ interior K, 0 < (L : Measure E4) {p} →
          ∃ (r : ℕ) (b : B2895NativeRetainedChildParameters) (l β u : ℕ → ℕ)
            (μ : Measure E4) (z : ℤ) (D C : ℝ),
            let t := τ ∘ β
            r < n ∧ StrictMono β ∧ StrictMono u ∧ 0 < D ∧ 1 ≤ C ∧
            synchronousPhysicalRead source id e raw (fun _ => 0) (fun _ => 1)
              x₀ U W pad Λ x₀ (h ∘ t) b l μ z ∧
            (∀ j, centreRate b (c r) l (i r ∘ t) (u j) ≤ D ∧
              linkedAt b (c r) l (i r ∘ t) z (k r) D C (u j)) ∧
            z = k r ∧ z < 0 ∧ jointCharge z = (μ Set.univ).toReal ∧
            4 * Real.pi ^ 2 ≤ jointCharge z ∧ μ Set.univ ≤ (L : Measure E4) {p} ∧
            Tendsto (place r ∘ β ∘ u) atTop (𝓝 p) ∧
            Tendsto (scaleRatio r ∘ β ∘ u) atTop (𝓝 0)) := by
    intro p hp hat
    obtain ⟨d₀,hd₀,hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hD : Metric.closedBall p (d₀/2) ⊆ interior K :=
      (Metric.closedBall_subset_ball (half_lt_self hd₀)).trans hb
    obtain ⟨T,hT⟩ := hK.isBounded.subset_closedBall (0:E4)
    let rad := fun n => dist (Y n) x₀ + s n * (|T| + 1)
    have hr : Tendsto rad atTop (𝓝 0) := by
      simpa [rad] using (hY.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => x₀)
        atTop (𝓝 x₀))).add (hs.mul_const (|T| + 1))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hR))
    let u₀ := fun n : ℕ => n + N
    have hu₀ : StrictMono u₀ := fun _ _ ht => Nat.add_lt_add_right ht N
    let j := h ∘ τ ∘ u₀
    let Y' := Y ∘ u₀
    let s' := s ∘ u₀
    let P' := P ∘ u₀
    let μ' : ℕ → Measure E4 := fun n => phys (j n)
    have hj : StrictMono j := hh.comp (hτ.comp hu₀)
    have hs' (m : ℕ) : 0 < s' m := hsP _
    have hr' (m : ℕ) : 0 < rad (u₀ m) ∧ Metric.closedBall x₀ (rad (u₀ m)) ⊆ interior W ∧
        (fun z : E4 => Y' m + s' m • z) '' K ⊆ Metric.closedBall x₀ (rad (u₀ m)) := by
      refine ⟨add_pos_of_nonneg_of_pos dist_nonneg (mul_pos (hsP _) (by positivity)),
        (Metric.closedBall_subset_ball (hN _ (Nat.le_add_left N m))).trans
          (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball),?_⟩
      rintro _ ⟨z,hz,rfl⟩
      have hz' : ‖z‖ ≤ |T| + 1 := by
        have hzt := Metric.mem_closedBall.mp (hT hz)
        rw [dist_zero_right] at hzt
        linarith only [hzt,le_abs_self T]
      apply Metric.mem_closedBall.mpr
      calc
        _ ≤ dist (Y' m + s' m • z) (Y' m) + dist (Y' m) x₀ := dist_triangle _ _ _
        _ = s' m * ‖z‖ + dist (Y' m) x₀ := by
          rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hs' m).le]
        _ ≤ rad (u₀ m) := by
          rw [add_comm]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (hs' m).le)
    have hp' (m : ℕ) : (P' m : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y' m) (s' m)) (μ' m)).restrict K :=
      hP (u₀ m)
    have hRead : ∀ᶠ m in atTop, (fun x : E4 => Y' m + s' m • x) '' K ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ K →
          (P' m : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun z : E4 => Y' m + s' m • z) '' B, raw (j m) x) := by
      refine Eventually.of_forall fun m => ?_
      have hin := (hr' m).2.2.trans ((hr' m).2.1.trans (interior_subset.trans hW))
      refine ⟨hin,?_⟩
      intro B hm hsub
      obtain ⟨h₁,h₂⟩ := readWindow (μ' m) (P' m) K (Y' m) (s' m) (hs' m) (hp' m) B hm hsub
      exact h₂.trans (hRaw _ _ h₁ ((Set.image_mono hsub).trans hin))
    have hl' : Tendsto P' atTop (𝓝 L) := hL.comp hu₀.tendsto_atTop
    obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,_,_,_,_,_,_,_,_,_,_,hatom⟩ :=
      every_actual_positive_interior_atom_pays_for_its_retained_quantized_descendant m basis
    obtain ⟨_,_,_,_,w,_,_,_,_,_,_,hq⟩ :=
      hatom x₀ p K₀ O U K θ g A J M E₀ (d₀/2) source j Y' s' μ' P' L
        hK₀ hO hU hUO hOK hx₀ hθ hθK hθU hg₀ hgm hgc hgs hgp hweak hA hM hforce
        hK (half_pos hd₀) hD hE₀ hCut hj (hY.comp hu₀.tendsto_atTop)
        (hs.comp hu₀.tendsto_atTop) hs' hat hl' (fun m => hphys (j m)) hp' hRead
    obtain ⟨μ,z,hqz,hz,hpay,hfloor,hdom,_⟩ := hq id strictMono_id
    obtain ⟨b,l,β₀,hβ₀,hread₀,hplace,hscale⟩ :=
      physicalClockOfChild w phys pad Λ (R/2) hd hdW hU hW hK (half_pos hd₀)
        (hD.trans interior_subset) (rad ∘ u₀) hj hs' (hr.comp hu₀.tendsto_atTop) hr'
        hp' (fun _ => rfl) hRaw hphys hnn' (hΛ.comp (hτ.comp hu₀).tendsto_atTop)
        hl' hat hqz hz hpay hfloor hdom
    let β := u₀ ∘ β₀
    let t := τ ∘ β
    have hβ := hu₀.comp hβ₀
    have ht := hτ.comp hβ
    obtain ⟨hSlots,hHit⟩ := hmax.2.2.2.2.2 t ht
    obtain ⟨D,C,hD',hC,hhit⟩ := hHit b l μ z hread₀
    let color := fun m (r : Fin n) =>
      centreRate b (c r.val) l (i r.val ∘ t) m ≤ D ∧
      linkedAt b (c r.val) l (i r.val ∘ t) z (k r.val) D (C r.val) m
    have hc : ∀ᶠ m in atTop, ∃ r, color m r := by
      filter_upwards [hhit] with m hm
      obtain ⟨r,⟨hr,hrate⟩,_⟩ := hm.1
      exact ⟨⟨r,hr⟩,hrate,hm.2 r hr hrate⟩
    obtain ⟨u,r,hu,hcol⟩ := a_finite_family_of_late_tests_has_a_common_color color hc
    have hbs := (read_the_exact_common_parent_clock hread₀).2.2.1
    have hcs := (read_the_exact_common_parent_clock (hSlots r.val r.isLt)).2.2.1
    have hlim' := compareFixedSlot b (c r.val) (l ∘ u) (i r.val ∘ t ∘ u)
      (Y ∘ β ∘ u) (s ∘ β ∘ u) p z (k r.val) D (C r.val) (fun _ => hsP _)
      (fun m => hbs (u m)) (fun m => hcs (u m)) hcol
      (hplace.comp hu.tendsto_atTop) (hscale.comp hu.tendsto_atTop)
    exact ⟨r.val,b,l,β,u,μ,z,D,C r.val,r.isLt,hβ,hu,hD',hC r.val r.isLt,hread₀,
      hcol,(hcol 0).2.1,hz,hpay,hfloor.trans_eq hpay.symm,hdom,hlim'⟩
  refine ⟨capture,?_⟩
  intro hsep p hp hp₀
  by_contra hne
  obtain ⟨r,b,l,β,u,μ,z,D,C,hr,hβ,hu,_,_,_,_,_,_,_,_,_,hplace,hscale⟩ :=
    capture p hp (pos_of_ne_zero hne)
  exact separatedLimit (fun m => (c r).inheritedCenters (i r (τ m))) Y s (scaleRatio r) p
    (β ∘ u) hp₀ hsP (hβ.comp hu) hplace hscale (hsep r hr)

end KnotHolonomy.ProofExecution20261113.OriginalMovingAnnularAtomsAreRecapturedOnTheirMaximalPhysicalClock
