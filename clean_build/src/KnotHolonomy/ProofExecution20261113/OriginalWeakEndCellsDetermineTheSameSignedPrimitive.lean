import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsDetermineTheSameSignedPrimitive

universe u

private theorem cellFinite (l r : ℝ) : IsFiniteMeasure (timeCell l r) := by
  constructor
  rw [timeCell, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

section Vector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem continuousTimesCellIntegrable {l r : ℝ} {ψ : ℝ → ℝ} {f : ℝ → E}
    (hψ : Continuous ψ) (hf : Integrable f (timeCell l r)) :
    Integrable (fun t => ψ t • f t) (timeCell l r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn
    (f := fun t => ‖ψ t‖) hψ.norm.continuousOn).bddAbove
  apply hf.bdd_smul C hψ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  exact hC ⟨t, Ioc_subset_Icc_self ht, rfl⟩

open scoped ContDiff in
/-- The vector field itself is constant off a single null set, even without separability. -/
private theorem constantOnCell {l r : ℝ} {f : ℝ → E}
    (hlr : l < r) (hf : Integrable f (timeCell l r))
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ l = 0 → φ r = 0 →
      (∫ t, deriv φ t • f t ∂(timeCell l r)) = 0) :
    ∃ c : E, f =ᵐ[timeCell l r] fun _ => c := by
  let _ : IsFiniteMeasure (timeCell l r) := cellFinite l r
  let c : E := (r - l)⁻¹ • ∫ t, f t ∂(timeCell l r)
  refine ⟨c, ?_⟩
  have hLength : r - l ≠ 0 := sub_ne_zero.mpr hlr.ne'
  have hc : Integrable (fun _ : ℝ => c) (timeCell l r) := integrable_const _
  have hDiff : Integrable (fun t => f t - c) (timeCell l r) := hf.sub hc
  have hDistribution : ∀ (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ t, ψ t • (f t - c) ∂(timeCell l r)) = 0 := by
    intro ψ hψ _
    let m : ℝ := (∫ t, ψ t ∂(timeCell l r)) / (r - l)
    let g : ℝ → ℝ := fun t => ψ t - m
    let Φ : ℝ → ℝ := fun t => ∫ s in l..t, g s
    have hψc : Continuous ψ := hψ.continuous
    have hg : Continuous g := hψc.sub continuous_const
    have hDer (t : ℝ) : HasDerivAt Φ (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable l t)
        hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hDerEq : deriv Φ = g := funext fun t => (hDer t).deriv
    have hDerCont : Continuous (deriv Φ) := by rw [hDerEq]; exact hg
    have hΦ : ContDiff ℝ 1 Φ :=
      contDiff_one_iff_deriv.mpr ⟨fun t => (hDer t).differentiableAt, hDerCont⟩
    have hΦl : Φ l = 0 := by simp [Φ]
    have hΦr : Φ r = 0 := by
      change (∫ t in l..r, ψ t - m) = 0
      rw [intervalIntegral.integral_sub (hψc.intervalIntegrable l r)
        (continuous_const.intervalIntegrable l r), intervalIntegral.integral_const,
        intervalIntegral.integral_of_le hlr.le]
      change (∫ t, ψ t ∂(timeCell l r)) - (r - l) * m = 0
      dsimp only [m]
      field_simp [hLength]; ring
    have hψf := continuousTimesCellIntegrable hψc hf
    have hmF : Integrable (fun t => m • f t) (timeCell l r) := hf.smul m
    have hψMem : Integrable ψ (timeCell l r) :=
      hψc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hψcMem : Integrable (fun t => ψ t • c) (timeCell l r) := hψMem.smul_const c
    have hTest := hzero Φ hΦ hΦl hΦr
    rw [hDerEq] at hTest
    change (∫ t, (ψ t - m) • f t ∂(timeCell l r)) = 0 at hTest
    simp only [sub_smul, integral_sub hψf hmF, integral_smul] at hTest
    simp only [smul_sub, integral_sub hψf hψcMem, integral_smul_const]
    simpa only [m, c, div_eq_mul_inv, mul_smul] using hTest
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hDiff.locallyIntegrable hDistribution
  exact hae.mono fun _ ht => sub_eq_zero.mp ht

private def cellLeft (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
private def cellRight (n : ℕ) : ℝ := 3 + (n : ℝ)

private theorem leftGt (n : ℕ) : 1 < cellLeft n := by
  unfold cellLeft
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private theorem leftLe (n : ℕ) : cellLeft n ≤ 2 := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hc : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ hden).2 (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  dsimp only [cellLeft]
  linarith

private theorem rightGe (n : ℕ) : 3 ≤ cellRight n := by
  dsimp only [cellRight]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem axialIsCovered {t : ℝ} (ht : 1 < t) :
    ∃ n : ℕ, t ∈ Ioc (cellLeft n) (cellRight n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / (t - 1)) t)
  have hRec : 1 / (t - 1) < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  have hn' : 1 < (n : ℝ) * (t - 1) := (div_lt_iff₀ ht1).mp hRec
  have hrec' : 1 / ((n : ℝ) + 1) < t - 1 := (div_lt_iff₀ hden).2 (by nlinarith)
  have htN : t < (n : ℝ) := (le_max_right _ _).trans_lt hn
  exact ⟨n, by dsimp [cellLeft]; linarith, by dsimp [cellRight]; linarith⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem constantOnAxial {f : ℝ → E}
    (h : ∀ l r : ℝ, 1 < l → l < r → ∃ c : E, f =ᵐ[timeCell l r] fun _ => c) :
    ∃ w : E, f =ᵐ[Axial] fun _ => w := by
  classical
  have hEach (n : ℕ) : ∃ c : E, f =ᵐ[timeCell (cellLeft n) (cellRight n)] fun _ => c := by
    exact h _ _ (leftGt n) ((leftLe n).trans_lt
      ((by norm_num : (2 : ℝ) < 3).trans_le (rightGe n)))
  choose c hc using hEach
  have hRef : timeCell 2 3 ≠ 0 := by
    intro he
    have hd := congrArg (fun μ : Measure ℝ => μ univ) he
    have hvol : timeCell 2 3 univ = 1 := by
      rw [timeCell, Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num
    have hz : (0 : Measure ℝ) univ = 0 := by simp
    rw [hvol, hz] at hd
    exact one_ne_zero hd
  let _ : (ae (timeCell 2 3)).NeBot := ae_neBot.mpr hRef
  have hLe (n : ℕ) : timeCell 2 3 ≤ timeCell (cellLeft n) (cellRight n) := by
    have hs : Ioc (2 : ℝ) 3 ⊆ Ioc (cellLeft n) (cellRight n) := by
      intro t ht
      exact ⟨(leftLe n).trans_lt ht.1, ht.2.trans (rightGe n)⟩
    exact Measure.restrict_mono hs le_rfl
  have hAgree (n : ℕ) : c n = c 0 := by
    have hₙ : f =ᵐ[timeCell 2 3] (fun _ => c n) := ae_mono (hLe n) (hc n)
    have h₀ : f =ᵐ[timeCell 2 3] (fun _ => c 0) := ae_mono (hLe 0) (hc 0)
    obtain ⟨_, he⟩ := (hₙ.symm.trans h₀).exists
    exact he
  have hCell (n : ℕ) :
      ∀ᵐ t ∂Axial, t ∈ Ioc (cellLeft n) (cellRight n) → f t = c 0 := by
    have hs : Ioc (cellLeft n) (cellRight n) ⊆ Ioi (1 : ℝ) := by
      intro t ht
      exact (leftGt n).trans ht.1
    have hRest : Axial.restrict (Ioc (cellLeft n) (cellRight n)) =
        timeCell (cellLeft n) (cellRight n) :=
      Measure.restrict_restrict_of_subset hs
    rw [← ae_restrict_iff' measurableSet_Ioc, hRest]
    exact (hc n).mono fun _ ht => ht.trans (hAgree n)
  have hGlobal : f =ᵐ[Axial] fun _ => c 0 := by
    filter_upwards [ae_all_iff.mpr hCell,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1 : ℝ)))]
      with t hCells ht
    obtain ⟨n, hn⟩ := axialIsCovered ht
    exact hCells n hn
  exact ⟨c 0, hGlobal⟩

/-- Fubini on the triangle with first variable in (l,r] and second in
(1,r].  On the part below l the entire test derivative integrates to zero. -/
private theorem weightedPrimitive {l r : ℝ}
    {V : ℝ → E} (hV : Integrable V (timeCell 1 r))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ t • ∫ s in Ioc 1 t, V s ∂Axial) (timeCell l r) ∧
    (∫ t, ψ t • (∫ s in Ioc 1 t, V s ∂Axial) ∂(timeCell l r)) =
      ∫ s, (∫ t in Ioc (max l s) r, ψ t) • V s ∂(timeCell 1 r) := by
  let _ : IsFiniteMeasure (timeCell l r) := cellFinite l r
  let _ : IsFiniteMeasure (timeCell 1 r) := cellFinite 1 r
  let K (t s : ℝ) : E := if s < t then ψ t • V s else 0
  have hψi : Integrable ψ (timeCell l r) :=
    hψ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hK : Integrable (Function.uncurry K) ((timeCell l r).prod (timeCell 1 r)) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    exact (hψi.smul_prod hV).indicator hset
  have hRow : (fun t => ∫ s, K t s ∂(timeCell 1 r)) =ᵐ[timeCell l r]
      (fun t => ψ t • ∫ s in Ioc 1 t, V s ∂Axial) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have hs : Iio t ∩ Ioc (1 : ℝ) r = Ioo 1 t := by
      ext s
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    have hi : Ioc (1 : ℝ) t ⊆ Ioi 1 := fun _ h => h.1
    change (∫ s, (Iio t).indicator (fun x => ψ t • V x) s ∂(timeCell 1 r)) =
      ψ t • ∫ s in Ioc 1 t, V s ∂Axial
    rw [integral_indicator measurableSet_Iio, timeCell, Measure.restrict_restrict measurableSet_Iio,
      hs, integral_smul, Axial, Measure.restrict_restrict_of_subset hi, integral_Ioc_eq_integral_Ioo]
  refine ⟨hK.integral_prod_left.congr hRow, ?_⟩
  rw [← integral_congr_ae hRow, integral_integral_swap hK]
  apply integral_congr_ae
  filter_upwards with s
  have hs : Ioi s ∩ Ioc l r = Ioc (max l s) r := by
    ext t
    exact ⟨fun h => ⟨max_lt h.2.1 h.1, h.2.2⟩,
      fun h => ⟨(max_lt_iff.mp h.1).2, (max_lt_iff.mp h.1).1, h.2⟩⟩
  change (∫ t, (Ioi s).indicator (fun x => ψ x • V s) t ∂(timeCell l r)) =
    (∫ t in Ioc (max l s) r, ψ t) • V s
  rw [integral_indicator measurableSet_Ioi, timeCell, Measure.restrict_restrict measurableSet_Ioi,
    hs, integral_smul_const]

private theorem primitiveByParts {l r : ℝ} (hl : 1 < l) (hlr : l ≤ r)
    {V : ℝ → E} (hV : Integrable V (timeCell 1 r))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφl : φ l = 0) (hφr : φ r = 0) :
    (∫ t, deriv φ t • (∫ s in Ioc 1 t, V s ∂Axial) ∂(timeCell l r)) =
      -(∫ s, φ s • V s ∂(timeCell l r)) := by
  rw [(weightedPrimitive (l := l) hV hφ.continuous_deriv_one).2]
  have hs : Ioi l ∩ Ioc (1 : ℝ) r = Ioc l r := by
    ext s
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hl.trans h.1,h.2⟩⟩
  have hm : (timeCell 1 r).restrict (Ioi l) = timeCell l r := by
    rw [timeCell, Measure.restrict_restrict measurableSet_Ioi, hs, timeCell]
  rw [← hm, ← integral_indicator measurableSet_Ioi, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs'
  have hder := intervalIntegral.integral_deriv_eq_sub (f := φ)
    (fun t _ => hφ.differentiable one_ne_zero t)
    (hφ.continuous_deriv_one.intervalIntegrable (max l s) r)
  rw [intervalIntegral.integral_of_le (max_le hlr hs'.2), hφr, zero_sub] at hder
  rw [hder]
  by_cases h : l < s
  · rw [max_eq_right h.le, indicator_of_mem (show s ∈ Ioi l from h), neg_smul]
  · rw [max_eq_left (le_of_not_gt h), hφl, neg_zero, zero_smul,
      indicator_of_notMem (show s ∉ Ioi l from h), neg_zero]


end Vector

private theorem sliceIntegrable {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    {l r : ℝ} (hl : 1 ≤ l) (U : AxialSlice μ) :
    Integrable (fun t => U t) (timeCell l r) := by
  let _ : IsFiniteMeasure (timeCell l r) := cellFinite l r
  have hle : timeCell l r ≤ Axial :=
    Measure.restrict_mono (fun _ ht => hl.trans_lt ht.1) le_rfl
  exact ((Lp.memLp U).mono_measure hle).integrable (by norm_num)

private theorem vectorPair {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    {l r : ℝ} (hl : 1 < l) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (U : AxialSlice μ) (b : Lp ℝ 2 μ) :
    inner ℝ b (∫ t, ψ t • U t ∂(timeCell l r)) = pairOnCell l r ψ b U := by
  have hi := continuousTimesCellIntegrable hψ (sliceIntegrable (r := r) hl.le U)
  have he := (innerSL ℝ b).integral_comp_comm hi
  simpa only [pairOnCell, innerSL_apply_apply, real_inner_smul_right,
    real_inner_comm b] using he.symm

private theorem residualConstant {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    {l r σ : ℝ} (hl : 1 < l) (hlr : l < r) {U V : AxialSlice μ}
    (hweak : HasActualWeakTimeOnCell l r σ U V) :
    ∃ c : Lp ℝ 2 μ, (fun t => U t - σ • ∫ s in Ioc 1 t, V s ∂Axial)
      =ᵐ[timeCell l r] fun _ => c := by
  let P := fun t : ℝ => ∫ s in Ioc 1 t, V s ∂Axial
  have hV := sliceIntegrable (r := r) le_rfl V
  have hP : Integrable P (timeCell l r) := by
    simpa only [P, one_smul] using
      (weightedPrimitive (l := l) hV (continuous_const (y := (1 : ℝ)))).1
  have hU := sliceIntegrable (r := r) hl.le U
  refine constantOnCell hlr (hU.sub (hP.smul σ)) ?_
  intro φ hφ hφl hφr
  have hpair : (∫ t, deriv φ t • U t ∂(timeCell l r)) =
      -(σ • ∫ t, φ t • V t ∂(timeCell l r)) := by
    apply ext_inner_left ℝ
    intro b
    rw [inner_neg_right, real_inner_smul_right, vectorPair hl hφ.continuous_deriv_one,
      vectorPair hl hφ.continuous]
    exact neg_eq_iff_eq_neg.mp (hweak φ hφ hφl hφr b).2.2.symm
  have hD := continuousTimesCellIntegrable hφ.continuous_deriv_one hU
  have hDP : Integrable (fun t => deriv φ t • P t) (timeCell l r) :=
    continuousTimesCellIntegrable hφ.continuous_deriv_one hP
  change (∫ t, deriv φ t • (U t - σ • P t) ∂(timeCell l r)) = 0
  simp only [smul_sub, smul_comm (deriv φ _) σ]
  rw [integral_sub hD (show Integrable (fun t => σ • deriv φ t • P t) (timeCell l r)
    from hDP.smul σ), integral_smul, hpair]
  dsimp only [P]
  rw [primitiveByParts hl hlr.le hV hφ hφl hφr, smul_neg, sub_self]

/-- A single constant gives the primitive for all times outside a common null set.
No trace of the original L² representative at time one is used. -/
theorem the_same_weak_end_cells_determine_the_signed_primitive :
    ∀ {Q : Type u} [MeasurableSpace Q] {μ : Measure Q} (σ : ℝ) (U V : AxialSlice μ),
    (∀ l r : ℝ, 1 < l → l ≤ r → HasActualWeakTimeOnCell l r σ U V) →
    ∃ w : Lp ℝ 2 μ, ∀ᵐ t ∂Axial, U t - w = σ • ∫ s in Ioc 1 t, V s ∂Axial := by
  intro Q _ μ σ U V hweak
  obtain ⟨w, hw⟩ := constantOnAxial (f := fun t => U t - σ • ∫ s in Ioc 1 t, V s ∂Axial)
    (fun l r hl hlr => residualConstant hl hlr (hweak l r hl hlr.le))
  exact ⟨w, hw.mono fun t ht => sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp ht).trans (add_comm _ _))⟩



private theorem checkedExpected :
  ∀ {Q : Type u} [MeasurableSpace Q] {μ : Measure Q} (σ : ℝ) (U V : AxialSlice μ),
    (∀ l r : ℝ, 1 < l → l ≤ r → HasActualWeakTimeOnCell l r σ U V) →
    ∃ w : Lp ℝ 2 μ, ∀ᵐ t ∂Axial, U t - w = σ • ∫ s in Ioc 1 t, V s ∂Axial := the_same_weak_end_cells_determine_the_signed_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsDetermineTheSameSignedPrimitive
