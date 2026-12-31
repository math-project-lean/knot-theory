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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarActualWeakTimeKillsItsEndMode

universe u

private theorem cellFinite (l r : ℝ) : IsFiniteMeasure (timeCell l r) := by
  constructor
  rw [timeCell, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private theorem cellLeAxial {l r : ℝ} (hl : 1 < l) : timeCell l r ≤ Axial :=
  Measure.restrict_mono (fun _ ht => hl.trans ht.1) le_rfl

private theorem continuousTimesCellIntegrable {l r : ℝ} {ψ f : ℝ → ℝ}
    (hψ : Continuous ψ) (hf : Integrable f (timeCell l r)) :
    Integrable (fun t => ψ t * f t) (timeCell l r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn
    (f := fun t => ‖ψ t‖) hψ.norm.continuousOn).bddAbove
  apply hf.bdd_mul hψ.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  exact hC ⟨t, Ioc_subset_Icc_self ht, rfl⟩

open scoped ContDiff in
/-- An arbitrary spatial-mode coefficient is only an L² class in time.
On a nonempty cell its weak derivative determines a.e. constancy; no
pointwise value or endpoint trace of the coefficient is needed. -/
private theorem constantOnCell {l r : ℝ} {f : ℝ → ℝ}
    (hlr : l < r) (hf : Integrable f (timeCell l r))
    (hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ l = 0 → φ r = 0 →
      (∫ t, deriv φ t * f t ∂(timeCell l r)) = 0) :
    ∃ c : ℝ, f =ᵐ[timeCell l r] fun _ => c := by
  let _ : IsFiniteMeasure (timeCell l r) := cellFinite l r
  let c : ℝ := (∫ t, f t ∂(timeCell l r)) / (r - l)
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
    have hmF : Integrable (fun t => m * f t) (timeCell l r) := hf.const_mul m
    have hψMem : Integrable ψ (timeCell l r) :=
      hψc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hψcMem : Integrable (fun t => ψ t * c) (timeCell l r) := hψMem.mul_const c
    have hTest := hzero Φ hΦ hΦl hΦr
    rw [hDerEq] at hTest
    change (∫ t, (ψ t - m) * f t ∂(timeCell l r)) = 0 at hTest
    simp only [sub_mul, integral_sub hψf hmF, integral_const_mul] at hTest
    simp only [smul_eq_mul, mul_sub, integral_sub hψf hψcMem, integral_mul_const]
    have hMeans :
        m * (∫ t, f t ∂(timeCell l r)) = (∫ t, ψ t ∂(timeCell l r)) * c := by
      dsimp only [m,c]
      ring
    rw [← hMeans]
    exact hTest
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

private theorem zeroOnAxialOfZeroCellDerivative {f : ℝ → ℝ}
    (hf : MemLp f 2 Axial)
    (h : ∀ l r : ℝ, 1 < l → l < r →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ l = 0 → φ r = 0 →
        (∫ t, deriv φ t * f t ∂(timeCell l r)) = 0) :
    ∀ᵐ t ∂Axial, f t = 0 := by
  classical
  have hEach (n : ℕ) : ∃ c : ℝ, f =ᵐ[timeCell (cellLeft n) (cellRight n)] fun _ => c := by
    let _ : IsFiniteMeasure (timeCell (cellLeft n) (cellRight n)) := cellFinite _ _
    have hlr : cellLeft n < cellRight n :=
      (leftLe n).trans_lt ((by norm_num : (2 : ℝ) < 3).trans_le (rightGe n))
    exact constantOnCell hlr ((hf.mono_measure (cellLeAxial (leftGt n))).integrable (by norm_num))
      (h _ _ (leftGt n) hlr)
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
  have hConstMem := (memLp_congr_ae hGlobal).mp hf
  have hWhole : Axial univ = ∞ := by
    change ((volume : Measure ℝ).restrict (Ioi (1 : ℝ))) univ = ∞
    rw [Measure.restrict_apply_univ, Real.volume_Ioi]
  have hC : c 0 = 0 := by
    rcases (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top).mp hConstMem with hz | hfin
    · exact hz
    · rw [hWhole] at hfin
      exact (lt_irrefl _ hfin).elim
  exact hGlobal.mono fun _ ht => ht.trans hC

private def modePair {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    (U : Fin 3 → AxialSlice μ) (b : Fin 3 → Lp ℝ 2 μ) (t : ℝ) : ℝ :=
  ∑ i, inner ℝ (U i t) (b i)

private theorem projectedCellHasZeroDerivative {Q : Type u} [MeasurableSpace Q]
    {μ : Measure Q} {l r σ : ℝ} {U V : Fin 3 → AxialSlice μ}
    (hl : 1 < l) (hUV : ∀ i, HasActualWeakTimeOnCell l r σ (U i) (V i))
    (b : Fin 3 → Lp ℝ 2 μ) (hV : ∀ᵐ t ∂Axial, modePair V b t = 0)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφl : φ l = 0) (hφr : φ r = 0) :
    (∫ t, deriv φ t * modePair U b t ∂(timeCell l r)) = 0 := by
  have hTest (i : Fin 3) := (hUV i) φ hφ hφl hφr (b i)
  have hSum := congrArg (fun g : Fin 3 → ℝ => ∑ i, g i)
    (funext fun i => (hTest i).2.2)
  have hModeCell : ∀ᵐ t ∂(timeCell l r), modePair V b t = 0 :=
    ae_mono (cellLeAxial hl) hV
  have hVcell : ∀ᵐ t ∂(timeCell l r), φ t * modePair V b t = 0 :=
    hModeCell.mono fun t ht => by rw [ht, mul_zero]
  have hLeft : (∫ t, φ t * modePair V b t ∂(timeCell l r)) = 0 := by
    rw [integral_congr_ae hVcell, integral_zero]
  have hVSum : (∫ t, φ t * modePair V b t ∂(timeCell l r)) =
      ∑ i : Fin 3, pairOnCell l r φ (b i) (V i) := by
    simp only [modePair, Finset.mul_sum, pairOnCell]
    exact integral_finsetSum _ fun i _ => (hTest i).1
  have hUSum : (∫ t, deriv φ t * modePair U b t ∂(timeCell l r)) =
      ∑ i : Fin 3, pairOnCell l r (deriv φ) (b i) (U i) := by
    simp only [modePair, Finset.mul_sum, pairOnCell]
    exact integral_finsetSum _ fun i _ => (hTest i).2.1
  change (∑ i : Fin 3, σ * pairOnCell l r φ (b i) (V i)) =
    (∑ i : Fin 3, -pairOnCell l r (deriv φ) (b i) (U i)) at hSum
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← hVSum, ← hUSum, hLeft, mul_zero] at hSum
  exact (neg_eq_zero.mp hSum.symm)

/-- A test annihilating the actual spatial right hand side cannot detect an L²
mixed coefficient constant along the original infinite end. -/
private theorem actual_mode_annihilated_on_infinite_end
    {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    {σ : ℝ} {U V : Fin 3 → AxialSlice μ}
    (hUV : ∀ (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
      HasActualWeakTimeOnCell l r σ (U i) (V i))
    (b : Fin 3 → Lp ℝ 2 μ)
    (hV : ∀ᵐ t ∂Axial, (∑ i, inner ℝ (V i t) (b i)) = 0) :
    ∀ᵐ t ∂Axial, (∑ i, inner ℝ (U i t) (b i)) = 0 := by
  change ∀ᵐ t ∂Axial, modePair U b t = 0
  have hU : MemLp (modePair U b) 2 Axial :=
    memLp_finsetSum Finset.univ fun i _ => (Lp.memLp (U i)).inner_const (b i)
  exact zeroOnAxialOfZeroCellDerivative hU fun l r hl hlr =>
    projectedCellHasZeroDerivative hl (fun i => hUV i l r hl hlr.le) b hV

private def pairL2 {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    (b : Fin 3 → Lp ℝ 2 μ) :
    (Fin 3 → AxialSlice μ) →L[ℝ] Lp ℝ 2 Axial :=
  ∑ i, ((innerSL ℝ (b i)).compLpL 2 Axial).comp (ContinuousLinearMap.proj i)

private theorem pairL2_reads {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    (V : Fin 3 → AxialSlice μ) (b : Fin 3 → Lp ℝ 2 μ) :
    ⇑(pairL2 b V) =ᵐ[Axial] modePair V b := by
  let F := fun i : Fin 3 => (innerSL ℝ (b i)).compLpL 2 Axial (V i)
  have hEval : pairL2 b V = ∑ i, F i := by
    simp [pairL2, F, _root_.sum_apply]
  rw [hEval]
  have hRows (i : Fin 3) : ⇑(F i) =ᵐ[Axial] fun t => inner ℝ (V i t) (b i) := by
    refine ((innerSL ℝ (b i)).coeFn_compLpL (V i)).mono fun t ht => ?_
    rw [ht]
    change ((innerSL ℝ (b i)) (V i t)) = inner ℝ (V i t) (b i)
    rw [innerSL_apply_apply, real_inner_comm]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ F, ae_all_iff.mpr hRows] with t ht hAll
  rw [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hAll i

/-- Spatial orthogonality of genuine smooth approximants can be supplied before
taking the original strong row limit, independently of temporal traces. -/
private theorem actual_mode_orthogonality_passes_to_strong_end_rows
    {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    {V : ℕ → Fin 3 → AxialSlice μ} {«V∞» : Fin 3 → AxialSlice μ}
    (hV : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 («V∞» i)))
    (b : Fin 3 → Lp ℝ 2 μ)
    (hOrth : ∀ n, ∀ᵐ t ∂Axial, (∑ i, inner ℝ (V n i t) (b i)) = 0) :
    ∀ᵐ t ∂Axial, (∑ i, inner ℝ («V∞» i t) (b i)) = 0 := by
  have hZero (n : ℕ) : pairL2 b (V n) = 0 := by
    have hSample : modePair (V n) b =ᵐ[Axial] (0 : ℝ → ℝ) := hOrth n
    have hZeroRead : ⇑(0 : Lp ℝ 2 Axial) =ᵐ[Axial] (0 : ℝ → ℝ) := Lp.coeFn_zero _ _ _
    exact Lp.ext ((pairL2_reads (V n) b).trans (hSample.trans hZeroRead.symm))
  have hLim : Tendsto (fun n => pairL2 b (V n)) atTop (𝓝 (pairL2 b «V∞»)) :=
    ((pairL2 b).continuous.tendsto «V∞»).comp (tendsto_pi_nhds.mpr hV)
  have hZ : Tendsto (fun n => pairL2 b (V n)) atTop (𝓝 0) := by
    simpa only [hZero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 Axial))
      atTop (𝓝 0))
  have hEq : pairL2 b «V∞» = 0 := tendsto_nhds_unique hLim hZ
  have he := (pairL2_reads «V∞» b).symm
  rw [hEq] at he
  exact he.trans (Lp.coeFn_zero _ _ _)

/-- Spatial mode annihilation on the original infinite axial L² space. The
first component starts with the actual signed weak time cells. In the second
component the actual signed time and spatial jet rows may differ on smooth
samples, provided their strong limits are the same physical right hand side. -/
theorem actual_end_modes_vanish_from_their_spatial_annihilation :
  (∀ {Q : Type u} [MeasurableSpace Q] {μ : Measure Q}
    {σ : ℝ} {U V : Fin 3 → AxialSlice μ},
    (∀ (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
      HasActualWeakTimeOnCell l r σ (U i) (V i)) →
    ∀ (b : Fin 3 → Lp ℝ 2 μ),
    (∀ᵐ t ∂Axial, (∑ i, inner ℝ (V i t) (b i)) = 0) →
    ∀ᵐ t ∂Axial, (∑ i, inner ℝ (U i t) (b i)) = 0) ∧
  (∀ {Q : Type u} [MeasurableSpace Q] {μ : Measure Q} [IsFiniteMeasure μ]
    {σ : ℝ} {U D V : ℕ → Fin 3 → AxialSlice μ} {«U∞» «V∞» : Fin 3 → AxialSlice μ},
    (∀ i, Tendsto (fun n => U n i) atTop (𝓝 («U∞» i))) →
    (∀ i, Tendsto (fun n => D n i) atTop (𝓝 («V∞» i))) →
    (∀ i, Tendsto (fun n => V n i) atTop (𝓝 («V∞» i))) →
    (∀ (n : ℕ) (i : Fin 3) (l r : ℝ), 1 < l → l ≤ r →
      HasActualWeakTimeOnCell l r σ (U n i) (D n i)) →
    ∀ (b : Fin 3 → Lp ℝ 2 μ),
    (∀ n, ∀ᵐ t ∂Axial, (∑ i, inner ℝ (V n i t) (b i)) = 0) →
    ∀ᵐ t ∂Axial, (∑ i, inner ℝ («U∞» i t) (b i)) = 0) := by
  constructor
  · intro Q _ μ σ U V hUV b hV
    exact actual_mode_annihilated_on_infinite_end hUV b hV
  · intro Q _ μ _ σ U D V «U∞» «V∞» hU hD hV hWeak b hOrth
    exact actual_mode_annihilated_on_infinite_end
      (fun i l r hl hlr =>
        weak_time_on_cell_of_same_strong_row_limits hl (hU i) (hD i)
          (fun n => hWeak n i l r hl hlr))
      b (actual_mode_orthogonality_passes_to_strong_end_rows hV b hOrth)

end KnotHolonomy.ProofExecution20261113.OriginalScalarActualWeakTimeKillsItsEndMode
