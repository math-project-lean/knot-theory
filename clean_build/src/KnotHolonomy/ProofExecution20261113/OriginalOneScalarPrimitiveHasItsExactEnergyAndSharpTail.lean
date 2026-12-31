import KnotHolonomy.ProofExecution20261113.OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalOneScalarPrimitiveHasItsExactEnergyAndSharpTail

universe u

/-- A positive deficit in the variation estimate would persist on the
whole half-line. Integrate that deficit on a strip longer than the total
energy divided by the deficit. -/
private theorem energy_le_tail_variation
    (energy dEnergy : ℝ → ℝ) (hE : Integrable energy AxialLength)
    (hD : Integrable dEnergy AxialLength)
    (hNonneg : ∀ᵐ r ∂AxialLength, 0 ≤ energy r)
    (hBalance : ∀ a b : ℝ, 1 < a → a ≤ b →
      energy b - energy a = ∫ r in a..b, dEnergy r ∂AxialLength)
    (s : ℝ) (hs : 1 < s) :
    energy s ≤ ∫ r in Ioi s, ‖dEnergy r‖ ∂AxialLength := by
  let μ := AxialLength
  let M := ∫ r in Ioi s, ‖dEnergy r‖ ∂μ
  change energy s ≤ M
  by_contra! hg
  let c := energy s - M
  have hc : 0 < c := sub_pos.mpr hg
  have hCLow (b : ℝ) (hb : s ≤ b) : c ≤ energy b := by
    have hm : (∫ r in Ioc s b, ‖dEnergy r‖ ∂μ) ≤ M := by
      have hset : Ioc s b ≤ᵐ[μ] Ioi s :=
        Eventually.of_forall (fun _ hr => hr.1)
      have hint : Integrable (fun r => ‖dEnergy r‖) μ := hD.norm
      have hnonneg : ∀ᵐ r ∂μ, 0 ≤ ‖dEnergy r‖ :=
        Eventually.of_forall (fun r => norm_nonneg (dEnergy r))
      exact setIntegral_mono_set (μ := μ) hint.integrableOn (ae_restrict_of_ae hnonneg) hset
    have hn : ‖∫ r in s..b, dEnergy r ∂μ‖ ≤ M := by
      rw [intervalIntegral.integral_of_le hb]
      exact (norm_integral_le_integral_norm dEnergy).trans hm
    have hneg : -(∫ r in s..b, dEnergy r ∂μ) ≤ M := by
      exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hn)
    have heq := hBalance s b hs hb
    change energy b - energy s = ∫ r in s..b, dEnergy r ∂μ at heq
    dsimp only [c]
    linarith only [heq,hneg]
  let Total := ∫ r, energy r ∂μ
  have hTot : 0 ≤ Total := integral_nonneg_of_ae hNonneg
  let b := s + (Total + 1) / c
  have hsb : s ≤ b := by
    apply le_add_of_nonneg_right
    exact div_nonneg (by linarith only [hTot]) hc.le
  let η := (volume : Measure ℝ).restrict (Ioc s b)
  have hη : μ.restrict (Ioc s b) = η :=
    Measure.restrict_restrict_of_subset (fun _ h => hs.trans h.1)
  let _ : IsFiniteMeasure η := ⟨by simp [η,Real.volume_Ioc]⟩
  have hconst : IntegrableOn (fun _ : ℝ => c) (Ioc s b) μ := by
    change Integrable (fun _ : ℝ => c) (μ.restrict (Ioc s b))
    rw [hη]
    exact integrable_const c
  have hlo : (∫ _ in Ioc s b, c ∂μ) ≤ ∫ r in Ioc s b, energy r ∂μ :=
    setIntegral_mono_on hconst hE.integrableOn measurableSet_Ioc
      (fun r hr => hCLow r hr.1.le)
  have hhi : (∫ r in Ioc s b, energy r ∂μ) ≤ Total :=
    setIntegral_le_integral hE hNonneg
  have hreal : η.real univ = b-s := by
    rw [MeasureTheory.measureReal_def]
    simp [η,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hsb)]
  have hval : (∫ _ in Ioc s b, c ∂μ) = Total+1 := by
    change (∫ _ : ℝ, c ∂(μ.restrict (Ioc s b))) = Total+1
    rw [hη,integral_const,hreal,smul_eq_mul]
    have hba : b-s = (Total+1)/c := by dsimp only [b]; ring
    rw [hba]
    exact div_mul_cancel₀ (Total+1) (ne_of_gt hc)
  linarith only [hlo,hhi,hval]

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}

/-- Restrict the two time profiles to exactly the requested interval before
applying Hölder. In particular neither factor uses the full energy. -/
private theorem sharp_restricted_pairing
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength) (A : Set ℝ) :
    (∫ r in A, ‖(2 : ℝ) * inner ℝ (G r) (F r)‖ ∂AxialLength) ≤
      2 * Real.sqrt (∫ r in A, ‖F r‖ ^ 2 ∂AxialLength) *
        Real.sqrt (∫ r in A, ‖G r‖ ^ 2 ∂AxialLength) := by
  let ν := AxialLength.restrict A
  let f := fun r => F r
  let g := fun r => G r
  have hν : ν ≤ AxialLength := Measure.restrict_le_self
  have hf : MemLp f 2 ν := (Lp.memLp F).mono_measure hν
  have hg : MemLp g 2 ν := (Lp.memLp G).mono_measure hν
  change (∫ r, ‖(2 : ℝ) * inner ℝ (g r) (f r)‖ ∂ν) ≤
    2 * Real.sqrt (∫ r, ‖f r‖ ^ 2 ∂ν) * Real.sqrt (∫ r, ‖g r‖ ^ 2 ∂ν)
  have h2f : MemLp (fun z => ‖f z‖) (ENNReal.ofReal (2:ℝ)) ν := by simpa using hf.norm
  have h2g : MemLp (fun z => ‖g z‖) (ENNReal.ofReal (2:ℝ)) ν := by simpa using hg.norm
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun z => norm_nonneg (f z))
    (Eventually.of_forall fun z => norm_nonneg (g z)) h2f h2g
  have hHolder :
      (∫ z, ‖f z‖ * ‖g z‖ ∂ν) ≤
        Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂ν) * Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂ν) := by
    simpa only [Real.rpow_two,one_div,Real.sqrt_eq_rpow] using hs
  have hI : Integrable (fun z => ‖f z‖ * ‖g z‖) ν :=
    hf.norm.integrable_mul hg.norm
  calc
    _ ≤ ∫ z, (2 : ℝ) * (‖f z‖ * ‖g z‖) ∂ν := by
      have hP : Integrable (fun z => inner ℝ (g z) (f z)) ν := by
        refine (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hf.toLp f)).congr ?_
        filter_upwards [hg.coeFn_toLp,hf.coeFn_toLp] with z hz hh
        simp only [hz,hh]
      apply integral_mono_ae (hP.const_mul 2).norm (hI.const_mul _)
      exact Eventually.of_forall fun z => by
        change ‖(2 : ℝ) * inner ℝ (g z) (f z)‖ ≤ 2 * (‖f z‖ * ‖g z‖)
        rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc
          ‖inner ℝ (g z) (f z)‖ ≤ ‖g z‖ * ‖f z‖ := norm_inner_le_norm _ _
          _ = ‖f z‖ * ‖g z‖ := mul_comm _ _
    _ = 2 * (∫ z, ‖f z‖ * ‖g z‖ ∂ν) := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hHolder (by norm_num)

/-- First differentiate on each scalar line. The integrability of the
product on the cylinder supplies the Fubini step for the entire strip. -/
private theorem scalar_strip_balance
    [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (haLp : MemLp (f a) 2 μ) (hbLp : MemLp (f b) 2 μ)
    (hd : ∀ (r : ℝ), r ∈ Icc a b → ∀ y : Y, HasDerivAt (fun t => f t y) (g r y) r)
    (hC : ∀ y : Y, ContinuousOn (fun r => g r y) (Icc a b)) :
    let dEnergy := fun r => ∫ y, (2 : ℝ) * inner ℝ (g r y) (f r y) ∂μ
    Integrable dEnergy AxialLength ∧
    ‖hbLp.toLp (f b)‖ ^ 2 - ‖haLp.toLp (f a)‖ ^ 2 =
      ∫ r in a..b, dEnergy r ∂AxialLength := by
  let P : ℝ × Y → ℝ := fun z => (2 : ℝ) * inner ℝ (g z.1 z.2) (f z.1 z.2)
  have hp : Integrable P (AxialLength.prod μ) := by
    have hi : Integrable (fun z : ℝ × Y => inner ℝ (g z.1 z.2) (f z.1 z.2)) (AxialLength.prod μ) := by
      refine (L2.integrable_inner (𝕜 := ℝ) (hg.toLp _) (hf.toLp _)).congr ?_
      filter_upwards [hg.coeFn_toLp,hf.coeFn_toLp] with z hg' hf'
      simp only [hg',hf']
    exact hi.const_mul (2:ℝ)
  refine ⟨hp.integral_prod_left,?_⟩
  let η := (volume : Measure ℝ).restrict (Ioc a b)
  have hη : AxialLength.restrict (Ioc a b) = η :=
    Measure.restrict_restrict_of_subset (fun _ h => ha.trans h.1)
  have hηMono : η ≤ AxialLength := by
    rw [← hη]
    exact Measure.restrict_le_self
  have hp' : Integrable P (η.prod μ) :=
    hp.mono_measure (Measure.prod_mono hηMono le_rfl)
  have hLine (y : Y) : ‖f b y‖ ^ 2 - ‖f a y‖ ^ 2 = ∫ r, P (r,y) ∂η := by
    have hF : ContinuousOn (fun r => f r y) (Icc a b) :=
      fun r hr => (hd r hr y).continuousAt.continuousWithinAt
    have hP : ContinuousOn (fun r => P (r,y)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul ((hC y).inner (𝕜 := ℝ) hF)
    have hPoint (r : ℝ) (hr : r ∈ uIcc a b) :
        HasDerivAt (fun t => ‖f t y‖ ^ 2) (P (r,y)) r := by
      rw [uIcc_of_le hab] at hr
      have hh := (hd r hr y).inner ℝ (hd r hr y)
      simpa only [P,real_inner_self_eq_norm_sq,
        show inner ℝ (f r y) (g r y) = inner ℝ (g r y) (f r y) from real_inner_comm _ _,
        two_mul] using hh
    change ‖f b y‖ ^ 2 - ‖f a y‖ ^ 2 = ∫ r in Ioc a b, P (r,y)
    rw [← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hPoint hP.intervalIntegrable).symm
  rw [Pro002Resume.ProductL2Profile.toLp_norm_sq hbLp,Pro002Resume.ProductL2Profile.toLp_norm_sq haLp]
  rw [← integral_sub hbLp.norm.integrable_sq haLp.norm.integrable_sq,
    intervalIntegral.integral_of_le hab,hη]
  calc
    _ = ∫ y, ∫ r, P (r,y) ∂η ∂μ :=
      integral_congr_ae (Eventually.of_forall hLine)
    _ = ∫ z, P z ∂(η.prod μ) := (integral_prod_symm P hp').symm
    _ = _ := integral_prod P hp'

/-- Both scalar endpoint values come from the same chosen continuous
primitive. This also identifies the time integrand with the pairing of
the two actual Hilbert profiles, on one conull set. -/
private theorem balance_for_the_selected_values
    [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1))
    (T : ClosedNativeRadius → Lp ℝ 2 μ)
    (hSlice : ∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
      T ⟨r,hr.le⟩ = hL.toLp (f r))
    (s t : ClosedNativeRadius) (hs : 1 < s.val) (hst : s.val ≤ t.val) :
    ‖T t‖ ^ 2 - ‖T s‖ ^ 2 =
      ∫ r in s.val..t.val, (2 : ℝ) * inner ℝ (G r) (F r) ∂AxialLength := by
  have ht := hs.trans_le hst
  obtain ⟨hsLp,hsEq⟩ := hSlice s.val hs
  obtain ⟨htLp,htEq⟩ := hSlice t.val ht
  have hd (r : ℝ) (hr : r ∈ Icc s.val t.val) :=
    hDer r (hs.trans_le hr.1)
  have hc (y : Y) : ContinuousOn (fun r => g r y) (Icc s.val t.val) :=
    (hCont y).mono fun _ hr => hs.trans_le hr.1
  have hB := (scalar_strip_balance f g hf hg hs hst hsLp htLp hd hc).2
  have hPair : (fun r => ∫ y, (2 : ℝ) * inner ℝ (g r y) (f r y) ∂μ)
      =ᵐ[AxialLength] fun r => (2 : ℝ) * inner ℝ (G r) (F r) := by
    filter_upwards [hF,hG] with r hfr hgr
    rw [integral_const_mul,L2.inner_def]
    congr 1
    exact integral_congr_ae ((hfr.and hgr).mono fun y hy => by simp only [hy.1,hy.2])
  change T s = hsLp.toLp (f s.val) at hsEq
  change T t = htLp.toLp (f t.val) at htEq
  rw [htEq,hsEq,hB,intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le hst]
  exact integral_congr_ae (ae_restrict_of_ae hPair)

/-- Use the finite-strip identity for the same trace as its almost
everywhere representative. No regularity at the left endpoint enters
the comparison on the infinite interval. -/
private theorem selected_energy_le_tail
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (T : ClosedNativeRadius → Lp ℝ 2 μ)
    (hRow : ∀ᵐ r ∂AxialLength, T (closedRadius r) = F r)
    (hBalance : ∀ s t : ClosedNativeRadius, 1 < s.val → s.val ≤ t.val →
      ‖T t‖ ^ 2 - ‖T s‖ ^ 2 =
        ∫ r in s.val..t.val, (2 : ℝ) * inner ℝ (G r) (F r) ∂AxialLength)
    (s : ClosedNativeRadius) (hs : 1 < s.val) :
    ‖T s‖ ^ 2 ≤ 2 * energyTailNorm F s.val * energyTailNorm G s.val := by
  let e := fun r => ‖T (closedRadius r)‖ ^ 2
  let d := fun r => (2 : ℝ) * inner ℝ (G r) (F r)
  have he : Integrable e AxialLength := by
    refine ((Lp.memLp F).norm.integrable_sq).congr ?_
    exact hRow.mono (fun _ h => by simp only [e,h])
  have hd : Integrable d AxialLength :=
    (L2.integrable_inner (𝕜 := ℝ) G F).const_mul 2
  have hBal (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
      e b - e a = ∫ r in a..b, d r ∂AxialLength := by
    have hb := ha.trans_le hab
    simp only [e,closedRadius_at_open ha,closedRadius_at_open hb]
    exact hBalance ⟨a,ha.le⟩ ⟨b,hb.le⟩ ha hab
  have ht := energy_le_tail_variation e d he hd
    (Eventually.of_forall fun _ => sq_nonneg _) hBal s.val hs
  have hAt : e s.val = ‖T s‖ ^ 2 :=
    congrArg (fun x => ‖T x‖ ^ 2) (closedRadius_at_open hs)
  rw [hAt] at ht
  exact ht.trans (sharp_restricted_pairing F G (Ioi s.val))

/-- Keep the local two-factor estimate for a finite strip as well.
It only uses energy inside the strip, even for a very short interval. -/
private theorem selected_energy_on_a_strip
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (T : ClosedNativeRadius → Lp ℝ 2 μ)
    (hBalance : ∀ s t : ClosedNativeRadius, 1 < s.val → s.val ≤ t.val →
      ‖T t‖ ^ 2 - ‖T s‖ ^ 2 =
        ∫ r in s.val..t.val, (2 : ℝ) * inner ℝ (G r) (F r) ∂AxialLength)
    (s t : ClosedNativeRadius) (hs : 1 < s.val) (hst : s.val ≤ t.val) :
    |‖T t‖ ^ 2 - ‖T s‖ ^ 2| ≤
      2 * Real.sqrt (∫ r in Ioc s.val t.val, ‖F r‖ ^ 2 ∂AxialLength) *
        Real.sqrt (∫ r in Ioc s.val t.val, ‖G r‖ ^ 2 ∂AxialLength) := by
  rw [hBalance s t hs hst,intervalIntegral.integral_of_le hst,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm
    (fun r => (2 : ℝ) * inner ℝ (G r) (F r))).trans
      (sharp_restricted_pairing F G (Ioc s.val t.val))

/-- The Bochner increments, the pointwise open slices, the exact energy
balance and the sharp tail refer to a single closed primitive. -/
theorem the_one_scalar_primitive_has_its_exact_energy_and_sharp_tail :
  ∀ {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (_hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (_hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (_hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (_hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (_hMeas : ∀ r, 1 < r → AEStronglyMeasurable (f r) μ)
    (_hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (_hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)),
    ∃ T : ClosedNativeRadius → Lp ℝ 2 μ,
      (∀ᵐ r ∂AxialLength, T (closedRadius r) = F r) ∧
      (∀ s t, T t - T s = nativeOrientedIncrement G s t) ∧
      (∀ s : ClosedNativeRadius, 1 < s.val →
        ‖T s‖ ^ 2 ≤ 2 * energyTailNorm F s.val * energyTailNorm G s.val) ∧
      Continuous T ∧
      (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
        T ⟨r,hr.le⟩ = hL.toLp (f r)) ∧
      (∀ s t : ClosedNativeRadius, 1 < s.val → s.val ≤ t.val →
        ‖T t‖ ^ 2 - ‖T s‖ ^ 2 =
          ∫ r in s.val..t.val, (2 : ℝ) * inner ℝ (G r) (F r) ∂AxialLength) ∧
      (∀ s t : ClosedNativeRadius, 1 < s.val → s.val ≤ t.val →
        |‖T t‖ ^ 2 - ‖T s‖ ^ 2| ≤
          2 * Real.sqrt (∫ r in Ioc s.val t.val, ‖F r‖ ^ 2 ∂AxialLength) *
            Real.sqrt (∫ r in Ioc s.val t.val, ‖G r‖ ^ 2 ∂AxialLength)) := by
  intro Y instY μ instμ f g hf hg F G hF hG hMeas hDer hCont
  obtain ⟨T,hRow,hInc,hContinuous,hSlice⟩ :=
    the_open_scalar_slices_have_one_continuous_closed_primitive
      f g hf hg F G hF hG hMeas hDer hCont
  have hBalance := balance_for_the_selected_values
    f g hf hg F G hF hG hDer hCont T hSlice
  exact ⟨T,hRow,hInc,selected_energy_le_tail F G T hRow hBalance,
    hContinuous,hSlice,hBalance,selected_energy_on_a_strip F G T hBalance⟩

private theorem checkedExpected :
  ∀ {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    (f g : ℝ → Y → ℝ)
    (_hf : MemLp (fun z : ℝ × Y => f z.1 z.2) 2 (AxialLength.prod μ))
    (_hg : MemLp (fun z : ℝ × Y => g z.1 z.2) 2 (AxialLength.prod μ))
    (F G : Lp (Lp ℝ 2 μ) 2 AxialLength)
    (_hF : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, F r y = f r y)
    (_hG : ∀ᵐ r ∂AxialLength, ∀ᵐ y ∂μ, G r y = g r y)
    (_hMeas : ∀ r, 1 < r → AEStronglyMeasurable (f r) μ)
    (_hDer : ∀ r, 1 < r → ∀ y, HasDerivAt (fun t => f t y) (g r y) r)
    (_hCont : ∀ y, ContinuousOn (fun r => g r y) (Ioi 1)),
    ∃ T : ClosedNativeRadius → Lp ℝ 2 μ,
      (∀ᵐ r ∂AxialLength, T (closedRadius r) = F r) ∧
      (∀ s t, T t - T s = nativeOrientedIncrement G s t) ∧
      (∀ s : ClosedNativeRadius, 1 < s.val →
        ‖T s‖ ^ 2 ≤ 2 * energyTailNorm F s.val * energyTailNorm G s.val) ∧
      Continuous T ∧
      (∀ (r : ℝ) (hr : 1 < r), ∃ hL : MemLp (f r) 2 μ,
        T ⟨r,hr.le⟩ = hL.toLp (f r)) ∧
      (∀ s t : ClosedNativeRadius, 1 < s.val → s.val ≤ t.val →
        ‖T t‖ ^ 2 - ‖T s‖ ^ 2 =
          ∫ r in s.val..t.val, (2 : ℝ) * inner ℝ (G r) (F r) ∂AxialLength) ∧
      (∀ s t : ClosedNativeRadius, 1 < s.val → s.val ≤ t.val →
        |‖T t‖ ^ 2 - ‖T s‖ ^ 2| ≤
          2 * Real.sqrt (∫ r in Ioc s.val t.val, ‖F r‖ ^ 2 ∂AxialLength) *
            Real.sqrt (∫ r in Ioc s.val t.val, ‖G r‖ ^ 2 ∂AxialLength)) := the_one_scalar_primitive_has_its_exact_energy_and_sharp_tail.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneScalarPrimitiveHasItsExactEnergyAndSharpTail
