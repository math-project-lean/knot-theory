import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 1500000
set_option maxHeartbeats 32000000

open Set Filter
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalAPointwiseLimitAndOneSliceImprovementGiveTheCommonExponentialTail

private theorem exponential_limit (l b c : ℝ) (hl : 0 < l) :
    Tendsto (fun t : ℝ => c * Real.exp (-l * (t - b))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t - b) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right atTop (-b) (tendsto_id (α := ℝ) (x := atTop)))
  have he : Tendsto (fun t : ℝ => Real.exp (-(l * (t - b)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hl)
  simpa only [neg_mul, mul_zero] using he.const_mul c

-- Project onto the fixed vector at the observation time. No derivative of
-- the norm, or nonvanishing assumption along the rest of the ray, is needed.
private theorem bound_from_derivative
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y D : ℝ → H) (t l b c : ℝ) (hl : 0 < l) (hc : 0 ≤ c)
    (hlim : Tendsto Y atTop (𝓝 0))
    (hd : ∀ s : ℝ, t ≤ s → HasDerivAt Y (D s) s)
    (hbound : ∀ s : ℝ, t ≤ s → ‖D s‖ ≤ c * Real.exp (-l * (s - b))) :
    ‖Y t‖ ≤ c / l * Real.exp (-l * (t - b)) := by
  by_cases hy : Y t = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (div_nonneg hc hl.le) (Real.exp_pos _).le
  let z := Y t
  let B := fun s : ℝ => c / l * Real.exp (-l * (s - b))
  let g := fun s : ℝ => inner ℝ (Y s) z - B s * ‖z‖
  have hB (s : ℝ) : HasDerivAt B (-(c * Real.exp (-l * (s - b)))) s := by
    have haff : HasDerivAt (fun x : ℝ => -l * (x - b)) (-l) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const b).const_mul (-l)
    have he := haff.exp.const_mul (c / l)
    have heq : c / l * (Real.exp (-l * (s - b)) * -l) =
        -(c * Real.exp (-l * (s - b))) := by
      rw [mul_neg, mul_neg, mul_comm (Real.exp _) l, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
    rw [heq] at he
    exact he
  have hg (s : ℝ) (hs : s ∈ Ici t) :
      HasDerivAt g (inner ℝ (D s) z - (-(c * Real.exp (-l * (s - b)))) * ‖z‖) s := by
    have hp : HasDerivAt (fun x => inner ℝ (Y x) z) (inner ℝ (D s) z) s := by
      simpa only [inner_zero_right, zero_add] using
        (HasDerivAt.inner ℝ (hd s hs) (hasDerivAt_const s z))
    exact hp.sub ((hB s).mul_const ‖z‖)
  have hm : MonotoneOn g (Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t)
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hst : t ≤ s := interior_subset hs
      rw [(hg s hst).deriv, neg_mul, sub_neg_eq_add]
      have hi := (neg_le_abs (inner ℝ (D s) z)).trans
        ((abs_real_inner_le_norm (D s) z).trans
          (mul_le_mul_of_nonneg_right (hbound s hst) (norm_nonneg z)))
      linarith only [hi]
  have hp : Tendsto (fun s => inner ℝ (Y s) z) atTop (𝓝 (inner ℝ (0 : H) z)) :=
    hlim.inner tendsto_const_nhds
  have hzero : Tendsto g atTop (𝓝 0) := by
    simpa only [inner_zero_left, zero_mul, sub_zero] using
      hp.sub ((exponential_limit l b (c / l) hl).mul_const ‖z‖)
  have hgt : g t ≤ 0 := by
    apply ge_of_tendsto hzero
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hm (mem_Ici.mpr le_rfl) hs hs
  change inner ℝ (Y t) (Y t) - B t * ‖Y t‖ ≤ 0 at hgt
  rw [real_inner_self_eq_norm_sq, sq, sub_nonpos] at hgt
  exact le_of_mul_le_mul_right hgt (norm_pos_iff.mpr hy)

private theorem derivative_from_slice
    (δ a K r t x : ℝ) (hδ : 0 < δ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hx : x ≤ a)
    (hgain : r + 1 ≤ t → x ^ 2 ≤ K * (2 * Real.exp (-3 * δ * (t - 1 - r)) * a ^ 2)) :
    let l := 3 * δ / 2
    let A := (1 + Real.sqrt (2 * K)) * a * Real.exp (2 * l)
    x ≤ A * Real.exp (-l * (t - (r - 1))) := by
  intro l A
  have hl : 0 < l := by unfold l; positivity
  have hroot := Real.sqrt_nonneg (2 * K)
  let w := -l * (t - 1 - r)
  have heq : A * Real.exp (-l * (t - (r - 1))) =
      (1 + Real.sqrt (2 * K)) * a * Real.exp w := by
    unfold A w
    rw [mul_assoc ((1 + Real.sqrt (2 * K)) * a), ← Real.exp_add]
    rw [show 2 * l + -l * (t - (r - 1)) = -l * (t - 1 - r) by ring]
  rw [heq]
  by_cases ht : r + 1 ≤ t
  · have hpow : Real.exp w ^ 2 = Real.exp (-3 * δ * (t - 1 - r)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      unfold w l
      ring
    have hid : (Real.sqrt (2 * K) * a * Real.exp w) ^ 2 =
        K * (2 * Real.exp (-3 * δ * (t - 1 - r)) * a ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * K), hpow]
      ring
    have hsq := (hgain ht).trans_eq hid.symm
    have hs : x ≤ Real.sqrt (2 * K) * a * Real.exp w :=
      le_of_sq_le_sq hsq (by positivity)
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha)
      (Real.exp_pos _).le)
  · have hw : 0 ≤ w := by
      unfold w
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.le) (by linarith)
    have hone : 1 ≤ Real.exp w := Real.one_le_exp_iff.mpr hw
    have hbase : a ≤ (1 + Real.sqrt (2 * K)) * a := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hroot : (1 : ℝ) ≤ 1 + Real.sqrt (2 * K)) ha
    exact hx.trans (hbase.trans (le_mul_of_one_le_right (ha.trans hbase) hone))

-- A bad time can be arbitrarily close to the supremum of all bad times.
-- A full step from half a unit above that supremum therefore suffices.
private theorem propagate_to_start
    (R : ℝ) (p : ℝ → Prop)
    (hlate : ∀ᶠ t in atTop, p t)
    (hstep : ∀ r : ℝ, R ≤ r → (∀ t : ℝ, r ≤ t → p t) →
      ∀ t : ℝ, max R (r - 1) ≤ t → p t) :
    ∀ t : ℝ, R ≤ t → p t := by
  intro t ht
  by_contra hbad
  let bad := {s : ℝ | R ≤ s ∧ ¬p s}
  have hmem : t ∈ bad := ⟨ht, hbad⟩
  have hne : bad.Nonempty := ⟨t, hmem⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlate
  have hbdd : BddAbove bad := by
    refine ⟨T, ?_⟩
    intro s hs
    exact le_of_not_ge (fun h => hs.2 (hT s h))
  let m := sSup bad
  have hub : ∀ s ∈ bad, s ≤ m := fun _ hs => le_csSup hbdd hs
  have hm : R ≤ m := ht.trans (hub t hmem)
  have hstart : R ≤ m + 1 / 2 := by linarith
  have hall : ∀ s : ℝ, m + 1 / 2 ≤ s → p s := by
    intro s hs
    by_contra h
    have hle := hub s ⟨hstart.trans hs, h⟩
    linarith
  have hback := hstep (m + 1 / 2) hstart hall
  have hsmaller : m ≤ m - 1 / 2 := by
    apply csSup_le hne
    intro s hs
    by_contra! h
    have hleft : m + 1 / 2 - 1 ≤ s := by linarith
    exact hs.2 (hback s (max_le hs.1 hleft))
  linarith

theorem a_pointwise_limit_and_one_slice_improvement_give_the_common_exponential_tail :
    ∀ (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Y D : ι → ℝ → H) (R δ a K : ℝ), 0 < δ → 0 ≤ a → 0 ≤ K →
    let l := 3 * δ / 2
    let A := (1 + Real.sqrt (2 * K)) * a * Real.exp (2 * l)
    A / l ≤ δ / 48 →
    (∀ i, Tendsto (Y i) atTop (𝓝 0)) →
    (∀ i t, R ≤ t → HasDerivAt (Y i) (D i t) t) →
    (∀ᶠ t in atTop, ∀ i, Real.exp (δ * t) * ‖D i t‖ ≤ 1) →
    (∀ t, R ≤ t → ∀ i, ‖D i t‖ ≤ a) →
    let good := fun r : ℝ => ∀ t : ℝ, r ≤ t → ∀ i, ‖Y i t‖ ≤ δ / 48
    (∀ r : ℝ, R ≤ r → good r → ∀ t : ℝ, r + 1 ≤ t → ∀ i,
      ‖D i t‖ ^ 2 ≤ K * (2 * Real.exp (-3 * δ * (t - 1 - r)) * a ^ 2)) →
    good R ∧ ∀ t : ℝ, R ≤ t → ∀ i,
      ‖Y i t‖ ≤ (A / l) * Real.exp (-l * (t - R)) ∧
      ‖D i t‖ ≤ A * Real.exp (-l * (t - R)) := by
  intro ι H _ _ Y D R δ a K hδ ha hK l A hsmall hlim hd hweight haD good hgain
  have hl : 0 < l := by unfold l; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hAl : 0 ≤ A / l := div_nonneg hA hl.le
  obtain ⟨T, hT⟩ := eventually_atTop.1 hweight
  have hinitial (s : ℝ) (hs : T ≤ s) (i : ι) :
      ‖D i s‖ ≤ 1 * Real.exp (-δ * (s - 0)) := by
    rw [one_mul, sub_zero, neg_mul, Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact hT s hs i
  have hlate : ∀ᶠ t in atTop, ∀ i, ‖Y i t‖ ≤ δ / 48 := by
    have hpos : 0 < δ / 48 := by positivity
    have he : ∀ᶠ t : ℝ in atTop, 1 / δ * Real.exp (-δ * (t - 0)) < δ / 48 :=
      (exponential_limit δ 0 (1 / δ) hδ).eventually (eventually_lt_nhds hpos)
    filter_upwards [eventually_ge_atTop R, eventually_ge_atTop T, he] with t ht htT htE
    intro i
    have hy := bound_from_derivative (Y i) (D i) t δ 0 1 hδ zero_le_one (hlim i)
      (fun s hs => hd i s (ht.trans hs))
      (fun s hs => hinitial s (htT.trans hs) i)
    exact hy.trans (le_of_lt htE)
  -- Use the same estimate on the two-unit transition region and the
  -- improved region, with the reference point one unit before r.
  have hshift (r : ℝ) (hr : R ≤ r) (hg : good r)
      (t : ℝ) (ht : R ≤ t) (i : ι) :
      ‖Y i t‖ ≤ A / l * Real.exp (-l * (t - (r - 1))) ∧
      ‖D i t‖ ≤ A * Real.exp (-l * (t - (r - 1))) := by
    have hder (s : ℝ) (hs : t ≤ s) :
        ‖D i s‖ ≤ A * Real.exp (-l * (s - (r - 1))) :=
      derivative_from_slice δ a K r s ‖D i s‖ hδ ha hK
        (haD s (ht.trans hs) i) (fun hs' => hgain r hr hg s hs' i)
    have hy := bound_from_derivative (Y i) (D i) t l (r - 1) A hl hA (hlim i)
      (fun s hs => hd i s (ht.trans hs)) hder
    exact ⟨hy, hder t le_rfl⟩
  have hstep (r : ℝ) (hr : R ≤ r) (hg : good r) : good (max R (r - 1)) := by
    intro t ht i
    have hRt := (le_max_left _ _).trans ht
    have hrt := (le_max_right _ _).trans ht
    have hsign : -l * (t - (r - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sub_nonneg.mpr hrt)
    have hexp : Real.exp (-l * (t - (r - 1))) ≤ 1 := Real.exp_le_one_iff.mpr hsign
    calc
      ‖Y i t‖ ≤ A / l * Real.exp (-l * (t - (r - 1))) := (hshift r hr hg t hRt i).1
      _ ≤ A / l := mul_le_of_le_one_right hAl hexp
      _ ≤ δ / 48 := hsmall
  have hgood : good R :=
    propagate_to_start R (fun t => ∀ i, ‖Y i t‖ ≤ δ / 48) hlate hstep
  refine ⟨hgood, ?_⟩
  intro t ht i
  obtain ⟨hy, hD⟩ := hshift R le_rfl hgood t ht i
  have hexp : Real.exp (-l * (t - (R - 1))) ≤ Real.exp (-l * (t - R)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hl.le)
  exact ⟨hy.trans (mul_le_mul_of_nonneg_left hexp hAl),
    hD.trans (mul_le_mul_of_nonneg_left hexp hA)⟩

private theorem checkedExpected :
  ∀ (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Y D : ι → ℝ → H) (R δ a K : ℝ), 0 < δ → 0 ≤ a → 0 ≤ K →
    let l := 3 * δ / 2
    let A := (1 + Real.sqrt (2 * K)) * a * Real.exp (2 * l)
    A / l ≤ δ / 48 →
    (∀ i, Tendsto (Y i) atTop (𝓝 0)) →
    (∀ i t, R ≤ t → HasDerivAt (Y i) (D i t) t) →
    (∀ᶠ t in atTop, ∀ i, Real.exp (δ * t) * ‖D i t‖ ≤ 1) →
    (∀ t, R ≤ t → ∀ i, ‖D i t‖ ≤ a) →
    let good := fun r : ℝ => ∀ t : ℝ, r ≤ t → ∀ i, ‖Y i t‖ ≤ δ / 48
    (∀ r : ℝ, R ≤ r → good r → ∀ t : ℝ, r + 1 ≤ t → ∀ i,
      ‖D i t‖ ^ 2 ≤ K * (2 * Real.exp (-3 * δ * (t - 1 - r)) * a ^ 2)) →
    good R ∧ ∀ t : ℝ, R ≤ t → ∀ i,
      ‖Y i t‖ ≤ (A / l) * Real.exp (-l * (t - R)) ∧
      ‖D i t‖ ≤ A * Real.exp (-l * (t - R)) := a_pointwise_limit_and_one_slice_improvement_give_the_common_exponential_tail

end KnotHolonomy.ProofExecution20261113.OriginalAPointwiseLimitAndOneSliceImprovementGiveTheCommonExponentialTail
