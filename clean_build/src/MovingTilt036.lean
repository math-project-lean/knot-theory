import MiddleTilt036
import TransportPair036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace Knot036.Tail

open Set Function MeasureTheory

/-- Constancy of the transported mixed integral turns the pointwise
quadratic inequality into the midpoint condition for the tilted mass. -/
theorem moving_tilt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (K : Set X) (hk : IsCompact K) (t g : ℝ → ℝ → X → ℝ)
    (ht : Continuous (fun p : ℝ × ℝ × X => t p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : ℝ × ℝ × X => g p.1 p.2.1 p.2.2))
    (h0 : ∀ s r x, x ∉ K → t s r x = 0)
    (hd : ∀ s r b : ℝ, 0 < s + b → 0 < r - b → ∀ x,
      HasDerivAt (fun u => t (s + u) (r - u) x) (g (s + b) (r - b) x) b)
    (hz : ∀ s r, 0 < s → 0 < r → (∫ x, g s r x ∂μ) = 0)
    (hp : ∀ s r, 0 ≤ s → 0 ≤ r → ∀ x, 0 ≤ t s s x ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * u * v * t s r x ≤
        u ^ 2 * t s s x + v ^ 2 * t r r x) (c : ℝ) :
    ConvexOn ℝ (Ici 0) (fun s => Real.exp (-c * s) * ∫ x, t s s x ∂μ) := by
  let F (s : ℝ) : ℝ := ∫ x, t s s x ∂μ
  have htI (s r : ℝ) : Integrable (t s r) μ := by
    have hCont : Continuous (t s r) :=
      ht.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
        Continuous (fun x : X => (s, r, x)))
    have hSupp : Function.support (t s r) ⊆ K := support_subset_iff'.2 (h0 s r)
    exact hCont.integrable_of_hasCompactSupport
      (hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hSupp hk.isClosed))
  have hDiag : Continuous (Function.uncurry (fun (s : ℝ) (x : X) => t s s x)) :=
    ht.comp (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd) :
      Continuous (fun p : ℝ × X => (p.1, p.1, p.2)))
  have hF : ContinuousOn F (Ici 0) :=
    continuousOn_integral_of_compact_support (μ := μ) hk hDiag.continuousOn
      (fun s x _ hx => h0 s s x hx)
  have hF0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ F s :=
    integral_nonneg fun x => (hp s s hs hs x).1
  have hmove (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
      F ((s + r) / 2) = ∫ x, t s r x ∂μ := by
    let b := (r - s) / 2
    let a (q : ℝ) (x : X) := t (s + q) (r - q) x
    let d (q : ℝ) (x : X) := g (s + q) (r - q) x
    have hpath : Continuous (fun p : ℝ × X => (s + p.1, r - p.1, p.2)) :=
      (continuous_const.add continuous_fst).prodMk
        ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    have ha : Continuous (Function.uncurry a) := ht.comp hpath
    have hda : Continuous (Function.uncurry d) := hg.comp hpath
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hsr) (by norm_num)
    have hr : 0 ≤ r := hs.trans hsr
    have htime (q : ℝ) (hq : q ∈ Ioo 0 b) : 0 < s + q ∧ 0 < r - q := by
      have hq0 : 0 < q := hq.1
      have hqb : q < (r - s) / 2 := hq.2
      exact ⟨by linarith, by linarith⟩
    have htransport := transport_pair μ a d K hk b hb ha.continuousOn hda.continuousOn
      (fun q _ x hx => h0 (s + q) (r - q) x hx)
      (fun q hq x => hd s r q (htime q hq).1 (htime q hq).2 x)
      (fun q hq => hz (s + q) (r - q) (htime q hq).1 (htime q hq).2)
      b ⟨hb, le_rfl⟩
    change (∫ x, t (s + b) (r - b) x ∂μ) = ∫ x, t (s + 0) (r - 0) x ∂μ at htransport
    have hleft : s + b = (s + r) / 2 := by dsimp only [b]; ring
    have hright : r - b = (s + r) / 2 := by dsimp only [b]; ring
    simpa only [F, hleft, hright, add_zero, sub_zero] using htransport
  have hmid (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hsr : s ≤ r)
      (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      2 * u * v * F ((s + r) / 2) ≤ u ^ 2 * F s + v ^ 2 * F r := by
    have hInt := integral_mono ((htI s r).const_mul (2 * u * v))
      (((htI s s).const_mul (u ^ 2)).add ((htI r r).const_mul (v ^ 2)))
      (fun x => (hp s r hs hr x).2 u v hu hv)
    simp only [Pi.add_apply] at hInt
    rw [integral_add ((htI s s).const_mul (u ^ 2)) ((htI r r).const_mul (v ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hInt
    change 2 * u * v * F ((s + r) / 2) ≤ u ^ 2 * F s + v ^ 2 * F r
    rw [hmove s r hs hsr]
    exact hInt
  refine middle_tilt F hF hF0 ?_ c
  intro s r hs hr u v hu hv
  by_cases hsr : s ≤ r
  · exact hmid s r hs hr hsr u v hu hv
  · calc
      2 * u * v * F ((s + r) / 2) = 2 * v * u * F ((r + s) / 2) := by
        rw [add_comm s r]
        ring
      _ ≤ v ^ 2 * F r + u ^ 2 * F s := hmid r s hr hs (le_of_lt (lt_of_not_ge hsr)) v u hv hu
      _ = _ := add_comm _ _

#print axioms moving_tilt

end Knot036.Tail
