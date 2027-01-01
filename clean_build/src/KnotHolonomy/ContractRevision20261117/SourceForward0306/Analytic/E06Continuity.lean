import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Translation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2

def compactL2Weight (d : ℕ) (K : Set (NativeE d)) : ℝ :=
  ((volume K : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal

theorem compactL2Weight_nonneg (d : ℕ) (K : Set (NativeE d)) : 0 ≤ compactL2Weight d K :=
  ENNReal.toReal_nonneg

theorem norm_toLp_compact_le (d r : ℕ) (f : NativeE d → NativeE r) (hf : MemLp f 2 volume)
    (K : Set (NativeE d)) (hK : IsCompact K) (hs : ∀ x ∉ K, f x = 0)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C * compactL2Weight d K := by
  have heq : K.indicator (f - (0 : NativeE d → NativeE r)) = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx,hs x hx]
  have hmeas : AEStronglyMeasurable (K.indicator (f - (0 : NativeE d → NativeE r))) volume := by
    rw [heq]
    exact hf.aestronglyMeasurable
  have hbound := eLpNorm_indicator_sub_le_of_dist_bdd (p := (2 : ℝ≥0∞)) volume (by simp)
    hK.measurableSet.nullMeasurableSet hC hmeas (fun x _ => by simpa using hb x)
  rw [heq] at hbound
  have hfinite : ENNReal.ofReal C * (volume K : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ne_of_lt hK.measure_lt_top))
  rw [Lp.norm_toLp]
  simpa only [compactL2Weight, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfinite hbound

/-- The actual translate of a concrete L2 function is its actual translated
representative, with no pointwise claim for arbitrary equivalence classes. -/
theorem translate_toLp (d r : ℕ) (f : NativeE d → NativeE r) (hf : MemLp f 2 volume)
    (y : NativeE d) :
    translate d r y (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_add_right volume y)).toLp (fun x => f (x+y)) := by
  change Lp.compMeasurePreserving (fun x => x+y) (measurePreserving_add_right volume y) (hf.toLp f) = _
  exact Lp.toLp_compMeasurePreserving hf (measurePreserving_add_right volume y)

def translationSupport (d r : ℕ) (f : NativeE d → NativeE r) : Set (NativeE d) :=
  (fun p : NativeE d × NativeE d => p.1+p.2) '' (tsupport f ×ˢ Metric.closedBall 0 1)

theorem translationSupport_compact (d r : ℕ) (f : NativeE d → NativeE r)
    (hf : HasCompactSupport f) : IsCompact (translationSupport d r f) :=
  (hf.prod (isCompact_closedBall (0 : NativeE d) 1)).image (continuous_fst.add continuous_snd)

theorem translated_difference_support (d r : ℕ) (f : NativeE d → NativeE r)
    (y : NativeE d) (hy : ‖y‖ ≤ 1) :
    ∀ x ∉ translationSupport d r f, f (x+y) - f x = 0 := by
  intro x hx
  have hbase : f x = 0 := by
    by_contra h
    apply hx
    refine ⟨(x,0),⟨subset_closure h,?_⟩,?_⟩ <;> simp
  have hshift : f (x+y) = 0 := by
    by_contra h
    apply hx
    refine ⟨(x+y,-y),⟨subset_closure h,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hy
    · simp
  rw [hshift,hbase,sub_self]

theorem translate_continuousAt_zero_compact (d r : ℕ) (f : NativeE d → NativeE r)
    (hf : MemLp f 2 volume) (hc : Continuous f) (hs : HasCompactSupport f) :
    ContinuousAt (fun y => translate d r y (hf.toLp f)) 0 := by
  apply Metric.continuousAt_iff.2
  intro ε hε
  let L := translationSupport d r f
  have hL : IsCompact L := translationSupport_compact d r f hs
  let W := compactL2Weight d L
  have hW : 0 ≤ W := compactL2Weight_nonneg d L
  let C := ε / (W+1)
  have hden : 0 < W+1 := by linarith
  have hC : 0 < C := div_pos hε hden
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hc) C hC
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro y hy
  have hyn : ‖y‖ < min δ 1 := by simpa only [dist_zero_right] using hy
  have hy1 : ‖y‖ ≤ 1 := le_of_lt (hyn.trans_le (min_le_right _ _))
  let g : NativeE d → NativeE r := fun x => f (x+y) - f x
  have hg : MemLp g 2 volume := (hf.comp_measurePreserving (measurePreserving_add_right volume y)).sub hf
  have hgb : ∀ x, ‖g x‖ ≤ C := by
    intro x
    have hd : dist (x+y) x = ‖y‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    have hh := huniform (a := x+y) (b := x) (by rw [hd]; exact hyn.trans_le (min_le_left _ _))
    exact le_of_lt (by simpa only [dist_eq_norm] using hh)
  have hrepr : translate d r y (hf.toLp f) - hf.toLp f = hg.toLp g := by
    rw [translate_toLp]
    exact ((hf.comp_measurePreserving (measurePreserving_add_right volume y)).toLp_sub hf).symm
  have hnorm : ‖translate d r y (hf.toLp f) - hf.toLp f‖ ≤ C*W := by
    rw [hrepr]
    exact norm_toLp_compact_le d r g hg L hL (translated_difference_support d r f y hy1)
      C (le_of_lt hC) hgb
  have heq : C*(W+1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  have hstrict : C*W < ε := by nlinarith
  simpa only [translate_zero,dist_eq_norm] using hnorm.trans_lt hstrict

theorem translate_continuousAt_zero (d r : ℕ) (u : ChartL2 d r) :
    ContinuousAt (fun y => translate d r y u) 0 := by
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨g,hg,hgc,hgs,happrox⟩ := exists_compact_continuous_approximation d r u (ε/4) (by positivity)
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp
    (translate_continuousAt_zero_compact d r g hg hgc hgs) (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hmid : ‖translate d r y (hg.toLp g) - hg.toLp g‖ < ε/2 := by
    simpa only [translate_zero,dist_eq_norm] using hbound hy
  have htri : ‖translate d r y u - u‖ ≤
      ‖translate d r y u - translate d r y (hg.toLp g)‖ +
      ‖translate d r y (hg.toLp g) - hg.toLp g‖ + ‖hg.toLp g - u‖ := by
    calc
      _ = ‖(translate d r y u - translate d r y (hg.toLp g)) +
          (translate d r y (hg.toLp g) - hg.toLp g) + (hg.toLp g - u)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  rw [translate_difference_norm, norm_sub_rev (hg.toLp g) u] at htri
  have hh : ‖translate d r y u - u‖ < ε := by linarith
  simpa only [translate_zero,dist_eq_norm] using hh

theorem translate_continuous (d r : ℕ) (u : ChartL2 d r) :
    Continuous (fun y => translate d r y u) := by
  apply continuous_iff_continuousAt.2
  intro y
  have hzero : Filter.Tendsto (fun z => translate d r z u) (𝓝 0) (𝓝 u) := by
    simpa only [translate_zero] using (translate_continuousAt_zero d r u).tendsto
  have hsub : Filter.Tendsto (fun z : NativeE d => z-y) (𝓝 y) (𝓝 0) := by
    have hh : Continuous (fun z : NativeE d => z-y) := continuous_id.sub continuous_const
    simpa only [sub_self] using hh.tendsto y
  have hout := ((translate d r y).continuous.tendsto u).comp (hzero.comp hsub)
  have heq : (fun z => translate d r y (translate d r (z-y) u)) = (fun z => translate d r z u) := by
    funext z
    rw [translate_add,sub_add_cancel]
  change Filter.Tendsto (fun z => translate d r z u) (𝓝 y) (𝓝 (translate d r y u))
  simpa only [Function.comp_def,heq] using hout

#print axioms norm_toLp_compact_le
#print axioms translate_toLp
#print axioms translated_difference_support
#print axioms translate_continuousAt_zero_compact
#print axioms translate_continuousAt_zero
#print axioms translate_continuous
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
