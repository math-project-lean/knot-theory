import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Compact smooth approximation on the actual manifold measure. This is the
manifold version of the pinned mathlib smooth Lp approximation argument; no
coordinate replacement of the original L2 space is used. It will be applied to
the literal fixed-cone Hilbert coefficient measure. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory ENNReal
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [NormalSpace M] [SecondCountableTopology M]
  [WeaklyLocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [μ.Regular]

theorem nativeContinuousCompact_smooth_L2_approx {f : M → F}
    (hf : HasCompactSupport f) (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → F, HasCompactSupport g ∧ ContMDiff I 𝓘(ℝ,F) ∞ g ∧
      eLpNorm (f-g) 2 μ ≤ ENNReal.ofReal ε := by
  by_cases hzero : f =ᵐ[μ] 0
  · refine ⟨0, HasCompactSupport.zero, contMDiff_const, ?_⟩
    rw [eLpNorm_congr_ae (by simpa using hzero)]
    simp
  have hs₁ : μ (tsupport f) ≠ ⊤ := hf.measure_lt_top.ne
  have hs₂ : 0 < (μ (tsupport f)).toReal := by
    rw [← Measure.measure_support_eq_zero_iff _] at hzero
    exact toReal_pos (pos_mono (subset_tsupport f) (pos_of_ne_zero hzero)).ne' hs₁
  let η := ε * (μ (tsupport f)).toReal ^ (-(1 / (2 : ℝ≥0∞).toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  have hbound : ENNReal.ofReal η * μ (tsupport f) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ ENNReal.ofReal ε := by
    rw [← ofReal_toReal hs₁, ofReal_rpow_of_pos hs₂, ← ofReal_mul hη.le,
      ofReal_le_ofReal_iff hε.le]
    dsimp [η]
    rw [mul_assoc, ← Real.rpow_add hs₂, neg_add_cancel, Real.rpow_zero, mul_one]
  obtain ⟨g, hg, hsupp⟩ := hc.exists_contMDiff_approx I ⊤
    (ε := fun _ => η) continuous_const (fun _ => hη)
  refine ⟨g, hf.mono hsupp, g.contMDiff, ?_⟩
  apply (eLpNorm_sub_le_of_dist_bdd μ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    hf.measurableSet.nullMeasurableSet hη.le
    (hc.sub g.contMDiff.continuous).aestronglyMeasurable ?_
    (subset_tsupport f) (hsupp.trans (subset_tsupport f))).trans hbound
  intro x
  rw [dist_comm]
  exact (hg x).le

theorem nativeMemLp_smoothCompact_L2_approx {f : M → F} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → F, HasCompactSupport g ∧ ContMDiff I 𝓘(ℝ,F) ∞ g ∧
      eLpNorm (f-g) 2 μ ≤ ENNReal.ofReal ε := by
  have hhalf : 0 < ε/2 := by positivity
  have hhalf' : 0 < ENNReal.ofReal (ε/2) := by positivity
  obtain ⟨g, hgs, hdist, hgc, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hhalf'.ne'
  obtain ⟨g', hgs', hgc', hdist'⟩ :=
    nativeContinuousCompact_smooth_L2_approx I μ hgs hgc hhalf
  refine ⟨g', hgs', hgc', ?_⟩
  have he : f-g' = (f-g)-(g'-g) := by simp
  grw [he, eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2), hdist,
    eLpNorm_sub_comm (f := g') (g := g) (p := 2) (μ := μ), hdist',
    ← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]

theorem nativeManifold_smoothCompact_L2_dense :
    Dense {f : Lp F 2 μ | ∃ g : M → F,
      f =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContMDiff I 𝓘(ℝ,F) ∞ g} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g, hgs, hgc, hdist⟩ := nativeMemLp_smoothCompact_L2_approx I μ (Lp.memLp f) hε
  have hgm : MemLp g 2 μ := hgc.continuous.memLp_of_hasCompactSupport hgs
  refine ⟨hgm.toLp g, ⟨g, hgm.coeFn_toLp, hgs, hgc⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def,
    ← le_ofReal_iff_toReal_le ((Lp.memLp f).sub (Lp.memLp (hgm.toLp g))).eLpNorm_ne_top hε.le]
  convert hdist using 1
  apply eLpNorm_congr_ae
  filter_upwards [hgm.coeFn_toLp] with x hx
  exact congrArg (fun y => f x-y) hx

end KnotHolonomy.ContractRevision20261020.NativeFredholm
