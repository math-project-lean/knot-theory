import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffL2
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffLeibniz

/-! Actual L2 admission and quantitative decay of the full physical logarithmic
cutoff commutator on the genuine regular source measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual compact smooth source tests have a genuine uniform physical bound. -/
theorem regularSourceCompactTest_bound (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Source, ‖F x‖ ≤ B := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases hx : x ∈ tsupport F
  · exact (hB x hx).trans (le_max_right _ _)
  · rw [(notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds,Pi.zero_apply,norm_zero]
    exact le_max_left _ _

/-- Genuine full-source smoothness of the physical Clifford commutator. -/
theorem regularSourceCutoffCommutator_contMDiff (K : Representative) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularSourceCutoffCommutator K L F) := by
  have hg (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff.contMDiff.comp
    (regularSourceCutoffGradient_contMDiff K hL)
  have hf (j : Fin 4) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hF
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro j
  fin_cases j
  · exact (((hg 0).smul (hf 1)).add ((hg 1).smul (hf 2))).add ((hg 2).smul (hf 3))
  · exact (((hg 0).neg.smul (hf 0)).sub ((hg 2).smul (hf 2))).add ((hg 1).smul (hf 3))
  · exact (((hg 1).neg.smul (hf 0)).add ((hg 2).smul (hf 1))).sub ((hg 0).smul (hf 3))
  · exact (((hg 2).neg.smul (hf 0)).sub ((hg 1).smul (hf 1))).add ((hg 0).smul (hf 2))

/-- Pointwise control retains the full twelve-real-dimensional physical norm. -/
theorem regularSourceCutoffCommutator_sq_le (K : Representative) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (B : ℝ) (hB : ∀ x : Source, ‖F x‖ ≤ B) (x : Source) :
    ‖regularSourceCutoffCommutator K L F x‖^2 ≤ B^2 * regularSourcePlaneEnergy L x := by
  rw [regularSourceCutoffCommutator_norm_sq K hL F x]
  have hb : ‖F x‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  have he : 0 ≤ regularSourcePlaneEnergy L x := DiagonalCutoff.planeEnergy_nonneg L x.2
  nlinarith only [mul_nonneg he (sub_nonneg.mpr hb)]

/-- Actual L2 membership follows from proved smoothness and the genuine
integrable true-length energy bound. -/
theorem regularSourceCutoffCommutator_memLp (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L) (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (B : ℝ) (hB : ∀ x : Source, ‖F x‖ ≤ B) :
    MemLp (regularSourceCutoffCommutator K L F) 2 (regularTubeSourceMeasure K R) := by
  have hm : AEStronglyMeasurable (regularSourceCutoffCommutator K L F) (regularTubeSourceMeasure K R) :=
    (regularSourceCutoffCommutator_contMDiff K hL F hF).continuous.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((regularSourcePlaneEnergy_integrable K hR hL).const_mul (B^2)).mono' (hm.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact regularSourceCutoffCommutator_sq_le K hL F B hB x

/-- The actual quotient class of the full physical cutoff commutator. -/
def regularSourceCommutatorToL2 (K : Representative) {R L : ℝ} (hR : R ≤ innerRadius K)
    (hL : 0 < L) (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (B : ℝ) (hB : ∀ x : Source, ‖F x‖ ≤ B) : WholeRegularSourceL2 K R :=
  (regularSourceCutoffCommutator_memLp K hR hL F hF B hB).toLp (regularSourceCutoffCommutator K L F)

/-- The genuine L2 error is controlled by the actual regular-volume cutoff energy. -/
theorem regularSourceCommutatorToL2_norm_sq_le (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L) (F : Source → RealForm)
    (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (B : ℝ) (hB : ∀ x : Source, ‖F x‖ ≤ B) :
    ‖regularSourceCommutatorToL2 K hR hL F hF B hB‖^2 ≤
      B^2 * ∫ x, regularSourcePlaneEnergy L x ∂regularTubeSourceMeasure K R := by
  have hm := regularSourceCutoffCommutator_memLp K hR hL F hF B hB
  rw [wholeRegularSourceL2_norm_sq K R]
  have he : (∫ x, ‖regularSourceCommutatorToL2 K hR hL F hF B hB x‖^2 ∂regularTubeSourceMeasure K R) =
      ∫ x, ‖regularSourceCutoffCommutator K L F x‖^2 ∂regularTubeSourceMeasure K R := by
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    exact congrArg (fun z : RealForm => ‖z‖^2) hx
  rw [he,← integral_const_mul]
  exact integral_mono (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable |>.mp hm)
    ((regularSourcePlaneEnergy_integrable K hR hL).const_mul (B^2))
    (regularSourceCutoffCommutator_sq_le K hL F B hB)

/-- Strong L2 decay of the actual full cutoff commutator, using the true
regular measure and the unchanged physical fiber. -/
theorem regularSourceCommutatorToL2_tendsto (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (B : ℝ) (hB : ∀ x : Source, ‖F x‖ ≤ B) :
    Tendsto (fun k : ℕ => regularSourceCommutatorToL2 K hR (regularSourceCutoffWidth_pos k) F hF B hB)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ =>
      ‖regularSourceCommutatorToL2 K hR (regularSourceCutoffWidth_pos k) F hF B hB‖^2) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => B^2 *
        ∫ x, regularSourcePlaneEnergy (regularSourceCutoffWidth k) x ∂regularTubeSourceMeasure K R) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B^2)).mul
        ((regularSourcePlaneEnergy_tendsto_zero K hR).comp regularSourceCutoffWidth_tendsto)
    exact squeeze_zero (fun k => sq_nonneg _) (fun k => regularSourceCommutatorToL2_norm_sq_le K hR
      (regularSourceCutoffWidth_pos k) F hF B hB) ht
  have hn : Tendsto (fun k : ℕ =>
      ‖regularSourceCommutatorToL2 K hR (regularSourceCutoffWidth_pos k) F hF B hB‖) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
