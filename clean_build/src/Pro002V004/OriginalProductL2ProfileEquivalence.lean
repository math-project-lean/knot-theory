import Pro002Resume.ProductL2LinearRead
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalProductL2ProfileEquivalence

variable {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  {μ : Measure B} {τ : Measure T} [SFinite μ] [SFinite τ] [IsSeparable μ]

open Pro002Resume.ProductL2LinearRead

/-- Every finite-measure indicator in the original boundary-valued time L2
space is the same literal profile of a product L2 coefficient. -/
theorem same_indicator_boundary_profile_is_in_the_original_product_range
    (c : Lp E 2 μ) {s : Set T} (hs : MeasurableSet s) (hτs : τ s < ∞) :
    indicatorConstLp 2 hs hτs.ne c ∈
      Set.range (linearRead (B := B) (T := T) (E := E) (μ := μ) (τ := τ)) := by
  classical
  let F : B × T → E := (Set.univ ×ˢ s).indicator (fun p => c p.1)
  letI : IsFiniteMeasure (τ.restrict s) := isFiniteMeasure_restrict.mpr hτs.ne
  have hF : MemLp F 2 (μ.prod τ) := by
    change MemLp ((Set.univ ×ˢ s).indicator (fun p : B × T => c p.1)) 2 (μ.prod τ)
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod hs),
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact (Lp.memLp c).comp_fst (τ.restrict s)
  let f : Lp E 2 (μ.prod τ) := hF.toLp F
  have hf : ∀ᵐ t ∂τ, ∀ᵐ b ∂μ, f (b,t) = F (b,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := τ) (ν := μ)).quasiMeasurePreserving.ae
        hF.coeFn_toLp)
  refine ⟨f,?_⟩
  apply Lp.ext
  filter_upwards [read_coefficients f, hf,
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := τ) (c := c)
      (hs := hs) (hμs := hτs.ne))] with t ht hft hIndicator
  change read f t = indicatorConstLp 2 hs hτs.ne c t
  rw [hIndicator]
  by_cases hts : t ∈ s
  · rw [Set.indicator_of_mem hts]
    apply Lp.ext
    filter_upwards [ht,hft] with b hb hfb
    rw [hb,hfb]
    exact Set.indicator_of_mem (show (b,t) ∈ Set.univ ×ˢ s from ⟨Set.mem_univ b,hts⟩)
      (fun p : B × T => c p.1)
  · rw [Set.indicator_of_notMem hts]
    apply Lp.ext
    filter_upwards [ht,hft,(Lp.coeFn_zero E 2 μ)] with b hb hfb hzero
    rw [hb,hfb,hzero]
    exact Set.indicator_of_notMem (by simpa only [Set.mem_prod,Set.mem_univ,true_and]
      using hts) _

/-- The already retained literal product-to-profile isometry is onto the
entire original boundary-valued L2 space. Closed range and actual simple
functions prove this without imposing a jointly measurable representative
as an extra hypothesis on the cylinder output. -/
theorem same_original_product_profile_is_surjective :
    Function.Surjective
      (linearRead (B := B) (T := T) (E := E) (μ := μ) (τ := τ)) := by
  let R := linearRead (B := B) (T := T) (E := E) (μ := μ) (τ := τ)
  have hClosed : IsClosed (Set.range R) := R.isometry.isClosedEmbedding.isClosed_range
  intro u
  apply Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => v ∈ Set.range R) ?_ ?_ hClosed u
  · intro c s hs hτs
    exact same_indicator_boundary_profile_is_in_the_original_product_range c hs hτs
  · intro f g hf hg _hDisjoint hfr hgr
    obtain ⟨F,hF⟩ := hfr
    obtain ⟨G,hG⟩ := hgr
    refine ⟨F+G,?_⟩
    rw [map_add,hF,hG]

/-- The original literal profile, completed to its proved linear isometric
equivalence. This uses the same product measure and same boundary classes. -/
def profileEquivalence : Lp E 2 (μ.prod τ) ≃ₗᵢ[ℝ] Lp (Lp E 2 μ) 2 τ :=
  LinearIsometryEquiv.ofSurjective linearRead same_original_product_profile_is_surjective

theorem profileEquivalence_apply (f : Lp E 2 (μ.prod τ)) :
    profileEquivalence f = read f := rfl

/-- Every full-cylinder L2 output has the literal product coefficient
returned by the inverse of the same original profile. The equations are
almost-everywhere statements on the original two factors. -/
theorem same_profile_inverse_has_its_literal_product_coefficients
    (u : Lp (Lp E 2 μ) 2 τ) :
    ∀ᵐ t ∂τ, ∀ᵐ b ∂μ, profileEquivalence.symm u (b,t) = u t b := by
  have h := read_coefficients (profileEquivalence.symm u)
  have hLeft : read (profileEquivalence.symm u) = u :=
    profileEquivalence.apply_symm_apply u
  rw [hLeft] at h
  filter_upwards [h] with t ht
  filter_upwards [ht] with b hb
  exact hb.symm

/-- Both inverse equations, exact norm and inner product are retained for
the actual full cylinder. A later halfline restriction is a distinct map. -/
theorem same_original_profile_has_both_inverse_equations_and_pairing :
    (∀ f : Lp E 2 (μ.prod τ), profileEquivalence.symm (profileEquivalence f) = f) ∧
    (∀ u : Lp (Lp E 2 μ) 2 τ, profileEquivalence (profileEquivalence.symm u) = u) ∧
    (∀ u : Lp (Lp E 2 μ) 2 τ, ‖profileEquivalence.symm u‖ = ‖u‖) ∧
    (∀ u v : Lp (Lp E 2 μ) 2 τ,
      inner ℝ (profileEquivalence.symm u) (profileEquivalence.symm v) = inner ℝ u v) := by
  refine ⟨profileEquivalence.symm_apply_apply,profileEquivalence.apply_symm_apply,
    profileEquivalence.symm.norm_map,?_⟩
  intro u v
  exact (profileEquivalence (B := B) (T := T) (E := E) (μ := μ) (τ := τ)).symm.inner_map_map u v

end Pro002V004.OriginalProductL2ProfileEquivalence
