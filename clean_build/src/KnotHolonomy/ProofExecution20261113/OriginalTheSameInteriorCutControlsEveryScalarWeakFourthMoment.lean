import KnotHolonomy.ProofExecution20261113.OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (C4 firstWeakJet)
open OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameInteriorCutControlsEveryScalarWeakFourthMoment

private theorem smooth_D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E4 → F} (hχ : ContDiff ℝ ∞ χ) (i : Fin 4) :
    ContDiff ℝ ∞ (D χ i) :=
  (ContinuousLinearMap.apply ℝ F (S4StereographicMetric.basis i)).contDiff.comp
    (hχ.fderiv_right (by simp))

private theorem compact_D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E4 → F} (hχ : HasCompactSupport χ) (i : Fin 4) :
    HasCompactSupport (D χ i) :=
  hχ.fderiv_apply ℝ (S4StereographicMetric.basis i)

private theorem support_D (χ : E4 → ℝ) (i : Fin 4) :
    tsupport (D χ i) ⊆ tsupport χ :=
  tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)

private theorem cut_bound {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖χ x‖ ≤ B) ∧ ∀ i x, ‖D χ i x‖ ≤ B := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hχ.continuous
  choose b hb using fun i => (compact_D hc i).exists_bound_of_continuous (smooth_D hχ i).continuous
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hpos (i) : 0 ≤ b i := (norm_nonneg _).trans (hb i 0)
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hpos i)
  refine ⟨A + ∑ i, b i, add_nonneg ha hs, fun x => (hA x).trans (le_add_of_nonneg_right hs), ?_⟩
  intro i x
  exact (hb i x).trans ((Finset.single_le_sum (fun j _ => hpos j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left ha))

private theorem cut_product {O : Set E4} {χ f : E4 → ℝ} {B : ℝ}
    (hO : IsOpen O) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ O) (hB : 0 ≤ B) (hb : ∀ x, ‖χ x‖ ≤ B)
    (hf : MemLp f 2 (volume.restrict O)) :
    MemLp (χ * f) 2 volume ∧
    (eLpNorm (χ * f) 2 volume).toReal ≤ B * (eLpNorm f 2 (volume.restrict O)).toReal := by
  have hp : MemLp (χ * f) 2 (volume.restrict O) :=
    (hχ.memLp_top_of_hasCompactSupport hc _).mul hf
  have hind : O.indicator (χ * f) = χ * f := by
    funext x
    by_cases hx : x ∈ O
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, Pi.mul_apply,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  have hglobal := (memLp_indicator_iff_restrict hO.measurableSet).2 hp
  rw [hind] at hglobal
  refine ⟨hglobal, ?_⟩
  have heq : eLpNorm (χ * f) 2 volume = eLpNorm (χ * f) 2 (volume.restrict O) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hO.measurableSet, hind]
  have hmul : ∀ᵐ x ∂volume.restrict O, ‖(χ * f) x‖ ≤ B * ‖f x‖ := by
    refine Eventually.of_forall fun x => ?_
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  rw [heq]
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hp.aestronglyMeasurable hmul 2
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle

private theorem jet_bound {u v : E4 → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (eLpNorm (u + v) 2 volume).toReal ≤
      (eLpNorm u 2 volume).toReal + (eLpNorm v 2 volume).toReal := by
  rw [← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

/- The scalar identity holds against every global compact test. Only its product
   with χ is tested on O, so no trace or boundary hypothesis enters. -/
private theorem weak_cut {O : Set E4} {χ f g : E4 → ℝ} {i : Fin 4}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O)
    (hf : MemLp f 2 (volume.restrict O)) (hg : MemLp g 2 (volume.restrict O))
    (hw : weakSixLocalDirection O f g i)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, φ x * ((D χ i * f + χ * g) x)) = -(∫ x, D φ i x * ((χ * f) x)) := by
  let ν : Measure E4 := volume.restrict O
  let A : E4 → ℝ := fun x => φ x * (D χ i x * f x)
  let B : E4 → ℝ := fun x => φ x * (χ x * g x)
  let C : E4 → ℝ := fun x => D φ i x * (χ x * f x)
  have hp : MemLp φ 2 ν := hφ.continuous.memLp_of_hasCompactSupport hk
  have hd : MemLp (D φ i) 2 ν :=
    (smooth_D hφ i).continuous.memLp_of_hasCompactSupport (compact_D hk i)
  have htop := hχ.continuous.memLp_top_of_hasCompactSupport hc ν
  have hdt := (smooth_D hχ i).continuous.memLp_top_of_hasCompactSupport (compact_D hc i) ν
  have hA : Integrable A ν := hp.integrable_mul (show MemLp (D χ i * f) 2 ν from hdt.mul hf)
  have hB : Integrable B ν := hp.integrable_mul (show MemLp (χ * g) 2 ν from htop.mul hg)
  have hC : Integrable C ν := hd.integrable_mul (show MemLp (χ * f) 2 ν from htop.mul hf)
  let ψ : E4 → ℝ := fun x => χ x * φ x
  have hψs : tsupport ψ ⊆ O := tsupport_mul_subset_left.trans hs
  have htest := hw ψ (hχ.mul hφ) hc.mul_right hψs
  change (∫ x, ψ x * g x ∂ν) = -(∫ x, D ψ i x * f x ∂ν) at htest
  have hleft : (fun x => ψ x * g x) = B := by
    funext x
    dsimp [ψ, B]
    ring
  have hright : (fun x => D ψ i x * f x) = fun x => C x + A x := by
    funext x
    change fderiv ℝ (fun y => χ y * φ y) x (S4StereographicMetric.basis i) * f x = _
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, A, C, D]
    ring
  rw [hleft, hright, integral_add hC hA] at htest
  have hzero (x : E4) (hx : x ∉ O) : χ x = 0 ∧ D χ i x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs (support_D χ i h)))⟩
  have hl : (∫ x, A x + B x ∂ν) = ∫ x, A x + B x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [A, B, (hzero x hx).1, (hzero x hx).2]
  have hr : (∫ x, C x ∂ν) = ∫ x, C x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [C, (hzero x hx).1]
  simp only [Pi.add_apply, Pi.mul_apply, mul_add]
  change (∫ x, A x + B x) = -(∫ x, C x)
  rw [← hl, ← hr, integral_add hA hB, htest]
  abel

private abbrev e : C4 := EuclideanSpace.single (0, 0) 1
private abbrev embed (f : E4 → ℝ) : E4 → C4 := fun x => f x • e

private theorem embed_norm (f : E4 → ℝ) (x : E4) : ‖embed f x‖ = ‖f x‖ := by
  have he : ‖e‖ = 1 := by
    change ‖(PiLp.single 2 (0, 0) (1 : ℂ) : C4)‖ = 1
    rw [PiLp.norm_single, norm_one]
  change ‖f x • e‖ = ‖f x‖
  rw [norm_smul, he, mul_one]

private theorem embed_mem {f : E4 → ℝ} (hf : MemLp f 2 volume) :
    MemLp (embed f) 2 volume :=
  hf.of_le (hf.aestronglyMeasurable.smul (aestronglyMeasurable_const (b := e)))
    (Eventually.of_forall fun x => (embed_norm f x).le)

private theorem embed_cost {f : E4 → ℝ} (hf : MemLp f 2 volume) :
    eLpNorm (embed f) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (embed_mem hf).aestronglyMeasurable hf.aestronglyMeasurable (Eventually.of_forall (embed_norm f))

private abbrev testCoordinate : C4 →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ e).restrictScalars ℝ)

private theorem coordinate_apply (v : C4) : testCoordinate v = inner ℂ v e :=
  inner_conj_symm v e

private theorem projected_integral (L : ℂ →L[ℝ] ℝ)
    {φ : E4 → C4} {f : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hf : MemLp f 2 volume) :
    L (∫ x, inner ℂ (φ x) (embed f x)) =
      ∫ x, (L.comp testCoordinate) (φ x) * f x := by
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hk
  have hj := embed_mem hf
  have hint : Integrable (fun x => inner ℂ (φ x) (embed f x)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hp.toLp φ) (hj.toLp (embed f))).congr
    filter_upwards [hp.coeFn_toLp, hj.coeFn_toLp] with x hx hy
    rw [hx, hy]
  refine (L.integral_comp_comm hint).symm.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change L (inner ℂ (φ x) (f x • e)) = L (testCoordinate (φ x)) * f x
  rw [inner_smul_right_eq_smul, map_smul, coordinate_apply, smul_eq_mul, mul_comm]

private theorem embed_weak {f j : E4 → ℝ} {i : Fin 4}
    (hf : MemLp f 2 volume) (hj : MemLp j 2 volume)
    (hw : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ψ x * j x) = -(∫ x, D ψ i x * f x)) :
    firstWeakJet (embed f) (embed j) i := by
  intro φ hφ hk
  have projection (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, inner ℂ (φ x) (embed j x)) =
        L (-(∫ x, inner ℂ (D φ i x) (embed f x))) := by
    let T := L.comp testCoordinate
    have hD (x : E4) : D (T ∘ φ) i x = T (D φ i x) := by
      unfold D
      rw [(T.hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv]
      rfl
    have h := hw (T ∘ φ) (T.contDiff.comp hφ) (hk.comp_left (map_zero T))
    simp_rw [hD] at h
    rw [map_neg, projected_integral L hφ hk hj,
      projected_integral L (smooth_D hφ i) (compact_D hk i) hf]
    exact h
  exact Complex.ext (projection Complex.reCLM) (projection Complex.imCLM)

private theorem read_on_compact {K : Set E4} {χ f : E4 → ℝ} (hK : IsCompact K)
    (hχ : ∀ x ∈ K, χ x = 1) (hf : MemLp f 2 (volume.restrict K))
    (hv : MemLp (embed (χ * f)) 4 volume) :
    MemLp f 4 (volume.restrict K) ∧
    (eLpNorm f 4 (volume.restrict K)).toReal ≤ (eLpNorm (embed (χ * f)) 4 volume).toReal := by
  have heq : eLpNorm f 4 (volume.restrict K) =
      eLpNorm (embed (χ * f)) 4 (volume.restrict K) := by
    apply eLpNorm_congr_norm_ae hf.aestronglyMeasurable hv.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [embed_norm, Pi.mul_apply, hχ x hx, one_mul]
  have hle : eLpNorm f 4 (volume.restrict K) ≤ eLpNorm (embed (χ * f)) 4 volume :=
    heq.le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact ⟨hle.trans_lt hv.eLpNorm_lt_top, ENNReal.toReal_mono hv.eLpNorm_ne_top hle⟩

private theorem cut_jet_cost {O : Set E4} {χ f : E4 → ℝ} {g : Fin 4 → E4 → ℝ} {B : ℝ}
    (hO : IsOpen O) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O)
    (hB : 0 ≤ B) (hb : ∀ x, ‖χ x‖ ≤ B) (hd : ∀ i x, ‖D χ i x‖ ≤ B)
    (hf : MemLp f 2 (volume.restrict O)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict O)) :
    ∀ i, MemLp (D χ i * f + χ * g i) 2 volume ∧
      (eLpNorm (D χ i * f + χ * g i) 2 volume).toReal ≤ B *
        ((eLpNorm f 2 (volume.restrict O)).toReal +
          (eLpNorm (g i) 2 (volume.restrict O)).toReal) := by
  intro i
  obtain ⟨h₀, he₀⟩ := cut_product hO (smooth_D hχ i).continuous (compact_D hc i)
    ((support_D χ i).trans hs) hB (hd i) hf
  obtain ⟨h₁, he₁⟩ := cut_product hO hχ.continuous hc hs hB hb (hg i)
  refine ⟨h₀.add h₁, ?_⟩
  rw [mul_add]
  exact (jet_bound h₀ h₁).trans (add_le_add he₀ he₁)

private theorem embed_support (χ f : E4 → ℝ) (g : Fin 4 → E4 → ℝ) :
    Function.support (embed (χ * f)) ⊆ tsupport χ ∧
    ∀ i, Function.support (embed (D χ i * f + χ * g i)) ⊆ tsupport χ := by
  let u := χ * f
  let j := fun i => D χ i * f + χ * g i
  have huS : Function.support (embed u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    exact hx (by simp [embed, u, image_eq_zero_of_notMem_tsupport h])
  have hjS (i) : Function.support (embed (j i)) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    have h' : x ∉ tsupport (D χ i) := fun hx' => h (support_D χ i hx')
    exact hx (by simp [embed, j, image_eq_zero_of_notMem_tsupport h,
      image_eq_zero_of_notMem_tsupport h'])
  exact ⟨huS, hjS⟩

private theorem unit_box : Metric.closedBall (0 : E4) 1 ⊆
    {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have h : ‖x.ofLp i‖ < Real.pi :=
    ((PiLp.norm_apply_le x i).trans hx').trans_lt (by linarith [Real.pi_gt_three])
  rw [Real.norm_eq_abs] at h
  exact abs_lt.mp h

theorem the_same_interior_cut_controls_every_scalar_weak_fourth_moment :
∀ (O K : Set E4), IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
      MemLp f 2 (volume.restrict O) →
      (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
      MemLp f 4 (volume.restrict K) ∧
      (eLpNorm f 4 (volume.restrict K)).toReal ≤ C *
        ((eLpNorm f 2 (volume.restrict O)).toReal +
          ∑ i, (eLpNorm (g i) 2 (volume.restrict O)).toReal) := by
  intro O K hO hOB hK hKO
  obtain ⟨χ, W, _, hKW, _, hχ, hc, hs, hone⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  obtain ⟨B, hB, hb, hd⟩ := cut_bound hχ hc
  obtain ⟨S, hS, sob⟩ :=
    the_compact_first_weak_complex_row_has_a_uniform_fourth_moment_bound
  refine ⟨S * (4 * B), by positivity, ?_⟩
  intro f g hf hg
  let u := χ * f
  let j := fun i => D χ i * f + χ * g i
  have hu : MemLp u 2 volume := (cut_product hO hχ.continuous hc hs hB hb hf).1
  have hj := cut_jet_cost (g := g) hO hχ hc hs hB hb hd hf (fun i => (hg i).1)
  obtain ⟨huS, hjS⟩ := embed_support χ f g
  have hw (i) : firstWeakJet (embed u) (embed (j i)) i :=
    embed_weak hu (hj i).1 (weak_cut hχ hc hs hf (hg i).1 (hg i).2)
  obtain ⟨hv, he⟩ := sob 0 1 zero_lt_one unit_box (tsupport χ) hc (hs.trans hOB)
    (embed u) (fun i => embed (j i)) huS (embed_mem hu) hjS (fun i => embed_mem (hj i).1) hw
  obtain ⟨hmem, hle⟩ := read_on_compact hK (fun x hx => hone x (hKW hx))
    (hf.mono_measure (Measure.restrict_mono hKO le_rfl)) hv
  refine ⟨hmem, hle.trans (he.trans ?_)⟩
  let F := (eLpNorm f 2 (volume.restrict O)).toReal
  let G := fun i => (eLpNorm (g i) 2 (volume.restrict O)).toReal
  have hcost (i) : (eLpNorm (embed (j i)) 2 volume).toReal ≤ B * (F + ∑ k, G k) := by
    rw [embed_cost (hj i).1]
    refine (hj i).2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hB)
    exact Finset.single_le_sum (f := G) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
  rw [mul_assoc S]
  apply mul_le_mul_of_nonneg_left _ hS
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i)).trans ?_
  change (∑ _i : Fin 4, B * (F + ∑ k, G k)) ≤ 4 * B * (F + ∑ k, G k)
  simp [mul_assoc]

private theorem checkedExpected :
  ∀ (O K : Set E4), IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
      MemLp f 2 (volume.restrict O) →
      (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
      MemLp f 4 (volume.restrict K) ∧
      (eLpNorm f 4 (volume.restrict K)).toReal ≤ C *
        ((eLpNorm f 2 (volume.restrict O)).toReal +
          ∑ i, (eLpNorm (g i) 2 (volume.restrict O)).toReal) := the_same_interior_cut_controls_every_scalar_weak_fourth_moment

end KnotHolonomy.ProofExecution20261113.OriginalTheSameInteriorCutControlsEveryScalarWeakFourthMoment
