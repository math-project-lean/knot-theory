import KnotHolonomy.ProofExecution20261113.OriginalWeakBallHasTheActualEllipticDifferenceQuotientTestJet
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.LinearAlgebra.Matrix.Defs
import KnotHolonomy.ProofExecution20261113.OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationBoundsItsActualGradientDifferences

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B962:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bdfeb7d782f1_B962_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev ball (r : ℝ) := Metric.ball (0 : E) r
private abbrev m : Measure E := volume
private abbrev μ := m.restrict (ball 1)
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev X (a : A) : E → ℝ := (a 0 : F)
private abbrev G (a : A) (i : Fin 4) : E → ℝ := (a i.succ : F)
private abbrev d (f : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ f x (b i)
private abbrev shift (s x : E) := x + s
private abbrev q (k : Fin 4) (h : ℝ) (f : E → ℝ) (x : E) :=
  (f (x + h • b k) - f x) / h

private def weak (V : Set E) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(m.restrict V)) =
      -(∫ x, u x * d φ j x ∂(m.restrict V))

private abbrev l2 (ν : Measure E) (f : E → ℝ) := (eLpNorm f 2 ν).toReal

private theorem scalar_inner (s t : ℝ) : inner ℝ s t = t * s := rfl

private theorem l2_sq {ν : Measure E} {f : E → ℝ} (hf : MemLp f 2 ν) :
    l2 ν f ^ 2 = ∫ x, (f x)^2 ∂ν := by
  unfold l2
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change inner ℝ ((hf.toLp f) x) ((hf.toLp f) x) = (f x)^2
  rw [hx, scalar_inner, pow_two]

private theorem l2_pair {ν : Measure E} {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ x, f x * g x ∂ν| ≤ l2 ν f * l2 ν g := by
  have he : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = f x * g x
    rw [hx,hy,scalar_inner,mul_comm]
  unfold l2
  rw [← he, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

private theorem l2_add {ν : Measure E} {f g : E → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    l2 ν (fun x => f x + g x) ≤ l2 ν f + l2 ν g := by
  have h : eLpNorm (fun x => f x + g x) 2 ν ≤ eLpNorm f 2 ν + eLpNorm g 2 ν :=
    eLpNorm_add_le (by norm_num)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩) h).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private theorem bounded_mul {ν : Measure E} {c f : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hc : AEStronglyMeasurable c ν) (habs : ∀ᵐ x ∂ν, |c x| ≤ C)
    (hf : MemLp f 2 ν) :
    MemLp (fun x => c x * f x) 2 ν ∧ l2 ν (fun x => c x * f x) ≤ C * l2 ν f := by
  have hN : ∀ᵐ x ∂ν, ‖c x * f x‖ ≤ C * ‖f x‖ := by
    filter_upwards [habs] with x hx
    rw [norm_mul, Real.norm_eq_abs (c x)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hm := hc.mul hf.aestronglyMeasurable
  have hLp : MemLp (fun x => c x * f x) 2 ν := by
    exact (hf.norm.const_mul C).mono' hm hN
  have hE := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hN 2
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hn
  exact ⟨hLp,hn⟩

private theorem weighted_pair {ν : Measure E} {c f g : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hc : AEStronglyMeasurable c ν) (habs : ∀ᵐ x ∂ν, |c x| ≤ C)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => c x * f x * g x) ν ∧
      |∫ x, c x * f x * g x ∂ν| ≤ C * l2 ν f * l2 ν g := by
  obtain ⟨hcf,hNorm⟩ := bounded_mul hC hc habs hf
  exact ⟨hcf.integrable_mul hg,(l2_pair hcf hg).trans
    (mul_le_mul_of_nonneg_right hNorm ENNReal.toReal_nonneg)⟩

private theorem norm_basis (i : Fin 4) : ‖b i‖ = 1 := by
  change ‖PiLp.single (β := fun _ : Fin 4 => ℝ) 2 i (1 : ℝ)‖ = 1
  rw [PiLp.norm_single, norm_one]

private theorem step_norm (k : Fin 4) (h : ℝ) : ‖h • b k‖ = |h| := by
  rw [norm_smul, Real.norm_eq_abs, norm_basis, mul_one]

private theorem translate_ball {r : ℝ} (k : Fin 4) (h : ℝ) {x : E}
    (hx : x ∈ ball r) : shift (h • b k) x ∈ ball (r+|h|) := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  exact (norm_add_le _ _).trans_lt (by rw [step_norm]; linarith)

private theorem ball_mono {r s : ℝ} (hrs : r ≤ s) : ball r ⊆ ball s :=
  Metric.ball_subset_ball hrs

private theorem q_mul (k : Fin 4) (h : ℝ) (f : E → ℝ) :
    q k h f = fun x => h⁻¹ * (f (shift (h • b k) x) - f x) :=
  funext fun _ => div_eq_inv_mul _ _

private theorem translated_memLp {f : E → ℝ} (hf : MemLp f 2 m) (v : E) :
    MemLp (f ∘ shift v) 2 m := by
  apply MemLp.comp_of_map _ (MeasurableEquiv.addRight v).measurable.aemeasurable
  change MemLp f 2 (Measure.map (shift v) m)
  rw [map_add_right_eq_self]
  exact hf

private theorem quotient_memLp {f : E → ℝ} (hf : MemLp f 2 m) (k : Fin 4) (h : ℝ) :
    MemLp (q k h f) 2 m := by
  rw [q_mul]
  exact ((translated_memLp hf (h • b k)).sub hf).const_mul h⁻¹

private theorem quotient_pair (k : Fin 4) (h : ℝ) {f φ : E → ℝ}
    (hf : MemLp f 2 m) (hφ : MemLp φ 2 m) :
    (∫ x, q k h f x * φ x ∂m) = ∫ x, f x * -q k (-h) φ x ∂m := by
  let v : E := h • b k
  let φback := φ ∘ shift (-v)
  have hLeft : (fun x => q k h f x * φ x) =
      fun x => h⁻¹ * (f (shift v x) * φ x - f x * φ x) := by
    rw [q_mul]
    funext x
    dsimp only [v]
    ring
  have hRight : (fun x => f x * -q k (-h) φ x) =
      fun x => h⁻¹ * (f x * φback x - f x * φ x) := by
    rw [q_mul]
    funext x
    dsimp only [φback, Function.comp_apply, v]
    rw [neg_smul,inv_neg]
    ring
  have hPair : (∫ x, f (shift v x) * φ x ∂m) = ∫ x, f x * φback x ∂m := by
    simpa only [φback, Function.comp_apply, shift, add_assoc, add_neg_cancel, add_zero] using
      (integral_add_right_eq_self (μ := m) (fun x => f x * φback x) v)
  have hL : Integrable (fun x => f (shift v x) * φ x) m :=
    (translated_memLp hf v).integrable_mul hφ
  have hR : Integrable (fun x => f x * φback x) m :=
    hf.integrable_mul (translated_memLp hφ (-v))
  have hS : Integrable (fun x => f x * φ x) m := hf.integrable_mul hφ
  rw [hLeft,hRight,integral_const_mul,integral_const_mul,integral_sub hL hS,integral_sub hR hS,hPair]

private theorem quotient_product (k : Fin 4) (h : ℝ) (hh : h ≠ 0) (f g : E → ℝ) (x : E) :
    q k h (fun y => f y * g y) x =
      f (shift (h • b k) x) * q k h g x + q k h f x * g x := by
  unfold q shift
  field_simp
  ring

private theorem zero_outside {φ : E → ℝ} {S : Set E} (h : tsupport φ ⊆ S)
    {x : E} (hx : x ∉ S) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h' => hx (h h'))

private theorem l2_supported {S : Set E} (hS : MeasurableSet S)
    {f : E → ℝ} (hf : ∀ x ∉ S, f x = 0) :
    l2 m f = l2 (m.restrict S) f := by
  have he : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx,hf x hx]
  unfold l2
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS,he]

private theorem weak_congr {V : Set E} {u u' : E → ℝ} {g g' : Fin 4 → E → ℝ}
    (hu : u =ᵐ[m.restrict V] u') (hg : ∀ i, g i =ᵐ[m.restrict V] g' i)
    (hw : weak V u g) : weak V u' g' := by
  intro φ hφ hc hs i
  have he₀ : (∫ x, u x * d φ i x ∂(m.restrict V)) =
      ∫ x, u' x * d φ i x ∂(m.restrict V) := integral_congr_ae (hu.mono fun x h =>
        congrArg (fun y => y * d φ i x) h)
  have he₁ : (∫ x, g i x * φ x ∂(m.restrict V)) =
      ∫ x, g' i x * φ x ∂(m.restrict V) := integral_congr_ae ((hg i).mono fun x h =>
        congrArg (fun y => y * φ x) h)
  rw [← he₀,← he₁]
  exact hw φ hφ hc hs i

private theorem weak_on_ball_of_global {u : E → ℝ} {g : Fin 4 → E → ℝ}
    (hw : weak univ u g) : weak (ball 1) u g := by
  intro φ hφ hc hs i
  have hd : tsupport (d φ i) ⊆ ball 1 := (tsupport_fderiv_apply_subset ℝ (b i)).trans hs
  have hL : ∀ x ∉ ball 1, g i x * φ x = 0 := fun x hx => by rw [zero_outside hs hx,mul_zero]
  have hR : ∀ x ∉ ball 1, u x * d φ i x = 0 := fun x hx => by rw [zero_outside hd hx,mul_zero]
  have h := hw φ hφ hc (subset_univ _) i
  rw [Measure.restrict_univ] at h
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hL).trans
    (h.trans (congrArg Neg.neg (setIntegral_eq_integral_of_forall_compl_eq_zero hR).symm))

private def jetOf (u : E → ℝ) (g : Fin 4 → E → ℝ)
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) : A :=
  WithLp.toLp 2 (Fin.cases (hu.toLp u) (fun i => (hg i).toLp (g i)))

private theorem jet_read (u : E → ℝ) (g : Fin 4 → E → ℝ)
    (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ) :
    X (jetOf u g hu hg) =ᵐ[μ] u ∧ ∀ i, G (jetOf u g hu hg) i =ᵐ[μ] g i :=
  ⟨hu.coeFn_toLp,fun i => (hg i).coeFn_toLp⟩

private theorem quotient_congr_local {f g : E → ℝ} (hfg : f =ᵐ[μ] g)
    (k : Fin 4) {h r : ℝ} (hr : r + |h| ≤ 1) (hr₀ : r ≤ 1) :
    q k h f =ᵐ[m.restrict (ball r)] q k h g := by
  have hGlobal := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hfg
  have hShift := (measurePreserving_add_right m (h • b k)).quasiMeasurePreserving.ae hGlobal
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  filter_upwards [hGlobal,hShift] with x hx hxs hBall
  have hb := ball_mono hr₀ hBall
  have hbs := ball_mono hr (translate_ball k h hBall)
  change (f (shift (h • b k) x) - f x)/h = (g (shift (h • b k) x) - g x)/h
  rw [hxs hbs,hx hb]

private theorem choose_cutoff :
    ∃ (χ : E → ℝ) (J : ℝ), 0 ≤ J ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball (1/2) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ ball (1/4), χ x = 1) ∧
      ∀ x ∈ ball (1/2), ∀ i, |d χ i x| ≤ J := by
  let ψ : ContDiffBump (0 : E) := ⟨1/4,3/8,by norm_num,by norm_num⟩
  have hDiff : ContDiff ℝ ∞ (ψ : E → ℝ) := ψ.contDiff
  have hD := hDiff.continuous_fderiv (by simp)
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0 : E) (1/2)).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨ψ,max 0 J,le_max_left _ _,hDiff,ψ.hasCompactSupport,?_,fun x => ⟨ψ.nonneg,ψ.le_one⟩,?_,?_⟩
  · rw [ψ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [ψ])
  · intro x hx
    exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · intro x hx i
    change ‖fderiv ℝ (ψ : E → ℝ) x (b i)‖ ≤ max 0 J
    calc
      _ ≤ ‖fderiv ℝ (ψ : E → ℝ) x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max 0 J := by rw [norm_basis,mul_one]; exact (hJ x (Metric.ball_subset_closedBall hx)).trans (le_max_right _ _)

run_cmd recordBoundary "ACTUAL_L2_HAAR_AND_CUTOFF_TOOLS"

private theorem l2_restrict_le {f : E → ℝ} (hf : MemLp f 2 m) (S : Set E) :
    l2 (m.restrict S) f ≤ l2 m f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem l2_repr (w : F) : l2 μ (w : E → ℝ) = ‖w‖ := (Lp.norm_def w).symm

private theorem forcing_quotient_bound
    (k : Fin 4) {h : ℝ} (hh : 0 < h) (hSmall : h < 1/8)
    {z : E → ℝ} {Z : Fin 4 → E → ℝ}
    (hz : MemLp z 2 m) (hZ : ∀ i, MemLp (Z i) 2 m) (hWeak : weak univ z Z)
    (hVsupp : tsupport (fun x => -q k (-h) z x) ⊆ ball (1/2+|h|))
    (hZzero : ∀ x ∉ ball (1/2), Z k x = 0) :
    l2 μ (fun x => -q k (-h) z x) ≤ l2 (m.restrict (ball (1/2))) (Z k) := by
  let R := ball (3/4)
  let v := fun x => -q k (-h) z x
  have hs : |(-h)| = h := by rw [abs_neg,abs_of_pos hh]
  have hv : MemLp v 2 m := (quotient_memLp hz k (-h)).neg
  have hVzero : ∀ x ∉ R, v x = 0 := fun x hx =>
    zero_outside (hVsupp.trans (ball_mono (by rw [abs_of_pos hh]; linarith))) hx
  let a := jetOf z Z (hz.restrict (ball 1)) (fun i => (hZ i).restrict (ball 1))
  have ha : X a =ᵐ[μ] z ∧ ∀ i, G a i =ᵐ[μ] Z i :=
    jet_read z Z (hz.restrict (ball 1)) (fun i => (hZ i).restrict (ball 1))
  obtain ⟨ha₀,haD⟩ := ha
  have hWa : weak (ball 1) (X a) (G a) :=
    weak_congr ha₀.symm (fun i => (haD i).symm) (weak_on_ball_of_global hWeak)
  have hEst :=
    OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm.the_same_weak_unit_ball_jet_controls_its_actual_difference_quotient
      (3/4) (by norm_num) (by norm_num) k (-h) (neg_ne_zero.mpr hh.ne') (by rw [hs]; linarith)
  have hStep := hEst.2 a hWa
  have he := quotient_congr_local ha₀ k (r := 3/4) (h := -h) (by rw [hs]; linarith) (by norm_num)
  change eLpNorm (q k (-h) (X a)) 2 (m.restrict R) ≤ eLpNorm (G a k) 2 μ at hStep
  rw [eLpNorm_congr_ae he, eLpNorm_congr_ae (haD k)] at hStep
  calc
    l2 μ v ≤ l2 m v := l2_restrict_le hv _
    _ = l2 (m.restrict R) v := l2_supported Metric.isOpen_ball.measurableSet hVzero
    _ = l2 (m.restrict R) (q k (-h) z) := by
      change l2 (m.restrict R) (-(q k (-h) z)) = _
      unfold l2
      rw [eLpNorm_neg]
    _ ≤ l2 μ (Z k) := ENNReal.toReal_mono ((hZ k).restrict (ball 1)).eLpNorm_ne_top hStep
    _ ≤ l2 m (Z k) := l2_restrict_le (hZ k) _
    _ = _ := l2_supported Metric.isOpen_ball.measurableSet hZzero

private theorem l2_local_le_ball {u : E → ℝ} (hu : MemLp u 2 μ) :
    l2 (m.restrict (ball (1/2))) u ≤ l2 μ u :=
  ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_mono (by norm_num)) le_rfl))

private theorem coefficient_continuousOn {D : E → Matrix (Fin 4) (Fin 4) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ ball 1, ∀ y ∈ ball 1, ∀ i j : Fin 4, |D x i j - D y i j| ≤ L * ‖x-y‖)
    (i j : Fin 4) : ContinuousOn (fun x => D x i j) (ball 1) := by
  apply (show LipschitzOnWith ⟨L,hL⟩ (fun x => D x i j) (ball 1) from
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq,dist_eq_norm]
      exact hLip x hx y hy i j).continuousOn

private theorem localized_flux_read
    {D : E → Matrix (Fin 4) (Fin 4) ℝ} (k : Fin 4) {h : ℝ} (hh : h ≠ 0)
    (hSmall : (1/2 : ℝ)+|h| ≤ 1) (g : E → ℝ) (i j : Fin 4) {x : E}
    (hx : x ∈ ball (1/2)) :
    q k h ((ball 1).indicator (fun y => D y i j * g y)) x =
      D (shift (h • b k) x) i j * q k h g x + q k h (fun y => D y i j) x * g x := by
  have hx₀ := ball_mono (by norm_num : (1/2 : ℝ) ≤ 1) hx
  have hxs := ball_mono hSmall (translate_ball k h hx)
  have he : q k h ((ball 1).indicator (fun y => D y i j * g y)) x =
      q k h (fun y => D y i j * g y) x := by
    unfold q
    change ((ball 1).indicator _ (shift (h • b k) x) - (ball 1).indicator _ x)/h = _
    rw [indicator_of_mem hxs,indicator_of_mem hx₀]
  rw [he,quotient_product k h hh]

private theorem coefficient_quotient_bound
    {D : E → Matrix (Fin 4) (Fin 4) ℝ} {L : ℝ}
    (hLip : ∀ x ∈ ball 1, ∀ y ∈ ball 1, ∀ i j : Fin 4, |D x i j - D y i j| ≤ L * ‖x-y‖)
    (k : Fin 4) {h : ℝ} (hh : 0 < h) (hr : (1/2 : ℝ)+|h| ≤ 1)
    {x : E} (hx : x ∈ ball (1/2)) (i j : Fin 4) :
    |q k h (fun y => D y i j) x| ≤ L := by
  have hxs := ball_mono hr (translate_ball k h hx)
  have hx₀ := ball_mono (by norm_num : (1/2 : ℝ) ≤ 1) hx
  have he := hLip (shift (h • b k) x) hxs x hx₀ i j
  change |D (x+h • b k) i j-D x i j| ≤ L * ‖x+h • b k-x‖ at he
  rw [add_sub_cancel_left,step_norm,abs_of_pos hh] at he
  unfold q
  rw [abs_div,abs_of_pos hh]
  exact (div_le_iff₀ hh).mpr he

run_cmd recordBoundary "ACTUAL_FORCING_DIRECTIONAL_BOUND"

private abbrev energySize (ν : Measure E) (s : Fin 4 → E → ℝ) :=
  Real.sqrt (∑ i : Fin 4, (l2 ν (s i))^2)

private theorem energy_component_le (ν : Measure E) (s : Fin 4 → E → ℝ) (i : Fin 4) :
    l2 ν (s i) ≤ energySize ν s := by
  have hs : (l2 ν (s i))^2 ≤ ∑ j : Fin 4, (l2 ν (s j))^2 :=
    Finset.single_le_sum (f := fun j => (l2 ν (s j))^2)
      (fun _ (_ : _ ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ i)
  have ht : (energySize ν s)^2 = ∑ j : Fin 4, (l2 ν (s j))^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (s i) 2 ν), Real.sqrt_nonneg (∑ j : Fin 4, (l2 ν (s j))^2)]

private abbrev errorLinear (L M J : ℝ) := 1 + 16 * (2*M*J+L)
private abbrev errorSquare (L J : ℝ) := 2*J + 16 * (2*J*L)
private abbrev energyConstant (c L M J : ℝ) := 1 + (errorLinear L M J + errorSquare L J) / c

private theorem sum_matrix_le (f : Fin 4 → Fin 4 → ℝ) (C : ℝ) (h : ∀ i j, f i j ≤ C) :
    (∑ i, ∑ j, f i j) ≤ 16 * C := by
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, C :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [Finset.sum_const]; ring

private theorem sum_matrix_ge_of_abs_le (f : Fin 4 → Fin 4 → ℝ) (C : ℝ)
    (h : ∀ i j, |f i j| ≤ C) : -(16 * C) ≤ (∑ i, ∑ j, f i j) := by
  have he := sum_matrix_le (fun i j => -f i j) C (fun i j => (neg_le_abs _).trans (h i j))
  simp only [Finset.sum_neg_distrib] at he
  linarith

private theorem absorb_energy {c L M J T N : ℝ} (hc : 0 < c)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hN : 0 ≤ N)
    (h : c*T^2 ≤ errorLinear L M J * T * N + errorSquare L J * N^2) :
    T ≤ energyConstant c L M J * N := by
  have hLinear : 0 ≤ errorLinear L M J := by unfold errorLinear; positivity
  have hSquare : 0 ≤ errorSquare L J := by unfold errorSquare; positivity
  have hPos : 0 ≤ (errorLinear L M J + errorSquare L J) / c :=
    div_nonneg (add_nonneg hLinear hSquare) hc.le
  by_cases hTN : T ≤ N
  · exact hTN.trans (le_mul_of_one_le_left hN (by unfold energyConstant; linarith))
  · have hNT := lt_of_not_ge hTN
    have hT' := hN.trans_lt hNT
    have hNN : N^2 ≤ T*N := by simpa only [pow_two] using
      mul_le_mul_of_nonneg_right hNT.le hN
    have hBound : (c*T)*T ≤ ((errorLinear L M J + errorSquare L J)*N)*T := by
      have hSq := mul_le_mul_of_nonneg_left hNN hSquare
      nlinarith
    have hDiv := (mul_le_mul_iff_left₀ hT').mp hBound
    have hCoeff : T ≤ ((errorLinear L M J + errorSquare L J)/c)*N := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm T c] using hDiv)
    exact hCoeff.trans (mul_le_mul_of_nonneg_right (by unfold energyConstant; linarith) hN)

private theorem local_energy
    (ν : Measure E) {c L M J N R : ℝ} (hc : 0 < c)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hN : 0 ≤ N)
    (χ u : E → ℝ) (χd g w : Fin 4 → E → ℝ)
    (D Q : Fin 4 → Fin 4 → E → ℝ)
    (hχm : AEStronglyMeasurable χ ν) (hχb : ∀ᵐ x ∂ν, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχdm : ∀ i, AEStronglyMeasurable (χd i) ν) (hχdb : ∀ i, ∀ᵐ x ∂ν, |χd i x| ≤ J)
    (hDm : ∀ i j, AEStronglyMeasurable (D i j) ν) (hDb : ∀ i j, ∀ᵐ x ∂ν, |D i j x| ≤ M)
    (hQm : ∀ i j, AEStronglyMeasurable (Q i j) ν) (hQb : ∀ i j, ∀ᵐ x ∂ν, |Q i j x| ≤ L)
    (hEll : ∀ᵐ x ∂ν, ∀ ξ : Fin 4 → ℝ, c * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, D i j x * ξ i * ξ j)
    (hu : MemLp u 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    (hs : ∀ i, MemLp (fun x => χ x * w i x) 2 ν)
    (huN : l2 ν u ≤ N) (hgN : ∀ i, l2 ν (g i) ≤ N)
    (hForce : |R| ≤ N * (energySize ν (fun i x => χ x * w i x) + 2*J*N))
    (hEq : (∑ i, ∑ j, ∫ x,
      (D i j x * w j x + Q i j x * g j x) *
        (χ x ^ 2 * w i x + 2*χ x*χd i x*u x) ∂ν) = R) :
    ∀ j, l2 ν (fun x => χ x * w j x) ≤ energyConstant c L M J * N := by
  let s := fun i x => χ x * w i x
  let T := energySize ν s
  have ht₀ : ∀ i, 0 ≤ l2 ν (s i) := fun _ => ENNReal.toReal_nonneg
  have ht : ∀ i, l2 ν (s i) ≤ T := energy_component_le ν s
  have hχAbs : ∀ᵐ x ∂ν, |χ x| ≤ 1 := hχb.mono fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  let p := fun i j x => D i j x * s i x * s j x
  let e₁ := fun i j x => 2 * D i j x * χd i x * s j x * u x
  let e₂ := fun i j x => χ x * Q i j x * g j x * s i x
  let e₃ := fun i j x => 2 * χ x * χd i x * Q i j x * g j x * u x
  have hp (i j : Fin 4) : Integrable (p i j) ν :=
    (weighted_pair hM (hDm i j) (hDb i j) (hs i) (hs j)).1
  have h₁ (i j : Fin 4) : Integrable (e₁ i j) ν ∧
      |∫ x, e₁ i j x ∂ν| ≤ (2*M*J)*T*N := by
    have hm : AEStronglyMeasurable (fun x => 2 * D i j x * χd i x) ν :=
      (aestronglyMeasurable_const.mul (hDm i j)).mul (hχdm i)
    have hB : ∀ᵐ x ∂ν, |2 * D i j x * χd i x| ≤ 2*M*J := by
      filter_upwards [hDb i j,hχdb i] with x hD hd
      calc
        _ = 2 * |D i j x| * |χd i x| := by simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        _ ≤ _ := by gcongr
    have h := weighted_pair (by positivity) hm hB (hs j) hu
    refine ⟨h.1,h.2.trans ?_⟩
    gcongr
    exact ht j
  have h₂ (i j : Fin 4) : Integrable (e₂ i j) ν ∧
      |∫ x, e₂ i j x ∂ν| ≤ L*T*N := by
    have hm := hχm.mul (hQm i j)
    have hB : ∀ᵐ x ∂ν, |χ x * Q i j x| ≤ L := by
      filter_upwards [hχAbs,hQb i j] with x hχ hQ
      rw [abs_mul]
      exact (mul_le_mul hχ hQ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h := weighted_pair hL hm hB (hg j) (hs i)
    refine ⟨h.1,h.2.trans ?_⟩
    calc
      L * l2 ν (g j) * l2 ν (s i) ≤ L * N * T := by
        gcongr
        · exact hgN j
        · exact ht i
      _ = _ := by ring
  have h₃ (i j : Fin 4) : Integrable (e₃ i j) ν ∧
      |∫ x, e₃ i j x ∂ν| ≤ (2*J*L)*N^2 := by
    have hm : AEStronglyMeasurable (fun x => 2 * χ x * χd i x * Q i j x) ν :=
      ((aestronglyMeasurable_const.mul hχm).mul (hχdm i)).mul (hQm i j)
    have hB : ∀ᵐ x ∂ν, |2 * χ x * χd i x * Q i j x| ≤ 2*J*L := by
      filter_upwards [hχAbs,hχdb i,hQb i j] with x hχ hd hQ
      calc
        _ = 2 * |χ x| * |χd i x| * |Q i j x| :=
          by simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        _ ≤ (2*1*J)*L := by gcongr
        _ = _ := by ring
    have h := weighted_pair (by positivity) hm hB (hg j) hu
    refine ⟨h.1,h.2.trans ?_⟩
    rw [pow_two,← mul_assoc]
    gcongr
    exact hgN j
  have hLower : c*T^2 ≤ ∑ i, ∑ j, ∫ x, p i j x ∂ν := by
    have hsI (i : Fin 4) : Integrable (fun x => (s i x)^2) ν := (hs i).integrable_sq
    have hEqL : (∫ x, c * (∑ i, (s i x)^2) ∂ν) = c*T^2 := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hsI i)]
      congr 1
      calc
        _ = ∑ i : Fin 4, (l2 ν (s i))^2 :=
          Finset.sum_congr rfl fun i _ => (l2_sq (hs i)).symm
        _ = T^2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hEqR : (∫ x, ∑ i, ∑ j, p i j x ∂ν) =
        ∑ i, ∑ j, ∫ x, p i j x ∂ν := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hp i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hp i j)
    rw [← hEqL,← hEqR]
    apply integral_mono_ae
      ((integrable_finsetSum Finset.univ (fun i _ => hsI i)).const_mul c)
      (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hp i j)))
    filter_upwards [hEll] with x hx
    exact hx (fun i => s i x)
  have hParts (i j : Fin 4) : (∫ x,
      (D i j x * w j x + Q i j x * g j x) *
        (χ x ^ 2 * w i x + 2*χ x*χd i x*u x) ∂ν) =
      (∫ x, p i j x ∂ν) + (∫ x, e₁ i j x ∂ν) + (∫ x, e₂ i j x ∂ν) + (∫ x, e₃ i j x ∂ν) := by
    have he : (fun x => (D i j x * w j x + Q i j x * g j x) *
        (χ x ^ 2 * w i x + 2*χ x*χd i x*u x)) =
        fun x => p i j x + e₁ i j x + e₂ i j x + e₃ i j x := by
      funext x
      dsimp only [p,e₁,e₂,e₃,s]
      ring
    have hpe : Integrable (fun x => p i j x + e₁ i j x) ν := (hp i j).add (h₁ i j).1
    have hpe' : Integrable (fun x => p i j x + e₁ i j x + e₂ i j x) ν := hpe.add (h₂ i j).1
    rw [he,integral_add hpe' (h₃ i j).1,integral_add hpe (h₂ i j).1,
      integral_add (hp i j) (h₁ i j).1]
  have hE₁ := sum_matrix_ge_of_abs_le (fun i j => ∫ x, e₁ i j x ∂ν)
    (2*M*J*T*N) (fun i j => (h₁ i j).2)
  have hE₂ := sum_matrix_ge_of_abs_le (fun i j => ∫ x, e₂ i j x ∂ν)
    (L*T*N) (fun i j => (h₂ i j).2)
  have hE₃ := sum_matrix_ge_of_abs_le (fun i j => ∫ x, e₃ i j x ∂ν)
    (2*J*L*N^2) (fun i j => (h₃ i j).2)
  have hR : R ≤ N * (T + 2*J*N) := (le_abs_self _).trans hForce
  simp_rw [hParts,Finset.sum_add_distrib] at hEq
  have hEx : c*T^2 ≤ errorLinear L M J * T*N + errorSquare L J * N^2 := by
    unfold errorLinear errorSquare
    nlinarith only [hLower,hE₁,hE₂,hE₃,hEq,hR]
  exact fun j => (ht j).trans (absorb_energy hc hL hM hJ hN hEx)

run_cmd recordBoundary "ACTUAL_MATRIX_ENERGY_AND_QUADRATIC_ABSORPTION"

private theorem prove_with_actual_cutoff_jet (getTest :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let q := fun (i : Fin 4) (h : ℝ) (f : E4 → ℝ) (x : E4) =>
    (f (x + h • b i) - f x) / h;
  let W := fun (V : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict V)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict V));
  ∀ (a : A), W B ((a 0 : F) : E4 → ℝ) (fun j => ((a j.succ : F) : E4 → ℝ)) →
  ∀ (r : ℝ), 0 < r → r < 1 →
    let U := Metric.ball (0 : E4) r;
    ∀ (k : Fin 4) (h : ℝ), h ≠ 0 → r + |h| < 1 →
      ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
        let u := ((a 0 : F) : E4 → ℝ);
        let g := fun j : Fin 4 => ((a j.succ : F) : E4 → ℝ);
        let z := fun x : E4 => χ x ^ 2 * q k h u x;
        let Z := fun (j : Fin 4) (x : E4) =>
          χ x ^ 2 * q k h (g j) x + 2 * χ x * d χ j x * q k h u x;
        let v := fun x : E4 => -q k (-h) z x;
        let V := fun (j : Fin 4) (x : E4) => -q k (-h) (Z j) x;
        MemLp (q k h u) 2 (m.restrict U) ∧
        (∀ j : Fin 4, MemLp (q k h (g j)) 2 (m.restrict U)) ∧
        W U (q k h u) (fun j => q k h (g j)) ∧
        MemLp z 2 m ∧ (∀ j : Fin 4, MemLp (Z j) 2 m) ∧ W Set.univ z Z ∧
        MemLp v 2 m ∧ (∀ j : Fin 4, MemLp (V j) 2 m) ∧ W Set.univ v V ∧
        tsupport v ⊆ Metric.ball (0 : E4) (r + |h|) ∧
        (∀ j : Fin 4, tsupport (V j) ⊆ Metric.ball (0 : E4) (r + |h|)) ∧
        W B v V) :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let q := fun (i : Fin 4) (h : ℝ) (f : E4 → ℝ) (x : E4) =>
    (f (x + h • b i) - f x) / h;
  let W := fun (V : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict V)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict V));
  let X := fun (a : A) => ((a 0 : F) : E4 → ℝ);
  let G := fun (a : A) (j : Fin 4) => ((a j.succ : F) : E4 → ℝ);
  let K := Metric.ball (0 : E4) (3/4);
  let U := Metric.ball (0 : E4) (1/4);
  let ν := m.restrict U;
  ∀ (coercivity L M : ℝ), 0 < coercivity → 0 ≤ L → 0 ≤ M →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ x ∈ B, ∀ i j : Fin 4, |D x i j| ≤ M) →
        (∀ x ∈ B, ∀ y ∈ B, ∀ i j : Fin 4, |D x i j - D y i j| ≤ L * ‖x-y‖) →
        (∀ x ∈ B, ∀ ξ : Fin 4 → ℝ,
          coercivity * (∑ i : Fin 4, (ξ i)^2) ≤
            ∑ i : Fin 4, ∑ j : Fin 4, ξ i * D x i j * ξ j) →
        ∀ (u : A) (f : F), W B (X u) (G u) →
          (∀ v : A, W B (X v) (G v) →
            (∀ᵐ x : E4 ∂μ, x ∉ K → X v x = 0) →
            (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4,
              D x i j * G u j x * G v i x ∂μ) =
              -(∫ x : E4, f x * X v x ∂μ)) →
          ∀ (k j : Fin 4) (h : ℝ), 0 < h → h < 1/8 →
            MemLp (q k h (G u j)) 2 ν ∧
            eLpNorm (q k h (G u j)) 2 ν ≤
              ENNReal.ofReal (C * (‖f‖ + ∑ i : Fin 4, ‖u i.succ‖)) := by
  intro E4 basis B₀ m₀ μ₀ F₀ A₀ d₀ q₀ W₀ X₀ G₀ K₀ U₀ ν₀ c L M hc hL hM
  obtain ⟨χ,J,hJ,hχ,hχK,hχs,hχb,hχone,hχd⟩ := choose_cutoff
  have hC : 0 < energyConstant c L M J := by
    unfold energyConstant errorLinear errorSquare
    positivity
  refine ⟨energyConstant c L M J,hC,?_⟩
  intro D hDb hDL hEll a f ha hWeakEq k j h hh hSmall
  change weak (ball 1) (X a) (G a) at ha
  let U := ball (1/2)
  let ν := m.restrict U
  let uδ := q k h (X a)
  let gδ := fun i => q k h (G a i)
  let s := fun i x => χ x * gδ i x
  let z := fun x => χ x ^ 2 * uδ x
  let Z := fun i x => χ x ^ 2 * gδ i x + 2*χ x*d χ i x*uδ x
  let v := fun x => -q k (-h) z x
  let V := fun i x => -q k (-h) (Z i) x
  have hStep : (1/2 : ℝ) + |h| < 1 := by rw [abs_of_pos hh]; linarith
  obtain ⟨huδ,hgδ,_,hz,hZ,hWeakZ,hv,hV,_,hvs,_,hWV⟩ :=
    getTest a ha (1/2) (by norm_num) (by norm_num) k h hh.ne' hStep χ hχ hχK hχs
  have hvμ : MemLp v 2 μ := hv.restrict (ball 1)
  have hVμ (i : Fin 4) : MemLp (V i) 2 μ := (hV i).restrict (ball 1)
  let test := jetOf v V hvμ hVμ
  have hRead : X test =ᵐ[μ] v ∧ ∀ i, G test i =ᵐ[μ] V i := jet_read v V hvμ hVμ
  obtain ⟨hRead0,hReadD⟩ := hRead
  have hWeakTest : weak (ball 1) (X test) (G test) :=
    weak_congr hRead0.symm (fun i => (hReadD i).symm) hWV
  have hSupport : ∀ᵐ x ∂μ, x ∉ ball (3/4) → X test x = 0 := by
    have hs : tsupport v ⊆ ball (3/4) :=
      hvs.trans (ball_mono (by rw [abs_of_pos hh]; linarith))
    exact hRead0.mono fun _ hx hnot => hx.trans (zero_outside hs hnot)
  have hIntegral := hWeakEq test hWeakTest hSupport
  have hUs : U ⊆ ball 1 := ball_mono (by norm_num)
  have hShiftU (x : E) (hx : x ∈ U) : shift (h • b k) x ∈ ball 1 :=
    ball_mono hStep.le (translate_ball k h hx)
  have hAEU : ∀ᵐ x ∂ν, x ∈ U := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hνμ : ν ≤ μ := Measure.restrict_mono hUs le_rfl
  have hgμ (i : Fin 4) : MemLp (G a i) 2 μ := Lp.memLp (a i.succ)
  have hgν (i : Fin 4) : MemLp (G a i) 2 ν := (hgμ i).mono_measure hνμ
  have hf : MemLp (f : E → ℝ) 2 μ := Lp.memLp f
  let N := ‖f‖ + ∑ i : Fin 4, ‖a i.succ‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hn (i : Fin 4) : ‖a i.succ‖ ≤ N := by
    exact (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => norm_nonneg (a i.succ))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg f))
  have hfn : l2 μ (f : E → ℝ) ≤ N := (l2_repr f).le.trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hgn (i : Fin 4) : l2 ν (G a i) ≤ N :=
    (l2_local_le_ball (hgμ i)).trans ((l2_repr (a i.succ)).le.trans (hn i))
  have huδN : l2 ν uδ ≤ N := by
    have hB958 :=
      OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm.the_same_weak_unit_ball_jet_controls_its_actual_difference_quotient
        (1/2) (by norm_num) (by norm_num) k h hh.ne' (by linarith)
    have hBound : eLpNorm uδ 2 ν ≤ eLpNorm (G a k) 2 μ := hB958.2 a ha
    exact (ENNReal.toReal_mono (hgμ k).eLpNorm_ne_top hBound).trans ((l2_repr (a k.succ)).le.trans (hn k))
  have hχa : ∀ᵐ x ∂ν, |χ x| ≤ 1 :=
    Eventually.of_forall fun x => (abs_of_nonneg (hχb x).1).trans_le (hχb x).2
  have hχm : AEStronglyMeasurable χ ν := hχ.continuous.aestronglyMeasurable
  have hχdm (i : Fin 4) : AEStronglyMeasurable (d χ i) ν :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hs (i : Fin 4) : MemLp (s i) 2 ν := (bounded_mul zero_le_one hχm hχa (hgδ i)).1
  let T := energySize ν s
  have hZzero (i : Fin 4) : ∀ x ∉ U, Z i x = 0 := fun x hx => by
    have hχzero := zero_outside hχs hx
    dsimp only [Z]
    rw [hχzero]
    ring
  have hVBound : l2 μ v ≤ T + 2*J*N := by
    have hZBound : l2 ν (Z k) ≤ T + 2*J*N := by
      have hCoeffMeas : AEStronglyMeasurable (fun x => 2*χ x*d χ k x) ν :=
        (aestronglyMeasurable_const.mul hχm).mul (hχdm k)
      have hCoeff : ∀ᵐ x ∂ν, |2*χ x*d χ k x| ≤ 2*J := by
        filter_upwards [hAEU,hχa] with x hx hχx
        have hd := hχd x hx k
        calc
          _ = 2 * |χ x| * |d χ k x| := by simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          _ ≤ 2*1*J := by gcongr
          _ = _ := by ring
      obtain ⟨hFirst,hFirstNorm⟩ := bounded_mul zero_le_one hχm hχa (hs k)
      obtain ⟨hSecond,hSecondNorm⟩ := bounded_mul (by positivity) hCoeffMeas hCoeff huδ
      have hDecomp : Z k = fun x => χ x*s k x + (2*χ x*d χ k x)*uδ x := by
        funext x
        dsimp only [Z,s]
        ring
      rw [hDecomp]
      exact (l2_add hFirst hSecond).trans
        (add_le_add (hFirstNorm.trans (by rw [one_mul]; exact energy_component_le ν s k))
          (hSecondNorm.trans (mul_le_mul_of_nonneg_left huδN (by positivity))))
    exact (forcing_quotient_bound k hh hSmall hz hZ hWeakZ hvs (hZzero k)).trans hZBound
  let rhs := -(∫ x, f x * v x ∂μ)
  have hForce : |rhs| ≤ N*(T+2*J*N) := by
    unfold rhs
    rw [abs_neg]
    exact (l2_pair hf hvμ).trans (mul_le_mul hfn hVBound ENNReal.toReal_nonneg hN)
  let D₁ := fun i j x => D (shift (h • b k) x) i j
  let Q := fun i j => q k h (fun x => D x i j)
  have hDc (i j : Fin 4) : ContinuousOn (fun x => D x i j) (ball 1) :=
    coefficient_continuousOn hL hDL i j
  have hD₁c (i j : Fin 4) : ContinuousOn (D₁ i j) U :=
    (hDc i j).comp (continuous_id.add continuous_const).continuousOn hShiftU
  have hD₁m (i j : Fin 4) : AEStronglyMeasurable (D₁ i j) ν :=
    (hD₁c i j).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hQm (i j : Fin 4) : AEStronglyMeasurable (Q i j) ν :=
    (((hD₁c i j).sub ((hDc i j).mono hUs)).div_const h).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet
  have hD₁b (i j : Fin 4) : ∀ᵐ x ∂ν, |D₁ i j x| ≤ M :=
    hAEU.mono fun x hx => hDb _ (hShiftU x hx) i j
  have hQb (i j : Fin 4) : ∀ᵐ x ∂ν, |Q i j x| ≤ L :=
    hAEU.mono fun x hx => coefficient_quotient_bound hDL k hh hStep.le hx i j
  have hEll₁ : ∀ᵐ x ∂ν, ∀ ξ : Fin 4 → ℝ,
      c * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, D₁ i j x * ξ i * ξ j := by
    filter_upwards [hAEU] with x hx
    intro ξ
    convert hEll _ (hShiftU x hx) ξ using 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      dsimp only [D₁]
      ring
  let flux := fun i j => (ball 1).indicator (fun x => D x i j * G a j x)
  have hFlux (i j : Fin 4) : MemLp (flux i j) 2 m :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).2
      (bounded_mul hM ((hDc i j).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => hDb x hx i j) (hgμ j)).1
  have hTransport (i j : Fin 4) :
      (∫ x, D x i j * G a j x * G test i x ∂μ) =
        ∫ x, (D₁ i j x * gδ j x + Q i j x * G a j x) * Z i x ∂ν := by
    calc
      _ = ∫ x, D x i j * G a j x * V i x ∂μ := integral_congr_ae
        ((hReadD i).mono fun x hx => congrArg (fun y => D x i j * G a j x * y) hx)
      _ = ∫ x, flux i j x * V i x ∂m := by
        change (∫ x in ball 1, D x i j * G a j x * V i x ∂m) = _
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change (ball 1).indicator (fun y => D y i j * G a j y * V i y) x =
          (ball 1).indicator (fun y => D y i j * G a j y) x * V i x
        by_cases hx : x ∈ ball 1
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx,zero_mul]
      _ = ∫ x, q k h (flux i j) x * Z i x ∂m :=
        (quotient_pair k h (hFlux i j) (hZ i)).symm
      _ = ∫ x, q k h (flux i j) x * Z i x ∂ν :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hZzero i x hx))).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hAEU] with x hx
        exact congrArg (· * Z i x) (localized_flux_read k hh.ne' hStep.le (G a j) i j hx)
  have hBalance : (∑ i, ∑ j, ∫ x,
      (D₁ i j x*gδ j x+Q i j x*G a j x)*(χ x^2*gδ i x+2*χ x*d χ i x*uδ x) ∂ν) = rhs := by
    calc
      _ = ∑ i, ∑ j, ∫ x, D x i j * G a j x * G test i x ∂μ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hTransport i j).symm
      _ = -(∫ x, f x * X test x ∂μ) := hIntegral
      _ = rhs := congrArg Neg.neg (integral_congr_ae
        (hRead0.mono fun x hx => congrArg (f x * ·) hx))
  have hFinal := local_energy ν hc hL hM hJ hN χ uδ (d χ) (G a) gδ D₁ Q hχm
    (Eventually.of_forall hχb) hχdm (fun i => hAEU.mono fun x hx => hχd x hx i)
    hD₁m hD₁b hQm hQb hEll₁ huδ hgν hs huδN hgn hForce hBalance j
  have hSmallU : m.restrict (ball (1/4)) ≤ ν :=
    Measure.restrict_mono (ball_mono (by norm_num)) le_rfl
  have hCutEq : gδ j =ᵐ[m.restrict (ball (1/4))] s j := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change gδ j x = χ x * gδ j x
    rw [hχone x hx,one_mul]
  change MemLp (gδ j) 2 (m.restrict (ball (1/4))) ∧
    eLpNorm (gδ j) 2 (m.restrict (ball (1/4))) ≤ ENNReal.ofReal (energyConstant c L M J * N)
  refine ⟨(hgδ j).mono_measure hSmallU,?_⟩
  rw [eLpNorm_congr_ae hCutEq]
  calc
    _ ≤ eLpNorm (s j) 2 ν := eLpNorm_mono_measure _ hSmallU
    _ = ENNReal.ofReal (l2 ν (s j)) := (ENNReal.ofReal_toReal (hs j).eLpNorm_ne_top).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hFinal

run_cmd recordBoundary "ACTUAL_WEAK_TEST_AND_LOCAL_GRADIENT_ESTIMATE"


theorem the_same_weak_solution_has_bounded_actual_gradient_difference_quotients :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let q := fun (i : Fin 4) (h : ℝ) (f : E4 → ℝ) (x : E4) =>
    (f (x + h • b i) - f x) / h;
  let W := fun (V : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict V)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict V));
  let X := fun (a : A) => ((a 0 : F) : E4 → ℝ);
  let G := fun (a : A) (j : Fin 4) => ((a j.succ : F) : E4 → ℝ);
  let K := Metric.ball (0 : E4) (3/4);
  let U := Metric.ball (0 : E4) (1/4);
  let ν := m.restrict U;
  ∀ (coercivity L M : ℝ), 0 < coercivity → 0 ≤ L → 0 ≤ M →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ x ∈ B, ∀ i j : Fin 4, |D x i j| ≤ M) →
        (∀ x ∈ B, ∀ y ∈ B, ∀ i j : Fin 4, |D x i j - D y i j| ≤ L * ‖x-y‖) →
        (∀ x ∈ B, ∀ ξ : Fin 4 → ℝ,
          coercivity * (∑ i : Fin 4, (ξ i)^2) ≤
            ∑ i : Fin 4, ∑ j : Fin 4, ξ i * D x i j * ξ j) →
        ∀ (u : A) (f : F), W B (X u) (G u) →
          (∀ v : A, W B (X v) (G v) →
            (∀ᵐ x : E4 ∂μ, x ∉ K → X v x = 0) →
            (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4,
              D x i j * G u j x * G v i x ∂μ) =
              -(∫ x : E4, f x * X v x ∂μ)) →
          ∀ (k j : Fin 4) (h : ℝ), 0 < h → h < 1/8 →
            MemLp (q k h (G u j)) 2 ν ∧
            eLpNorm (q k h (G u j)) 2 ν ≤
              ENNReal.ofReal (C * (‖f‖ + ∑ i : Fin 4, ‖u i.succ‖)) :=
  prove_with_actual_cutoff_jet
    OriginalWeakBallHasTheActualEllipticDifferenceQuotientTestJet.the_original_elliptic_cutoff_difference_quotient_is_an_actual_weak_test_jet

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationBoundsItsActualGradientDifferences
