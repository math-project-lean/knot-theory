import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped ContDiff
set_option maxHeartbeats 46000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs

section Estimates

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

-- We estimate on the entire compact cylinder, before choosing a graph.
-- Differentiability is taken on the surrounding open set, even at boundary points.
private theorem smooth_on_compact_convex
    {U S : Set E} (ho : IsOpen U) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : S ⊆ U)
    {f : E → G} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z ∈ S, ‖f z‖ ≤ C) ∧
      (∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ C) ∧
      (∀ z ∈ S, ∀ w ∈ S, ‖f z - f w‖ ≤ C * ‖z - w‖) ∧
      (∀ z ∈ S, ∀ w ∈ S,
        ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ C * ‖z - w‖) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen ho (by simp)
  have hdd := hd.continuousOn_fderiv_of_isOpen ho (by simp)
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hs)
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (hd.continuousOn.mono hs)
  obtain ⟨c, hc'⟩ := hc.exists_bound_of_continuousOn (hdd.mono hs)
  let C := max 1 (max a (max b c))
  have h1 : 1 ≤ C := le_max_left _ _
  have habc : max a (max b c) ≤ C := le_max_right _ _
  have hbc : max b c ≤ C := (le_max_right _ _).trans habc
  have ha' : a ≤ C := (le_max_left _ _).trans habc
  have hb' : b ≤ C := (le_max_left _ _).trans hbc
  have hc'' : c ≤ C := (le_max_right _ _).trans hbc
  have hf' : ∀ z ∈ S, DifferentiableAt ℝ f z := by
    intro z hz
    exact (hf.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hs hz))
  have hd' : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z := by
    intro z hz
    exact (hd.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hs hz))
  have db : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ C :=
    fun z hz => (hb z hz).trans hb'
  have ddb : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C :=
    fun z hz => (hc' z hz).trans hc''
  refine ⟨C, lt_of_lt_of_le zero_lt_one h1, fun z hz => (ha z hz).trans ha',
    db, ?_, ?_⟩
  · intro z hz w hw
    exact hv.norm_image_sub_le_of_norm_fderiv_le hf' db hw hz
  · intro z hz w hw
    exact hv.norm_image_sub_le_of_norm_fderiv_le hd' ddb hw hz

-- The factor controlling the first coordinate is uniform as p approaches
-- either endpoint. At distance zero the nonnegative exponent suffices.
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem graph_increment
    {K : Set E} (hk : IsCompact K)
    {p L : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {a b : F} (hu : ‖a - b‖ ≤ L * dist x y ^ p) :
    ‖(x, a) - (y, b)‖ ≤ max (max 1 (Metric.diam K)) L * dist x y ^ p := by
  let D := max 1 (Metric.diam K)
  have hd : 0 ≤ dist x y := dist_nonneg
  have hr : 0 ≤ dist x y ^ p := Real.rpow_nonneg hd _
  have h1 : 1 ≤ D := le_max_left _ _
  have hbase : dist x y ≤ D * dist x y ^ p := by
    rcases le_total (dist x y) 1 with hsmall | hlarge
    · have hpow := Real.rpow_le_rpow_of_exponent_ge' hd hsmall hp.le hp'
      rw [Real.rpow_one] at hpow
      exact hpow.trans (le_mul_of_one_le_left hr h1)
    · have hdiam := Metric.dist_le_diam_of_mem hk.isBounded hx hy
      have hbound : dist x y ≤ D := hdiam.trans (le_max_right _ _)
      exact hbound.trans (le_mul_of_one_le_right (zero_le_one.trans h1)
        (Real.one_le_rpow hlarge hp.le))
  change max ‖x - y‖ ‖a - b‖ ≤ max D L * dist x y ^ p
  rw [← dist_eq_norm]
  exact max_le
    (hbase.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr))
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr))

-- The identity summand cancels in differences of graph differentials.
private theorem graph_operator
    {L : ℝ} {A : E →L[ℝ] F} (ha : ‖A‖ ≤ L) :
    ‖(ContinuousLinearMap.id ℝ E).prod A‖ ≤ max 1 L ∧
    ∀ T : E →L[ℝ] F,
      ‖(ContinuousLinearMap.id ℝ E).prod A -
        (ContinuousLinearMap.id ℝ E).prod T‖ ≤ ‖A - T‖ := by
  have h1 : (1 : ℝ) ≤ max 1 L := le_max_left _ _
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h1)
    intro z
    change max ‖z‖ ‖A z‖ ≤ max 1 L * ‖z‖
    refine max_le (le_mul_of_one_le_left (norm_nonneg _) h1) ?_
    exact (A.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (ha.trans (le_max_right _ _)) (norm_nonneg _))
  · intro T
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change max ‖z - z‖ ‖A z - T z‖ ≤ ‖A - T‖ * ‖z‖
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    exact (A - T).le_opNorm z

private theorem composition_increment
    {A B : F →L[ℝ] G} {R T : E →L[ℝ] F}
    {C D H L r : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (hAB : ‖A - B‖ ≤ C * D * r) (hB : ‖B‖ ≤ C)
    (hR : ‖R‖ ≤ H) (hRT : ‖R - T‖ ≤ L * r) :
    ‖A.comp R - B.comp T‖ ≤ (C * D * H + C * L) * r := by
  have splitMap :
      A.comp R - B.comp T = (A - B).comp R + B.comp (R - T) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]
  have first : ‖(A - B).comp R‖ ≤ C * D * r * H := by
    refine ((A - B).opNorm_comp_le R).trans ?_
    exact mul_le_mul hAB hR (norm_nonneg _) (mul_nonneg (mul_nonneg hc hd) hr)
  have second : ‖B.comp (R - T)‖ ≤ C * (L * r) := by
    refine (B.opNorm_comp_le (R - T)).trans ?_
    exact mul_le_mul hB hRT (norm_nonneg _) hc
  rw [splitMap]
  calc
    _ ≤ ‖(A - B).comp R‖ + ‖B.comp (R - T)‖ := norm_add_le _ _
    _ ≤ C * D * r * H + C * (L * r) := add_le_add first second
    _ = _ := by ring

private theorem differentiate_graph
    {P : E × F → G} {u : E → F} {x : E}
    (hp : DifferentiableAt ℝ P (x, u x))
    (hu : HasFDerivAt u (fderiv ℝ u x) x) :
    HasFDerivAt (fun y => P (y, u y))
      ((fderiv ℝ P (x, u x)).comp
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x))) x := by
  have hg : HasFDerivAt (fun y => (y, u y))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x)) x :=
    (hasFDerivAt_id x).prodMk hu
  exact hp.hasFDerivAt.comp x hg

end Estimates

theorem one_compact_graph_estimate_controls_the_value_the_holder_increment_and_the_actual_derivative_of_a_smooth_read :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (P : E × F → G), ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) →
    ∀ (L : ℝ), 0 ≤ L → ∃ B : ℝ, 0 < B ∧
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (u : E → F), (∀ x ∈ K, ‖u x‖ ≤ L) →
      let v := fun x => P (x, u x)
      (∀ x ∈ K, ‖v x‖ ≤ B) ∧
      ((∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ L * dist x y ^ p) →
        (∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ B * dist x y ^ p) ∧
        ((∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ L) →
         (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ p) →
         (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧
           fderiv ℝ v x = (fderiv ℝ P (x,u x)).comp
             ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x)) ∧ ‖fderiv ℝ v x‖ ≤ B) ∧
         ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ B * dist x y ^ p)) := by
  intro E F _ _ _ _ G _ _ _ Ω K ho hk hv hs P hP L hL
  let : ProperSpace F := FiniteDimensional.proper_real F
  let S := K ×ˢ Metric.closedBall (0 : F) L
  let U := Ω ×ˢ (Set.univ : Set F)
  have hopen : IsOpen U := ho.prod isOpen_univ
  have hcompact : IsCompact S :=
    hk.prod (isCompact_closedBall (0 : F) L)
  have hconv : Convex ℝ S :=
    hv.prod (convex_closedBall (0 : F) L)
  have hsub : S ⊆ U := by
    intro z hz
    exact ⟨hs hz.1, Set.mem_univ _⟩
  obtain ⟨C, hc, hb, hdb, hi, hdi⟩ :=
    smooth_on_compact_convex hopen hcompact hconv hsub hP
  let D := max (max 1 (Metric.diam K)) L
  let H := max 1 L
  have hd : 0 ≤ D := hL.trans (le_max_right _ _)
  -- Four estimates, including the two contributions to the last one.
  let B := max (max C (C * D)) (max (C * H) (C * D * H + C * L))
  have hleft : max C (C * D) ≤ B := le_max_left _ _
  have hright : max (C * H) (C * D * H + C * L) ≤ B := le_max_right _ _
  have hval : C ≤ B := (le_max_left _ _).trans hleft
  have hinc : C * D ≤ B := (le_max_right _ _).trans hleft
  have hdval : C * H ≤ B := (le_max_left _ _).trans hright
  have hdinc : C * D * H + C * L ≤ B := (le_max_right _ _).trans hright
  refine ⟨B, hc.trans_le hval, ?_⟩
  intro p hp hp' u hu
  let g := fun x => (x, u x)
  let v := fun x => P (x, u x)
  have hg : ∀ x ∈ K, g x ∈ S := by
    intro x hx
    refine ⟨hx, ?_⟩
    change u x ∈ Metric.closedBall (0 : F) L
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu x hx
  constructor
  · intro x hx
    exact (hb (g x) (hg x hx)).trans hval
  intro hholder
  have hginc : ∀ x ∈ K, ∀ y ∈ K,
      ‖g x - g y‖ ≤ D * dist x y ^ p := by
    intro x hx y hy
    exact graph_increment hk hp hp' hx hy (hholder x hx y hy)
  have hscaled : ∀ x ∈ K, ∀ y ∈ K,
      C * ‖g x - g y‖ ≤ C * D * dist x y ^ p := by
    intro x hx y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hginc x hx y hy) hc.le
  constructor
  · intro x hx y hy
    have hxy := hi (g x) (hg x hx) (g y) (hg y hy)
    exact (hxy.trans (hscaled x hx y hy)).trans
      (mul_le_mul_of_nonneg_right hinc (Real.rpow_nonneg dist_nonneg _))
  intro hdu hdholder
  let R := fun x => (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x)
  have hR : ∀ x ∈ K, ‖R x‖ ≤ H := by
    intro x hx
    exact (graph_operator (hdu x hx).2).1
  have chain : ∀ x ∈ K, HasFDerivAt v ((fderiv ℝ P (g x)).comp (R x)) x := by
    intro x hx
    have hpx : DifferentiableAt ℝ P (x, u x) :=
      (hP.differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds (hsub (hg x hx)))
    exact differentiate_graph hpx (hdu x hx).1
  have heq : ∀ x ∈ K, fderiv ℝ v x = (fderiv ℝ P (g x)).comp (R x) :=
    fun x hx => (chain x hx).fderiv
  constructor
  · intro x hx
    refine ⟨(chain x hx).differentiableAt.hasFDerivAt, heq x hx, ?_⟩
    change ‖fderiv ℝ v x‖ ≤ B
    rw [heq x hx]
    refine ((fderiv ℝ P (g x)).opNorm_comp_le (R x)).trans ?_
    exact (mul_le_mul (hdb (g x) (hg x hx)) (hR x hx) (norm_nonneg _) hc.le).trans hdval
  · intro x hx y hy
    change ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ B * dist x y ^ p
    rw [heq x hx, heq y hy]
    have hr : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
    have hread :
        ‖fderiv ℝ P (g x) - fderiv ℝ P (g y)‖ ≤ C * D * dist x y ^ p :=
      (hdi (g x) (hg x hx) (g y) (hg y hy)).trans (hscaled x hx y hy)
    have hdiff : ‖R x - R y‖ ≤ L * dist x y ^ p :=
      ((graph_operator (hdu x hx).2).2 (fderiv ℝ u y)).trans (hdholder x hx y hy)
    exact (composition_increment hc.le hd hr hread (hdb (g y) (hg y hy))
      (hR x hx) hdiff).trans (mul_le_mul_of_nonneg_right hdinc hr)

end KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs
