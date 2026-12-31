import KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedPrincipalCoefficientsAreUniformlyCloseToTheReflectedFlatCoulombRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
open KnotHolonomy.FullContracts20261013
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw signedPrincipal G4 pair3)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 55000000
set_option maxRecDepth 26000
open OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs
open OriginalTheActualSignedPrincipalCoefficientsAreUniformlyCloseToTheReflectedFlatCoulombRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
set_option maxHeartbeats 115000000
set_option maxRecDepth 36000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMetricAndLinearQuadraticCorrectionsPreserveTheActualLocalHolderEstimates

-- A scalar read is constant in the auxiliary coordinate. Its ambient
-- derivative is continuous on K even when K has empty interior.
private theorem scalar_read
    {Ω K : Set E4} (ho : IsOpen Ω) (hk : IsCompact K)
    (hv : Convex ℝ K) (hs : K ⊆ Ω)
    {A : E4 → ℝ} (ha : ContDiffOn ℝ ∞ A Ω) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      (∀ x ∈ K, HasFDerivAt A (fderiv ℝ A x) x ∧ ‖fderiv ℝ A x‖ ≤ D) ∧
      ContinuousOn (fderiv ℝ A) K ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ D * dist x y ^ p := by
  let P : E4 × ℝ → ℝ := fun z => A z.1
  have hp : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) :=
    ha.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  obtain ⟨D, hd, hread⟩ :=
    one_compact_graph_estimate_controls_the_value_the_holder_increment_and_the_actual_derivative_of_a_smooth_read
      Ω K ho hk hv hs P hp 0 le_rfl
  refine ⟨D, hd, ?_⟩
  intro p hp₀ hp₁
  let u : E4 → ℝ := fun _ => 0
  have hu : ∀ x ∈ K, ‖u x‖ ≤ 0 := by
    intro x _
    simp [u]
  have hui : ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ 0 * dist x y ^ p := by
    intro x _ y _
    simp [u]
  have hzero (x : E4) : HasFDerivAt u (0 : E4 →L[ℝ] ℝ) x :=
    hasFDerivAt_const (0 : ℝ) x
  have hud : ∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ 0 := by
    intro x _
    rw [(hzero x).fderiv, norm_zero]
    exact ⟨hzero x, le_rfl⟩
  have hudi : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ 0 * dist x y ^ p := by
    intro x _ y _
    rw [(hzero x).fderiv, (hzero y).fderiv, sub_self, norm_zero, zero_mul]
  obtain ⟨hpoint, hinc⟩ := ((hread p hp₀ hp₁ u hu).2 hui).2 hud hudi
  refine ⟨?_, (ha.continuousOn_fderiv_of_isOpen ho (by simp)).mono hs, hinc⟩
  intro x hx
  exact ⟨(hpoint x hx).1, (hpoint x hx).2.2⟩

-- Keep the sign of the raw principal coefficient fixed at +1.
-- The finite upper bound is selected before either the exponent or the input.
private theorem signed_family
    {Ω K : Set E4} (ho : IsOpen Ω) (hk : IsCompact K)
    (hv : Convex ℝ K) (hs : K ⊆ Ω)
    {g : E4 → G4} (hg : ContDiffOn ℝ ∞ g Ω) (hgpos : ∀ x ∈ Ω, (g x).PosDef) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ k j i,
      let A := fun x => signedRaw (g x) 1 k j i
      (∀ x ∈ K, HasFDerivAt A (fderiv ℝ A x) x ∧ ‖fderiv ℝ A x‖ ≤ D) ∧
      ContinuousOn (fderiv ℝ A) K ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ D * dist x y ^ p := by
  have principal :=
    the_actual_trace_and_both_hodge_signs_give_the_reflected_flat_estimate_and_smooth_local_coefficients
      1 (Or.inl rfl)
  have smooth := (principal.2.2 Ω g hg hgpos).1
  let A := fun (t : Fin 4 × Fin 4 × Fin 4) (x : E4) =>
    signedRaw (g x) 1 t.1 t.2.1 t.2.2
  have allSmooth (t : Fin 4 × Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (A t) Ω :=
    smooth t.1 t.2.1 t.2.2
  have family (t : Fin 4 × Fin 4 × Fin 4) :=
    scalar_read ho hk hv hs (allSmooth t)
  let d := fun t => Classical.choose (family t)
  obtain ⟨D, hD⟩ := Finite.bddAbove_range d
  have hle (t : Fin 4 × Fin 4 × Fin 4) : d t ≤ D :=
    hD (Set.mem_range_self t)
  have hpos : 0 < d (0, 0, 0) :=
    (Classical.choose_spec (family (0, 0, 0))).1
  refine ⟨D, hpos.trans_le (hle _), ?_⟩
  intro p hp hp' k j i
  let t := (k, j, i)
  obtain ⟨hpoint, hcont, hinc⟩ :=
    (Classical.choose_spec (family t)).2 p hp hp'
  refine ⟨?_, hcont, ?_⟩
  · intro x hx
    exact ⟨(hpoint x hx).1, (hpoint x hx).2.trans (hle t)⟩
  · intro x hx y hy
    exact (hinc x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hle t) (Real.rpow_nonneg dist_nonneg _))

private theorem smooth_correction
    {Ω : Set E4}
    {B : E4 → C →L[ℝ] C} {T : E4 → C →L[ℝ] C →L[ℝ] C}
    (hb : ContDiffOn ℝ ∞ B Ω) (ht : ContDiffOn ℝ ∞ T Ω) :
    ContDiffOn ℝ ∞ (fun z : E4 × (C × C) =>
      z.2.2 + B z.1 z.2.1 + T z.1 z.2.1 z.2.1) (Ω ×ˢ Set.univ) := by
  let U := Ω ×ˢ (Set.univ : Set (C × C))
  have hbase : ContDiffOn ℝ ∞ (fun z : E4 × (C × C) => z.1) U :=
    contDiff_fst.contDiffOn
  have hpair : ContDiffOn ℝ ∞ (fun z : E4 × (C × C) => z.2) U :=
    contDiff_snd.contDiffOn
  have hmaps : Set.MapsTo (fun z : E4 × (C × C) => z.1) U Ω :=
    fun _ hz => hz.1
  have hlinear := (hb.comp hbase hmaps).clm_apply hpair.fst
  have hquadratic := ((ht.comp hbase hmaps).clm_apply hpair.fst).clm_apply hpair.fst
  exact (hpair.snd.add hlinear).add hquadratic

-- Use the max norm in the target of the differential, so adjoining the
-- prescribed source S does not require doubling the input constant.
private theorem paired_operators
    (R T R' T' : E4 →L[ℝ] C) {a b : ℝ}
    (hr : ‖R‖ ≤ a) (ht : ‖T‖ ≤ a)
    (hdr : ‖R - R'‖ ≤ b) (hdt : ‖T - T'‖ ≤ b) :
    ‖R.prod T‖ ≤ a ∧ ‖R.prod T - R'.prod T'‖ ≤ b := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hr)
    intro z
    change max ‖R z‖ ‖T z‖ ≤ a * ‖z‖
    exact max_le
      ((R.le_opNorm z).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
      ((T.le_opNorm z).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hdr)
    intro z
    change max ‖R z - R' z‖ ‖T z - T' z‖ ≤ b * ‖z‖
    exact max_le
      (((R - R').le_opNorm z).trans (mul_le_mul_of_nonneg_right hdr (norm_nonneg _)))
      (((T - T').le_opNorm z).trans (mul_le_mul_of_nonneg_right hdt (norm_nonneg _)))

private theorem paired_derivatives
    {w S : E4 → C} {K : Set E4} {L p : ℝ}
    (hw : ∀ x ∈ K, HasFDerivAt w (fderiv ℝ w x) x ∧ ‖fderiv ℝ w x‖ ≤ L)
    (hs : ∀ x ∈ K, HasFDerivAt S (fderiv ℝ S x) x ∧ ‖fderiv ℝ S x‖ ≤ L)
    (hwi : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * dist x y ^ p)
    (hsi : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ S x - fderiv ℝ S y‖ ≤ L * dist x y ^ p) :
    let u := fun x => (w x, S x)
    (∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ p := by
  intro u
  let D := fun x => (fderiv ℝ w x).prod (fderiv ℝ S x)
  have hdu (x : E4) (hx : x ∈ K) : HasFDerivAt u (D x) x :=
    (hw x hx).1.prodMk (hs x hx).1
  have hop (x : E4) (hx : x ∈ K) (y : E4) (hy : y ∈ K) :
      ‖D x‖ ≤ L ∧ ‖D x - D y‖ ≤ L * dist x y ^ p :=
    paired_operators (fderiv ℝ w x) (fderiv ℝ S x) (fderiv ℝ w y) (fderiv ℝ S y)
      (hw x hx).2 (hs x hx).2 (hwi x hx y hy) (hsi x hx y hy)
  constructor
  · intro x hx
    rw [(hdu x hx).fderiv]
    exact ⟨hdu x hx, (hop x hx x hx).1⟩
  · intro x hx y hy
    rw [(hdu x hx).fderiv, (hdu y hy).fderiv]
    exact (hop x hx y hy).2

theorem the_actual_signed_coefficients_and_the_corrected_physical_rhs_have_one_holder_and_first_derivative_bound :
  ∀ (Ω K : Set E4), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
    ∀ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ω → ContDiffOn ℝ ∞ T Ω →
    ∀ (L : ℝ), 0 ≤ L → ∃ M : ℝ, 0 < M ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 →
    let basic := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, ‖v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ A * dist x y ^ p
    let reg := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ A * dist x y ^ p
    (∀ k j i,
      let A := fun x => signedRaw (g x) 1 k j i
      (∀ x ∈ K, HasFDerivAt A (fderiv ℝ A x) x ∧ ‖fderiv ℝ A x‖ ≤ M) ∧
      ContinuousOn (fderiv ℝ A) K ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ M * dist x y ^ p) ∧
    ∀ (w S : E4 → C), basic L w → basic L S →
      let H := fun x => S x + B x (w x) + T x (w x) (w x)
      basic M H ∧ (reg L w → reg L S → reg M H) := by
  intro Ω K ho hk hv hs g hg hpos B T hb ht L hL
  obtain ⟨D, hd, hcoeff⟩ := signed_family ho hk hv hs hg hpos
  let P := fun z : E4 × (C × C) =>
    z.2.2 + B z.1 z.2.1 + T z.1 z.2.1 z.2.1
  obtain ⟨N, _, hread⟩ :=
    one_compact_graph_estimate_controls_the_value_the_holder_increment_and_the_actual_derivative_of_a_smooth_read
      Ω K ho hk hv hs P (smooth_correction hb ht) L hL
  let M := max D N
  have hdM : D ≤ M := le_max_left _ _
  have hnM : N ≤ M := le_max_right _ _
  refine ⟨M, hd.trans_le hdM, ?_⟩
  intro p hp hp' basic reg
  have scale {a : ℝ} (ha : a ≤ M) (x y : E4) :
      a * dist x y ^ p ≤ M * dist x y ^ p :=
    mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg dist_nonneg _)
  constructor
  · intro k j i
    obtain ⟨hpt, hc, hinc⟩ := hcoeff p hp hp' k j i
    refine ⟨?_, hc, ?_⟩
    · intro x hx
      exact ⟨(hpt x hx).1, (hpt x hx).2.trans hdM⟩
    · intro x hx y hy
      exact (hinc x hx y hy).trans (scale hdM x y)
  intro w S hw hS H
  let u := fun x => (w x, S x)
  have hu : ∀ x ∈ K, ‖u x‖ ≤ L := by
    intro x hx
    change max ‖w x‖ ‖S x‖ ≤ L
    exact max_le (hw.1 x hx) (hS.1 x hx)
  have hui : ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ L * dist x y ^ p := by
    intro x hx y hy
    change max ‖w x - w y‖ ‖S x - S y‖ ≤ L * dist x y ^ p
    exact max_le (hw.2 x hx y hy) (hS.2 x hx y hy)
  have hvalue := (hread p hp hp' u hu).1
  obtain ⟨hinc, hderiv⟩ := (hread p hp hp' u hu).2 hui
  constructor
  · constructor
    · intro x hx
      exact (hvalue x hx).trans hnM
    · intro x hx y hy
      exact (hinc x hx y hy).trans (scale hnM x y)
  · intro hdw hdS
    obtain ⟨hdu, hdui⟩ :=
      paired_derivatives hdw.1 hdS.1 hdw.2 hdS.2
    obtain ⟨hpoint, hdi⟩ := hderiv hdu hdui
    constructor
    · intro x hx
      exact ⟨(hpoint x hx).1, (hpoint x hx).2.2.trans hnM⟩
    · intro x hx y hy
      exact (hdi x hx y hy).trans (scale hnM x y)

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMetricAndLinearQuadraticCorrectionsPreserveTheActualLocalHolderEstimates
