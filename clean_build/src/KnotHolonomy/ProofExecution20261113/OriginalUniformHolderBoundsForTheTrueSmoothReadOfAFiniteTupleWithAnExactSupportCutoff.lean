import KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs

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
open KnotHolonomy.ProofExecution20261113.OriginalTheNonlinearLocalTermsPreserveUniformHolderAndFirstDerivativeBoundsOnActualCompactGraphs
set_option maxRecDepth 50000
set_option maxHeartbeats 98000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff

/-- The same constant works for all arities. The explicit signs also
cover the sup norm on the empty tuple. -/
private theorem tuple_values
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {m : ℕ} {K : Set E} {L p : ℝ}
    (hL : 0 ≤ L) (h : Fin m → E → F)
    (hval : ∀ j, ∀ x ∈ K, ‖h j x‖ ≤ L)
    (hinc : ∀ j, ∀ x ∈ K, ∀ y ∈ K,
      ‖h j x - h j y‖ ≤ L * dist x y ^ p) :
    let u : E → Fin m → F := fun x j => h j x
    (∀ x ∈ K, ‖u x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ L * dist x y ^ p := by
  let u : E → Fin m → F := fun x j => h j x
  constructor
  · intro x hx
    apply (pi_norm_le_iff_of_nonneg hL).2
    intro j
    exact hval j x hx
  · intro x hx y hy
    have hR : 0 ≤ L * dist x y ^ p :=
      mul_nonneg hL (Real.rpow_nonneg dist_nonneg p)
    change ‖u x - u y‖ ≤ L * dist x y ^ p
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro j
    change ‖h j x - h j y‖ ≤ L * dist x y ^ p
    exact hinc j x hx y hy

/-- Test the common operator bound on one vector, then estimate
each entry of the image in the finite product. -/
private theorem tuple_opNorm
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (D : Fin m → E →L[ℝ] F) (hD : ∀ j, ‖D j‖ ≤ R) :
    ‖ContinuousLinearMap.pi D‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro v
  have hRv : 0 ≤ R * ‖v‖ := mul_nonneg hR (norm_nonneg v)
  apply (pi_norm_le_iff_of_nonneg hRv).2
  intro j
  change ‖D j v‖ ≤ R * ‖v‖
  calc
    ‖D j v‖ ≤ ‖D j‖ * ‖v‖ := (D j).le_opNorm v
    _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right (hD j) (norm_nonneg v)

/-- Identify the actual derivative before estimating either its norm
or the difference at two parameter values. -/
private theorem tuple_derivatives
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set E} {L p : ℝ}
    (hL : 0 ≤ L) (h : Fin m → E → F)
    (hd : ∀ j, ∀ x ∈ K,
      HasFDerivAt (h j) (fderiv ℝ (h j) x) x ∧ ‖fderiv ℝ (h j) x‖ ≤ L)
    (hi : ∀ j, ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (h j) x - fderiv ℝ (h j) y‖ ≤ L * dist x y ^ p) :
    let u : E → Fin m → F := fun x j => h j x
    (∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ p := by
  let u : E → Fin m → F := fun x j => h j x
  let D : E → Fin m → E →L[ℝ] F := fun x j => fderiv ℝ (h j) x
  have hpi : ∀ x ∈ K, HasFDerivAt u (ContinuousLinearMap.pi (D x)) x := by
    intro x hx
    apply (hasFDerivAt_pi (𝕜 := ℝ) (F' := fun _ : Fin m => F)
      (φ := h) (φ' := D x)).2
    intro j
    exact (hd j x hx).1
  have hactual : ∀ x ∈ K, fderiv ℝ u x = ContinuousLinearMap.pi (D x) := by
    intro x hx
    exact (hpi x hx).fderiv
  constructor
  · intro x hx
    change HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ L
    rw [hactual x hx]
    refine ⟨hpi x hx, tuple_opNorm hL (D x) ?_⟩
    intro j
    exact (hd j x hx).2
  · intro x hx y hy
    let Δ : Fin m → E →L[ℝ] F := fun j => D x j - D y j
    have hsub : ContinuousLinearMap.pi (D x) - ContinuousLinearMap.pi (D y) =
        ContinuousLinearMap.pi Δ := by
      apply ContinuousLinearMap.ext
      intro v
      funext j
      rfl
    have hR : 0 ≤ L * dist x y ^ p :=
      mul_nonneg hL (Real.rpow_nonneg dist_nonneg p)
    change ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ p
    rw [hactual x hx, hactual y hy, hsub]
    have hΔ : ∀ j, ‖Δ j‖ ≤ L * dist x y ^ p := by
      intro j
      change ‖fderiv ℝ (h j) x - fderiv ℝ (h j) y‖ ≤ L * dist x y ^ p
      exact hi j x hx y hy
    exact tuple_opNorm hR Δ hΔ

/-- The scalar factor is pulled back by the first projection, so the
ambient map is smooth even at points where the cutoff vanishes. -/
private theorem cutoff_smooth
    {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω : Set E} {ζ : E → ℝ} {P : E × H → G}
    (hz : ContDiffOn ℝ ∞ ζ Ω)
    (hP : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : E × H => ζ z.1 • P z) (Ω ×ˢ Set.univ) := by
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : E × H → E) (Ω ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn
  have hmaps : MapsTo (Prod.fst : E × H → E) (Ω ×ˢ Set.univ) Ω := by
    intro z hzΩ
    exact hzΩ.1
  have hscalar : ContDiffOn ℝ ∞ (fun z : E × H => ζ z.1) (Ω ×ˢ Set.univ) :=
    hz.comp hfst hmaps
  have hprod : ContDiffOn ℝ ∞ ((ζ ∘ Prod.fst) • P) (Ω ×ˢ Set.univ) :=
    hscalar.smul hP
  exact hprod

/-- Equality on an open neighborhood determines the ambient derivative,
including at boundary points of the compact set. -/
private theorem transport_derivatives
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω K : Set E} {Y v : E → G} {C p : ℝ}
    (ho : IsOpen Ω) (hs : K ⊆ Ω) (heq : EqOn Y v Ω)
    (hd : ∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ C)
    (hi : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * dist x y ^ p) :
    (∀ x ∈ K, HasFDerivAt Y (fderiv ℝ Y x) x ∧ ‖fderiv ℝ Y x‖ ≤ C) ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ Y x - fderiv ℝ Y y‖ ≤ C * dist x y ^ p := by
  have hlocal : ∀ x ∈ K, Y =ᶠ[𝓝 x] v := by
    intro x hx
    filter_upwards [ho.mem_nhds (hs hx)] with z hz
    exact heq hz
  have hder : ∀ x ∈ K, fderiv ℝ Y x = fderiv ℝ v x := by
    intro x hx
    exact (hlocal x hx).fderiv_eq
  constructor
  · intro x hx
    rw [hder x hx]
    obtain ⟨hhas, hbound⟩ := hd x hx
    exact ⟨hhas.congr_of_eventuallyEq (hlocal x hx), hbound⟩
  · intro x hx y hy
    rw [hder x hx, hder y hy]
    exact hi x hx y hy

theorem finite_component_estimates_control_the_smooth_tuple_read_after_cutoff_even_where_the_parameter_is_not_based :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ (m : ℕ) (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (ζ : E → ℝ) (P : E × (Fin m → F) → G),
      ContDiffOn ℝ ∞ ζ Ω → ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) →
    ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ nextStep : Prop,
      let controlled := fun (f : E → F) =>
        (∀ x ∈ K, ‖f x‖ ≤ L) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
      ∀ h : Fin m → E → F, (∀ j, controlled (h j)) →
      ∀ Y : E → G,
        (∀ x ∈ Ω, ζ x = 0 → Y x = 0) →
        (∀ x ∈ Ω, ζ x ≠ 0 → Y x = ζ x • P (x, fun j => h j x)) →
        (∀ x ∈ K, ‖Y x‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖Y x - Y y‖ ≤ C * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt Y (fderiv ℝ Y x) x ∧ ‖fderiv ℝ Y x‖ ≤ C) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ Y x - fderiv ℝ Y y‖ ≤ C * dist x y ^ p) := by
  intro E F _ _ _ _ _ G _ _ m Ω K ho hk hc hs ζ P hz hP L hL
  let Q : E × (Fin m → F) → G := fun z => ζ z.1 • P z
  have hQ : ContDiffOn ℝ ∞ Q (Ω ×ˢ Set.univ) :=
    cutoff_smooth hz hP
  -- Choose the graph constant before the exponent, tuple or derivative flag.
  obtain ⟨C, hC, hgraph⟩ :=
    one_compact_graph_estimate_controls_the_value_the_holder_increment_and_the_actual_derivative_of_a_smooth_read
      Ω K ho hk hc hs Q hQ L hL
  refine ⟨C, hC, ?_⟩
  intro p hp hp1 nextStep controlled h hh Y hzero hread
  let u : E → Fin m → F := fun x j => h j x
  let v : E → G := fun x => Q (x, u x)
  have heq : EqOn Y v Ω := by
    intro x hx
    change Y x = ζ x • P (x, u x)
    by_cases he : ζ x = 0
    · calc
        Y x = 0 := hzero x hx he
        _ = ζ x • P (x, u x) := by rw [he, zero_smul]
    · exact hread x hx he
  have hval : ∀ j, ∀ x ∈ K, ‖h j x‖ ≤ L := by
    intro j
    exact (hh j).1
  have hinc : ∀ j, ∀ x ∈ K, ∀ y ∈ K,
      ‖h j x - h j y‖ ≤ L * dist x y ^ p := by
    intro j
    exact (hh j).2.1
  have htuple :
      (∀ x ∈ K, ‖u x‖ ≤ L) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ L * dist x y ^ p :=
    tuple_values hL h hval hinc
  obtain ⟨hu, hui⟩ := htuple
  obtain ⟨hv, hcontinue⟩ := hgraph p hp hp1 u hu
  obtain ⟨hvi, hdiff⟩ := hcontinue hui
  have hY : ∀ x ∈ K, Y x = v x := by
    intro x hx
    exact heq (hs hx)
  have hYinc : ∀ x ∈ K, ∀ y ∈ K,
      Y x - Y y = v x - v y := by
    intro x hx y hy
    rw [hY x hx, hY y hy]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hY x hx]
    exact hv x hx
  · intro x hx y hy
    rw [hYinc x hx y hy]
    exact hvi x hx y hy
  · intro step
    have hd : ∀ j, ∀ x ∈ K,
        HasFDerivAt (h j) (fderiv ℝ (h j) x) x ∧ ‖fderiv ℝ (h j) x‖ ≤ L := by
      intro j
      exact ((hh j).2.2 step).1
    have hi : ∀ j, ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (h j) x - fderiv ℝ (h j) y‖ ≤ L * dist x y ^ p := by
      intro j
      exact ((hh j).2.2 step).2
    have htupleD :
        (∀ x ∈ K,
          HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ L) ∧
        ∀ x ∈ K, ∀ y ∈ K,
          ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ p :=
      tuple_derivatives hL h hd hi
    obtain ⟨hud, hudi⟩ := htupleD
    have hgraphD :
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧
          fderiv ℝ v x = (fderiv ℝ Q (x, u x)).comp
            ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x)) ∧
          ‖fderiv ℝ v x‖ ≤ C) ∧
        ∀ x ∈ K, ∀ y ∈ K,
          ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * dist x y ^ p :=
      hdiff hud hudi
    obtain ⟨hvd, hvdi⟩ := hgraphD
    have hvactual : ∀ x ∈ K,
        HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ C := by
      intro x hx
      obtain ⟨hhas, _, hbound⟩ := hvd x hx
      exact ⟨hhas, hbound⟩
    exact transport_derivatives ho hs heq hvactual hvdi

end KnotHolonomy.ProofExecution20261113.OriginalUniformHolderBoundsForTheTrueSmoothReadOfAFiniteTupleWithAnExactSupportCutoff
