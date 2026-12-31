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
set_option maxHeartbeats 98000000
set_option maxRecDepth 38000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters

section Pullback

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Apply the graph estimate with a dummy scalar coordinate. The same constant
-- works at exponent one for Q and at the requested exponent for its derivative.
private theorem parameter_estimates
    {Ω K : Set E} (ho : IsOpen Ω) (hk : IsCompact K)
    (hc : Convex ℝ K) (hs : K ⊆ Ω)
    {Q : E → F} (hq : ContDiffOn ℝ ∞ Q Ω)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x ∈ K, ∀ y ∈ K, dist (Q x) (Q y) ≤ C * dist x y) ∧
      (∀ x ∈ K, HasFDerivAt Q (fderiv ℝ Q x) x ∧ ‖fderiv ℝ Q x‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ C * dist x y ^ p) := by
  let R : E × ℝ → F := Q ∘ Prod.fst
  have hfst : MapsTo (Prod.fst : E × ℝ → E) (Ω ×ˢ Set.univ) Ω :=
    fun _ hz => hz.1
  have hR : ContDiffOn ℝ ∞ R (Ω ×ˢ Set.univ) :=
    hq.comp contDiff_fst.contDiffOn hfst
  obtain ⟨C, hC, hgraph⟩ :=
    one_compact_graph_estimate_controls_the_value_the_holder_increment_and_the_actual_derivative_of_a_smooth_read
      Ω K ho hk hc hs R hR 0 le_rfl
  let z : E → ℝ := fun _ => 0
  have hz : ∀ x ∈ K, ‖z x‖ ≤ 0 := by
    intro x _
    exact (norm_zero : ‖(0 : ℝ)‖ = 0).le
  have hzinc : ∀ a : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      ‖z x - z y‖ ≤ 0 * dist x y ^ a := by
    intro a x _ y _
    simp [z]
  have hdz : ∀ x : E, HasFDerivAt z (0 : E →L[ℝ] ℝ) x := by
    intro x
    exact hasFDerivAt_const (0 : ℝ) x
  have hdzbound : ∀ x ∈ K,
      HasFDerivAt z (fderiv ℝ z x) x ∧ ‖fderiv ℝ z x‖ ≤ 0 := by
    intro x _
    rw [(hdz x).fderiv]
    exact ⟨hdz x, (norm_zero : ‖(0 : E →L[ℝ] ℝ)‖ = 0).le⟩
  have hdzinc : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ z x - fderiv ℝ z y‖ ≤ 0 * dist x y ^ p := by
    intro x _ y _
    simp only [(hdz x).fderiv, (hdz y).fderiv, sub_self, norm_zero, zero_mul, le_refl]
  have hlip : ∀ x ∈ K, ∀ y ∈ K, dist (Q x) (Q y) ≤ C * dist x y := by
    intro x hx y hy
    have h : ‖Q x - Q y‖ ≤ C * dist x y ^ (1 : ℝ) :=
      ((hgraph 1 zero_lt_one le_rfl z hz).2 (hzinc 1)).1 x hx y hy
    rw [Real.rpow_one] at h
    rw [dist_eq_norm (Q x)]
    exact h
  obtain ⟨hd, hi⟩ :=
    ((hgraph p hp hp1 z hz).2 (hzinc p)).2 hdzbound hdzinc
  refine ⟨C, hC, hlip, ?_, hi⟩
  intro x hx
  exact ⟨(hd x hx).1, (hd x hx).2.2⟩

-- Both the field and its derivative are read only at actual image points.
-- The target of the field can itself be an operator space.
omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
private theorem image_increment
    {K : Set E} {Q : E → F} {v : F → G}
    {p C L : ℝ} (hp : 0 < p) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hq : ∀ x ∈ K, ∀ y ∈ K, dist (Q x) (Q y) ≤ C * dist x y)
    (hv : ∀ a ∈ Q '' K, ∀ b ∈ Q '' K,
      ‖v a - v b‖ ≤ L * dist a b ^ p) :
    ∀ x ∈ K, ∀ y ∈ K, ‖v (Q x) - v (Q y)‖ ≤ L * C ^ p * dist x y ^ p := by
  intro x hx y hy
  have hx' : Q x ∈ Q '' K := ⟨x, hx, rfl⟩
  have hy' : Q y ∈ Q '' K := ⟨y, hy, rfl⟩
  calc
    ‖v (Q x) - v (Q y)‖ ≤ L * dist (Q x) (Q y) ^ p :=
      hv _ hx' _ hy'
    _ ≤ L * (C * dist x y) ^ p :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hq x hx y hy) hp.le) hl
    _ = L * C ^ p * dist x y ^ p := by
      rw [Real.mul_rpow hc dist_nonneg, mul_assoc]

private theorem operator_increment
    {A B : F →L[ℝ] G} {X Y : E →L[ℝ] F}
    {L C D r : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (hb : ‖B‖ ≤ L) (hx : ‖X‖ ≤ C)
    (hab : ‖A - B‖ ≤ D * r) (hxy : ‖X - Y‖ ≤ C * r) :
    ‖A.comp X - B.comp Y‖ ≤ (D * C + L * C) * r := by
  have split :
      A.comp X - B.comp Y = (A - B).comp X + B.comp (X - Y) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]
  have first : ‖(A - B).comp X‖ ≤ D * r * C := by
    refine ((A - B).opNorm_comp_le X).trans ?_
    exact mul_le_mul hab hx (norm_nonneg _) (mul_nonneg hd hr)
  have second : ‖B.comp (X - Y)‖ ≤ L * (C * r) := by
    refine (B.opNorm_comp_le _).trans ?_
    exact mul_le_mul hb hxy (norm_nonneg _) hl
  rw [split]
  calc
    _ ≤ ‖(A - B).comp X‖ + ‖B.comp (X - Y)‖ := norm_add_le _ _
    _ ≤ D * r * C + L * (C * r) := add_le_add first second
    _ = (D * C + L * C) * r := by ring

-- Use ambient derivatives at every point, including endpoints of K.
private theorem derivative_of_pullback
    {K : Set E} {Q : E → F} {v : F → G}
    {p C L : ℝ} (hp : 0 < p) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hq : ∀ x ∈ K, ∀ y ∈ K, dist (Q x) (Q y) ≤ C * dist x y)
    (hdq : ∀ x ∈ K, HasFDerivAt Q (fderiv ℝ Q x) x ∧ ‖fderiv ℝ Q x‖ ≤ C)
    (hiq : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ Q x - fderiv ℝ Q y‖ ≤ C * dist x y ^ p)
    (hdv : ∀ a ∈ Q '' K, HasFDerivAt v (fderiv ℝ v a) a ∧ ‖fderiv ℝ v a‖ ≤ L)
    (hiv : ∀ a ∈ Q '' K, ∀ b ∈ Q '' K,
      ‖fderiv ℝ v a - fderiv ℝ v b‖ ≤ L * dist a b ^ p) :
    (∀ x ∈ K, HasFDerivAt (v ∘ Q) (fderiv ℝ (v ∘ Q) x) x ∧
      fderiv ℝ (v ∘ Q) x = (fderiv ℝ v (Q x)).comp (fderiv ℝ Q x) ∧
      ‖fderiv ℝ (v ∘ Q) x‖ ≤ L * C) ∧
    (∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (v ∘ Q) x - fderiv ℝ (v ∘ Q) y‖ ≤
        (L * C ^ p * C + L * C) * dist x y ^ p) := by
  have chain : ∀ x ∈ K, HasFDerivAt (v ∘ Q)
      ((fderiv ℝ v (Q x)).comp (fderiv ℝ Q x)) x := by
    intro x hx
    exact (hdv (Q x) ⟨x, hx, rfl⟩).1.comp x (hdq x hx).1
  constructor
  · intro x hx
    have h := chain x hx
    refine ⟨h.differentiableAt.hasFDerivAt, h.fderiv, ?_⟩
    rw [h.fderiv]
    refine ((fderiv ℝ v (Q x)).opNorm_comp_le _).trans ?_
    exact mul_le_mul (hdv (Q x) ⟨x, hx, rfl⟩).2 (hdq x hx).2 (norm_nonneg _) hl
  · intro x hx y hy
    have hfield := image_increment (v := fderiv ℝ v) hp hc hl hq hiv x hx y hy
    have hd : 0 ≤ L * C ^ p := mul_nonneg hl (Real.rpow_nonneg hc _)
    have hr : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg _
    rw [(chain x hx).fderiv, (chain y hy).fderiv]
    exact operator_increment hl hd hr
      (hdv (Q y) ⟨y, hy, rfl⟩).2 (hdq x hx).2 hfield (hiq x hx y hy)

end Pullback


theorem the_same_compact_graph_read_after_an_arbitrary_smooth_parameter_map_preserves_both_estimates :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (Q : E → F) (P : E × G → H),
      ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) →
    ∀ p L : ℝ, 0 < p → p ≤ 1 → 0 ≤ L →
      let J := Q '' K
      ∃ M : ℝ, 0 < M ∧
      ∀ v : F → G,
      (∀ x ∈ J, ‖v x‖ ≤ L) →
      (∀ x ∈ J, ∀ y ∈ J, ‖v x - v y‖ ≤ L * dist x y ^ p) →
        let u := fun x => P (x, v (Q x))
        (∀ x ∈ K, ‖u x‖ ≤ M) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ M * dist x y ^ p) ∧
        ((∀ x ∈ J, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) →
        (∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p) →
          (∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧
            fderiv ℝ u x = (fderiv ℝ P (x, v (Q x))).comp
              ((ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ v (Q x)).comp (fderiv ℝ Q x))) ∧
            ‖fderiv ℝ u x‖ ≤ M) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ M * dist x y ^ p) := by
  intro E F _ _ _ _ G H _ _ _ _ _ Ω K ho hk hc hs Q P hQ hP p L hp hp1 hl
  obtain ⟨C, hC, hq, hdq, hiq⟩ :=
    parameter_estimates ho hk hc hs hQ hp hp1
  -- Choose the graph radius before seeing v or its differentiability data.
  let D := L * C ^ p
  let R := max (max L D) (max (L * C) (D * C + L * C))
  have left : max L D ≤ R := le_max_left _ _
  have right : max (L * C) (D * C + L * C) ≤ R := le_max_right _ _
  have hvalue : L ≤ R := (le_max_left _ _).trans left
  have hinc : D ≤ R := (le_max_right _ _).trans left
  have hdvalue : L * C ≤ R := (le_max_left _ _).trans right
  have hdinc : D * C + L * C ≤ R := (le_max_right _ _).trans right
  obtain ⟨M, hm, hread⟩ :=
    one_compact_graph_estimate_controls_the_value_the_holder_increment_and_the_actual_derivative_of_a_smooth_read
      Ω K ho hk hc hs P hP R (hl.trans hvalue)
  refine ⟨M, hm, ?_⟩
  intro v hv hiv
  have hw : ∀ x ∈ K, ‖(v ∘ Q) x‖ ≤ R := by
    intro x hx
    exact (hv (Q x) ⟨x, hx, rfl⟩).trans hvalue
  have hiw : ∀ x ∈ K, ∀ y ∈ K,
      ‖(v ∘ Q) x - (v ∘ Q) y‖ ≤ R * dist x y ^ p := by
    intro x hx y hy
    have h := image_increment (v := v) hp hC.le hl hq hiv x hx y hy
    exact h.trans (mul_le_mul_of_nonneg_right hinc (Real.rpow_nonneg dist_nonneg _))
  have graph := hread p hp hp1 (v ∘ Q) hw
  obtain ⟨houtput, hderiv⟩ := graph.2 hiw
  refine ⟨graph.1, houtput, ?_⟩
  intro hdv hidv
  obtain ⟨hchain, hdi⟩ :=
    derivative_of_pullback (v := v) hp hC.le hl hq hdq hiq hdv hidv
  have hdw : ∀ x ∈ K,
      HasFDerivAt (v ∘ Q) (fderiv ℝ (v ∘ Q) x) x ∧
      ‖fderiv ℝ (v ∘ Q) x‖ ≤ R := by
    intro x hx
    exact ⟨(hchain x hx).1, (hchain x hx).2.2.trans hdvalue⟩
  have hidw : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (v ∘ Q) x - fderiv ℝ (v ∘ Q) y‖ ≤ R * dist x y ^ p := by
    intro x hx y hy
    exact (hdi x hx y hy).trans
      (mul_le_mul_of_nonneg_right hdinc (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨hpoint, hdiff⟩ := hderiv hdw hidw
  refine ⟨?_, hdiff⟩
  intro x hx
  obtain ⟨hactual, heq, hbound⟩ := hpoint x hx
  refine ⟨hactual, ?_, hbound⟩
  rw [(hchain x hx).2.1] at heq
  exact heq

end KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters
