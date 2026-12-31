import KnotHolonomy.ProofExecution20261113.OriginalTwoUncutEndsGlueToTheirActualBody

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace _root_.Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTwoUncutEndsGlueToTheirActualBody
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads
  split_actual_body_and_end_measures from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private paste_on_disjoint_images transport_one_pasted_end join_two_L2_measures
  split_transport_of_integrable_read from
  KnotHolonomy.ProofExecution20261113.OriginalTwoUncutEndsGlueToTheirActualBody

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsCarryANullPhysicalDefect

universe u

section Estimates

variable {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V] {μ : Measure P}

private theorem weight_bound (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (x : V) :
    ‖(1 - a) * ‖x‖‖ ≤ ‖x‖ := by
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (norm_nonneg x))]
  exact mul_le_of_le_one_left (norm_nonneg x) (sub_le_self _ ha.1)

/- Multiplication is only needed on the actual product. The end read is
   measure preserving for the restricted physical measure. -/
private theorem pull_weighted_norm {Y : Type*} [MeasurableSpace Y]
    {ρ : Measure (ℝ × Y)} (R : Set P) (r : ℝ × Y → P)
    (hr : MeasurePreserving r ρ (μ.restrict R))
    (δ : Lp V 2 μ) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hunit : ∀ t, χ t ∈ Icc (0 : ℝ) 1) :
    MemLp (fun x : ℝ × Y => (1 - χ x.1) * ‖δ (r x)‖) 2 ρ := by
  have hd : MemLp (fun x => ‖δ (r x)‖) 2 ρ :=
    ((Lp.memLp δ).norm.restrict R).comp_measurePreserving hr
  have hweight : Measurable (fun x : ℝ × Y => (1 : ℝ) - χ x.1) :=
    measurable_const.sub (hχ.measurable.comp measurable_fst)
  exact hd.mono' (hweight.aestronglyMeasurable.mul hd.aestronglyMeasurable)
    (Eventually.of_forall fun x => weight_bound _ (hunit x.1) (δ (r x)))

private theorem norm_square_limit [InnerProductSpace ℝ V] [CompleteSpace V]
    (δ : ℕ → Lp V 2 μ) (hδ : Tendsto δ atTop (𝓝 0))
    (b : ℕ → P → ℝ) (hb : ∀ n, MemLp (b n) 2 μ)
    (hdom : ∀ n q, ‖b n q‖ ≤ ‖δ n q‖) :
    Tendsto (fun n => ∫ q, (b n q) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n => ‖δ n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using hδ.norm.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds hbound ?_ ?_
  · intro n
    exact integral_nonneg fun q => sq_nonneg _
  · intro n
    calc
      (∫ q, (b n q) ^ 2 ∂μ) ≤ ∫ q, ‖δ n q‖ ^ 2 ∂μ := by
        apply integral_mono (hb n).integrable_sq (Lp.memLp (δ n)).norm.integrable_sq
        intro q
        change (b n q) ^ 2 ≤ ‖δ n q‖ ^ 2
        have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hdom n q)
        rwa [Real.norm_eq_abs, sq_abs] at h
      _ = ∫ q, inner ℝ (δ n q) (δ n q) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun q => (real_inner_self_eq_norm_sq (δ n q)).symm
      _ = inner ℝ (δ n) (δ n) := (L2.inner_def _ _).symm
      _ = ‖δ n‖ ^ 2 := real_inner_self_eq_norm_sq _

private theorem combine_square_limits
    (b g : ℕ → P → ℝ)
    (hb : ∀ n, Integrable (b n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hb0 : Tendsto (fun n => ∫ q, b n q ∂μ) atTop (𝓝 0))
    (hg0 : Tendsto (fun n => ∫ q, g n q ∂μ) atTop (𝓝 0)) :
    let D := fun n q => 2 * (b n q + g n q)
    (∀ n, Integrable (D n) μ) ∧
    Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) := by
  intro D
  refine ⟨fun n => ((hb n).add (hg n)).const_mul 2, ?_⟩
  have ht := (hb0.add hg0).const_mul (2 : ℝ)
  rw [zero_add, mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    change 2 * ((∫ q, b n q ∂μ) + ∫ q, g n q ∂μ) =
      ∫ q, 2 * (b n q + g n q) ∂μ
    rw [integral_const_mul, integral_add (hb n) (hg n)]

end Estimates

section Coordinates

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)

/- Use the same pointwise gluing for a field and for each of the two error
   terms. No replacement of prescribed values by an L² representative. -/
private theorem paste_read
    (hOpen : ∀ e, IsOpen (nativeEndRegion S.completion e))
    (hsep : Disjoint (nativeEndRegion S.completion false) (nativeEndRegion S.completion true))
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ∀ e, ActualUncutEndRead S e (c e))
    {V : Type*} [NormedAddCommGroup V]
    (z : NativeP S → V) (f : ∀ e, ℝ × EndBase K e → V) :
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    MemLp z 2 μ → (∀ e, MemLp (f e) 2 (ρ e)) →
    ∃ h : P → V,
      MemLp h 2 μ ∧
      (∀ q ∈ C, h q = z q) ∧
      (∀ e w, h (j e w) = f e (endTimeProduct K e w)) ∧
      (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
      (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = f e x) := by
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ ρ C R j endRead hz hf
  obtain ⟨h, hbody, hpoint⟩ :=
    paste_on_disjoint_images R hsep (fun e => (c e).toEquiv) z
      (fun e w => f e (endTimeProduct K e w))
  have htransport (e : Bool) :
      MemLp h 2 (μ.restrict (R e)) ∧
      MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e)) ∧
      (∀ᵐ x ∂ρ e, h (endRead e x) = f e x) :=
    transport_one_pasted_end S e (c e) (hc e) h (f e) (hf e) (hpoint e)
  have hC : MeasurableSet C :=
    ((hOpen false).measurableSet.union (hOpen true).measurableSet).compl
  have hbodyL2 : MemLp h 2 (μ.restrict C) := by
    apply (hz.restrict C).ae_eq
    filter_upwards [ae_restrict_mem hC] with q hq
    exact (hbody q hq).symm
  refine ⟨h, ?_, hbody, hpoint, fun e => (htransport e).2.1,
    fun e => (htransport e).2.2⟩
  have hμ : μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) :=
    split_actual_body_and_end_measures S hOpen hsep
  rw [hμ]
  exact join_two_L2_measures hbodyL2
    (join_two_L2_measures (htransport false).1 (htransport true).1)

private theorem cover_by_physical_points
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (q : NativeP S) :
    q ∈ nativeCore S.completion ∨ ∃ e w, q = (c e w).val := by
  by_cases h : q ∈ nativeEndRegion S.completion false ∪ nativeEndRegion S.completion true
  · right
    obtain ⟨e, he⟩ : ∃ e, q ∈ nativeEndRegion S.completion e := by
      rcases h with hL | hU
      · exact ⟨false, hL⟩
      · exact ⟨true, hU⟩
    exact ⟨e, (c e).symm ⟨q, he⟩, congrArg Subtype.val
      ((c e).apply_symm_apply ⟨q, he⟩).symm⟩
  · exact Or.inl h

end Coordinates

/-- Extend the two cut fields and their actual square error to the original
measure. The physical part of the error is dominated by the unweighted row,
and the remaining integral is exactly the sum of the two product errors. -/
theorem two_cut_ends_carry_a_null_physical_defect :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let U := EuclideanSpace ℝ (Fin 3)
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    ∀ v : ℕ → Lp V₂ 2 μ,
    ∀ f : ∀ e, ℕ → ℝ × EndBase K e → V₂,
    (∀ e n, MemLp (f e n) 2 (ρ e)) →
    (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) →
    ∀ δ : ℕ → Lp V₁ 2 μ, Tendsto δ atTop (𝓝 0) →
    ∀ E : ∀ e, ℕ → ℝ × EndBase K e → U,
    (∀ e n, MemLp (E e n) 2 (ρ e)) →
    (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
    (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) →
    ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1) →
    ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
      (∀ n, MemLp (u n) 2 μ) ∧
      (∀ n, ∀ q ∈ C, u n q = v n q) ∧
      (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
      (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
      (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
      (∀ n, Integrable (D n) μ) ∧
      (∀ n q, 0 ≤ D n q) ∧
      Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
      (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
      (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n (j e w)‖ ^ 2 +
        ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
      (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
        u n (j e w) = 0 ∧ D n (j e w) = 0) := by
  intro K disk ν omega S hS c hc P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ V₂ V₁ U ρ C R j endRead v f hf hf0 δ hδ E hE hElim hE0 χ hχ hunit hχ1
  obtain ⟨hOpen, hsep, _⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  choose u hu huC huR hpres hread using fun n : ℕ =>
    paste_read S hOpen hsep c hc (fun q => v n q) (fun e => f e n)
      (Lp.memLp (v n)) (fun e => hf e n)
  let B := fun n e (x : ℝ × EndBase K e) => (1 - χ x.1) * ‖δ n (endRead e x)‖
  have hB (n : ℕ) (e : Bool) : MemLp (B n e) 2 (ρ e) :=
    pull_weighted_norm (R e) (endRead e) (hpres n e) (δ n) χ hχ hunit
  choose b hb hbC hbR _ _ using fun n : ℕ =>
    paste_read S hOpen hsep c hc (fun q => ‖δ n q‖) (B n)
      (Lp.memLp (δ n)).norm (hB n)
  have hbEnd (n : ℕ) (e : Bool) (w : NativeEndCylinder K e) :
      b n (j e w) = (1 - χ w.2.val) * ‖δ n (j e w)‖ := by
    calc
      b n (j e w) = B n e (endTimeProduct K e w) := hbR n e w
      _ = _ := by
        change (1 - χ w.2.val) *
          ‖δ n (j e (endTimeCylinder K e (endTimeProduct K e w)))‖ = _
        rw [endTimeCylinder_endTimeProduct]
  have hbDom (n : ℕ) (q : P) : ‖b n q‖ ≤ ‖δ n q‖ := by
    rcases cover_by_physical_points S c q with hq | ⟨e, w, rfl⟩
    · exact le_of_eq ((congrArg (fun t : ℝ => ‖t‖) (hbC n q hq)).trans
        (Real.norm_of_nonneg (norm_nonneg _)))
    · rw [hbEnd n e w]
      exact weight_bound _ (hunit _) _
  have hblim := norm_square_limit δ hδ b hb hbDom
  choose a ha haC haR _ haRead using fun n : ℕ =>
    paste_read S hOpen hsep c hc (fun _ => (0 : U)) (fun e => E e n)
      MemLp.zero' (fun e => hE e n)
  let g := fun n q => ‖a n q‖ ^ 2
  have hg (n : ℕ) : Integrable (g n) μ := (ha n).norm.integrable_sq
  have hsplit (n : ℕ) : (∫ q, g n q ∂μ) =
      (∫ x, ‖E false n x‖ ^ 2 ∂ρ false) + (∫ x, ‖E true n x‖ ^ 2 ∂ρ true) := by
    have hcore : ∀ q ∈ C, g n q = (0 : ℝ) := by
      intro q hq
      simp only [g, haC n q hq, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have htail (e : Bool) : ∀ᵐ x ∂ρ e, g n (endRead e x) = ‖E e n x‖ ^ 2 := by
      filter_upwards [haRead n e] with x hx
      exact congrArg (fun z : U => ‖z‖ ^ 2) hx
    have H := (split_transport_of_integrable_read S hOpen hsep c hc (g n)
      (fun _ => 0) (fun e x => ‖E e n x‖ ^ 2) hcore htail (hg n)).2.2
    rw [integral_zero, zero_add] at H
    exact H
  have hglim : Tendsto (fun n => ∫ q, g n q ∂μ) atTop (𝓝 0) := by
    have ht := (hElim false).add (hElim true)
    rw [zero_add] at ht
    exact ht.congr' (Eventually.of_forall fun n => (hsplit n).symm)
  let D := fun n q => 2 * ((b n q) ^ 2 + g n q)
  obtain ⟨hD, hDlim⟩ := combine_square_limits (fun n q => (b n q) ^ 2) g
    (fun n => (hb n).integrable_sq) hg hblim hglim
  have hDEnd (n : ℕ) (e : Bool) (w : NativeEndCylinder K e) :
      D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n (j e w)‖ ^ 2 +
        ‖E e n (endTimeProduct K e w)‖ ^ 2) := by
    change 2 * ((b n (j e w)) ^ 2 + ‖a n (j e w)‖ ^ 2) = _
    rw [hbEnd, haR n e w, mul_pow]
  refine ⟨u, D, hu, huC, huR, hpres 0, hread, hD, ?_, hDlim, ?_, hDEnd, ?_⟩
  · intro n q
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro n q hq
    change 2 * ((b n q) ^ 2 + ‖a n q‖ ^ 2) = _
    rw [hbC n q hq, haC n q hq, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  · intro n e w ht
    constructor
    · exact (huR n e w).trans (hf0 e n (endTimeProduct K e w) ht)
    · rw [hDEnd, hχ1 w.2.val ht, hE0 e n (endTimeProduct K e w) ht]
      simp

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let P := NativeP S
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let U := EuclideanSpace ℝ (Fin 3)
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    ∀ v : ℕ → Lp V₂ 2 μ,
    ∀ f : ∀ e, ℕ → ℝ × EndBase K e → V₂,
    (∀ e n, MemLp (f e n) 2 (ρ e)) →
    (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) →
    ∀ δ : ℕ → Lp V₁ 2 μ, Tendsto δ atTop (𝓝 0) →
    ∀ E : ∀ e, ℕ → ℝ × EndBase K e → U,
    (∀ e n, MemLp (E e n) 2 (ρ e)) →
    (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
    (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) →
    ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1) →
    ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
      (∀ n, MemLp (u n) 2 μ) ∧
      (∀ n, ∀ q ∈ C, u n q = v n q) ∧
      (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
      (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
      (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
      (∀ n, Integrable (D n) μ) ∧
      (∀ n q, 0 ≤ D n q) ∧
      Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
      (∀ n, ∀ q ∈ C, D n q = 2 * ‖δ n q‖ ^ 2) ∧
      (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖δ n (j e w)‖ ^ 2 +
        ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
      (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
        u n (j e w) = 0 ∧ D n (j e w) = 0) := two_cut_ends_carry_a_null_physical_defect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsCarryANullPhysicalDefect
