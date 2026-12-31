import KnotHolonomy.ProofExecution20261113.OriginalTheActualDeckSumIsBothACoreTestAndATimeTest

noncomputable section

open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 65000
set_option maxHeartbeats 160000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8100

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "F" => ℝ × EuclideanSpace ℝ (Fin 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalAllProjectedPhysicalRowsAnnihilateTheOneLiftedChartTest

universe u

open KnotHolonomy.ProofExecution20261113.OriginalTheActualDeckSumIsBothACoreTestAndATimeTest

private theorem norm_left_rows
    (c : Q) (v : PiLp 2 (fun _ : Fin 4 => Q)) :
    ‖(WithLp.toLp 2 (fun i => c * v i) : PiLp 2 (fun _ : Fin 4 => Q))‖ =
      ‖c‖ * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change ‖c * v i‖ ^ 2 = ‖c‖ ^ 2 * ‖v i‖ ^ 2
  rw [norm_mul, mul_pow]

private theorem continuous_left_rows :
    Continuous (fun p : Q × PiLp 2 (fun _ : Fin 4 => Q) =>
      (WithLp.toLp 2 (fun i => p.1 * p.2 i) : PiLp 2 (fun _ : Fin 4 => Q))) := by
  have h : Continuous (fun p : Q × PiLp 2 (fun _ : Fin 4 => Q) =>
      fun i : Fin 4 => p.1 * p.2 i) := by
    refine continuous_pi ?_
    intro i
    exact continuous_fst.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 => Q) i).comp
      continuous_snd)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Q)).comp h

private theorem remove_unit
    (x c d : Q) (hc : ‖c‖ = 1) :
    x * star c * (c * d) = x * d := by
  have h : star c * c = (1 : Q) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hc]
    simp
  rw [mul_assoc x, ← mul_assoc (star c), h, one_mul]

private theorem make_correction
    {P : Type u} [MeasurableSpace P] {ν : Measure P}
    (f g : P → Q) (H₀ : Lp (PiLp 2 (fun _ : Fin 4 => Q)) 2 ν)
    (A Â : Fin 4 → P → Q) (hf : AEStronglyMeasurable f ν)
    (hbound : ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C)
    (hg : AEStronglyMeasurable g ν)
    (herr : ∀ᵐ p ∂ν, ‖g p‖ = 1 ∧ ∀ i, H₀ p i = g p * (Â i p - A i p)) :
    ∃ R : Lp (PiLp 2 (fun _ : Fin 4 => Q)) 2 ν,
      ∀ᵐ p ∂ν, ∀ i, R p i = f p * (Â i p - A i p) := by
  let c := fun p => f p * star (g p)
  let h : P → PiLp 2 (fun _ : Fin 4 => Q) :=
    fun p => WithLp.toLp 2 (fun i => c p * H₀ p i)
  have hc : AEStronglyMeasurable c ν :=
    hf.mul hg.star
  have hm : AEStronglyMeasurable h ν :=
    continuous_left_rows.comp_aestronglyMeasurable (hc.prodMk (Lp.aestronglyMeasurable H₀))
  obtain ⟨C, hC⟩ := hbound
  have hLp : MemLp h 2 ν := by
    refine (Lp.memLp H₀).of_le_mul (c := C) hm ?_
    filter_upwards [herr] with p hp
    have he : ‖h p‖ = ‖c p‖ * ‖H₀ p‖ := norm_left_rows (c p) (H₀ p)
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖f p * star (g p)‖ ≤ C
    rw [norm_mul, norm_star, hp.1, mul_one]
    exact hC p
  refine ⟨hLp.toLp h, ?_⟩
  filter_upwards [hLp.coeFn_toLp, herr] with p hp he
  intro i
  rw [hp]
  change f p * star (g p) * H₀ p i = f p * (Â i p - A i p)
  rw [he.2 i]
  exact remove_unit _ _ _ he.1

private theorem adjust_row (x u a a' : Q) :
    x - u * a' + u * (a' - a) = x - u * a := by
  rw [mul_sub, ← add_sub_assoc, sub_add_cancel]

theorem all_projected_physical_rows_annihilate_the_one_lifted_chart_test :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ]
      [IsLocallyFiniteMeasure μ] (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp Q 2 ν
    let F₁ := PiLp 2 (fun _ : Fin 4 => Q)
    let Y := Lp F₁ 2 ν
    let W := WithLp 2 (H × Y)
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D : Fin 4 → X → F)
      (B A Â : Fin 4 → ℝ × X → Q),
    Continuous σ → Injective σ → (∀ i, Continuous (D i)) →
    (∀ y, D 0 y = (1, 0)) →
    (∀ i, ContinuousOn (B i) (Ioo a b ×ˢ Set.univ) ∧
      ContinuousOn (Â i) (Ioo a b ×ˢ Set.univ)) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let Z := fun (U : F → Q) (p : ℝ × X) (i : Fin 4) =>
      fderiv ℝ U (ξ p) (D i p.2) + B i p * U (ξ p) - U (ξ p) * A i p
    ∀ (π : E → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (V K : Set E) (v : E → Q),
    let χ := ξ ∘ π
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∀ L : E → F →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
    ContinuousOn π K → MapsTo π K (Ioo a b ×ˢ Set.univ) →
    ∀ (g : ℝ × X → Q) (H₀ : Y),
    AEStronglyMeasurable g ν →
    (∀ᵐ p ∂ν, ‖g p‖ = 1 ∧ ∀ i, H₀ p i = g p * (Â i p - A i p)) →
    ∀ r : Y,
    (∀ q : W, (∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), u t = q.fst (t, y) ∧
          q.snd (t, y) 0 = deriv u t + B 0 (t, y) * u t - u t * A 0 (t, y)) →
      (∃ U : F → Q, (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        (∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i = Z U p i)) →
      (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) →
    ∃ U : F → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
      (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
      let g := fun p => ∑ i : Fin 4, ⟪r p i, Z U p i⟫_ℝ
      Integrable g ν ∧ (∫ p, g p ∂ν) = 0 ∧ (∀ p ∉ π '' K, g p = 0) := by
  intro X _ _ _ _ _ μ _ _ a b ν H F₁ Y W σ D B A Â hσ hinj hD hD₀ hBA ξ Z
    π Γ _ _ κ V K v χ hV hK hKV hvK hv hκ hact horb hχ L hL hdv hπ hwin g₀ H₀ hg₀ herr r hr
  obtain ⟨U, q₀, hU, hs, hvsum, hdsum, hrep₀, ht₀⟩ :=
    the_actual_deck_sum_is_both_a_core_test_and_a_time_test
      X μ a b σ D B Â hσ hinj hD hD₀ hBA π Γ κ V K v
      hV hK hKV hvK hv hκ hact horb hχ L hL hdv hπ hwin
  have hξ : Continuous ξ := continuous_fst.prodMk (hσ.comp continuous_snd)
  have hbnd : ∃ C : ℝ, ∀ p, ‖U (ξ p)‖ ≤ C := by
    have hcomp : IsCompact (χ '' K) := hK.image_of_continuousOn (hξ.comp_continuousOn hπ)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hU.continuous.continuousOn
    refine ⟨max C 0, ?_⟩
    intro p
    by_cases hp : ξ p ∈ tsupport U
    · exact (hC _ (hs hp)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
      exact le_max_right _ _
  obtain ⟨R, hR⟩ := make_correction (ν := ν) (fun p => U (ξ p)) g₀ H₀ A Â
    (hU.continuous.comp hξ).aestronglyMeasurable hbnd hg₀ herr
  let q : W := WithLp.toLp 2 (q₀.fst, q₀.snd + R)
  have hchange : ∀ᵐ p ∂ν, ∀ i, q.snd p i =
      q₀.snd p i + q₀.fst p * (Â i p - A i p) := by
    filter_upwards [Lp.coeFn_add q₀.snd R, hrep₀, hR] with p hp hf hR'
    intro i
    change (q₀.snd + R) p i = _
    rw [hp]
    change q₀.snd p i + R p i = _
    rw [hR' i, hf.1]
  have hrep : ∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i = Z U p i := by
    filter_upwards [hchange, hrep₀] with p hp hf
    refine ⟨hf.1, ?_⟩
    intro i
    rw [hp i, hf.2 i, hf.1]
    exact adjust_row _ _ _ _
  have ht : ∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), u t = q.fst (t, y) ∧
        q.snd (t, y) 0 = deriv u t + B 0 (t, y) * u t - u t * A 0 (t, y) := by
    have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hchange
    filter_upwards [ht₀, Measure.ae_ae_of_ae_prod hswap] with y hy hy'
    obtain ⟨u, hu, hua, hub, hut⟩ := hy
    refine ⟨u, hu, hua, hub, ?_⟩
    filter_upwards [hut, hy'] with t ht hc
    have he : q.snd (t, y) 0 =
        q₀.snd (t, y) 0 + q₀.fst (t, y) * (Â 0 (t, y) - A 0 (t, y)) := hc 0
    refine ⟨ht.1, ?_⟩
    rw [he, ht.2, ← ht.1]
    exact adjust_row _ _ _ _
  have hzero := hr q ht ⟨U, fun _ _ _ => hU.contDiffAt, hrep⟩
  refine ⟨U, hU, hs, hvsum, hdsum, ?_⟩
  intro g
  let s := fun p => ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ
  have hsg : s =ᵐ[ν] g := by
    filter_upwards [hrep] with p hp
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : Q => ⟪r p i, z⟫_ℝ) (hp.2 i)
  have hsint : Integrable s ν := by
    have hi := L2.integrable_inner (𝕜 := ℝ) r q.snd
    exact hi
  refine ⟨hsint.congr hsg, (integral_congr_ae hsg.symm).trans hzero, ?_⟩
  intro p hp
  have hout : ξ p ∉ tsupport U := by
    intro h
    obtain ⟨x, hx, he⟩ := hs h
    change ((π x).1, σ (π x).2) = (p.1, σ p.2) at he
    exact hp ⟨x, hx, Prod.ext (Prod.mk.inj he).1 (hinj (Prod.mk.inj he).2)⟩
  have hu : U (ξ p) = 0 := image_eq_zero_of_notMem_tsupport hout
  have hd : fderiv ℝ U (ξ p) = 0 := fderiv_of_notMem_tsupport ℝ hout
  have hz : ∀ i, Z U p i = 0 := by
    intro i
    simp [Z, hu, hd]
  exact Finset.sum_eq_zero fun i _ => by rw [hz i, inner_zero_right]

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ]
      [IsLocallyFiniteMeasure μ] (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp Q 2 ν
    let F₁ := PiLp 2 (fun _ : Fin 4 => Q)
    let Y := Lp F₁ 2 ν
    let W := WithLp 2 (H × Y)
    ∀ (σ : X → EuclideanSpace ℝ (Fin 3)) (D : Fin 4 → X → F)
      (B A Â : Fin 4 → ℝ × X → Q),
    Continuous σ → Injective σ → (∀ i, Continuous (D i)) →
    (∀ y, D 0 y = (1, 0)) →
    (∀ i, ContinuousOn (B i) (Ioo a b ×ˢ Set.univ) ∧
      ContinuousOn (Â i) (Ioo a b ×ˢ Set.univ)) →
    let ξ := fun p : ℝ × X => (p.1, σ p.2)
    let Z := fun (U : F → Q) (p : ℝ × X) (i : Fin 4) =>
      fderiv ℝ U (ξ p) (D i p.2) + B i p * U (ξ p) - U (ξ p) * A i p
    ∀ (π : E → ℝ × X) (Γ : Type) [Fintype Γ] [Group Γ] (κ : Γ → E → E)
      (V K : Set E) (v : E → Q),
    let χ := ξ ∘ π
    IsOpen V → IsCompact K → K ⊆ V → tsupport v ⊆ K →
    ContDiff ℝ 1 v → (∀ δ, ContDiff ℝ 1 (κ δ)) →
    (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
    (∀ x ∈ V, ∀ y ∈ V, χ x = χ y ↔ ∃ δ, κ δ x = y) →
    (∀ x ∈ V, ContDiffAt ℝ 1 χ x ∧
      ∃ D : E ≃L[ℝ] F, HasFDerivAt χ (D : E →L[ℝ] F) x) →
    ∀ L : E → F →L[ℝ] Q, (∀ x ∉ K, L x = 0) →
    (∀ x ∈ V, HasFDerivAt v ((L x).comp (fderiv ℝ χ x)) x) →
    ContinuousOn π K → MapsTo π K (Ioo a b ×ˢ Set.univ) →
    ∀ (g : ℝ × X → Q) (H₀ : Y),
    AEStronglyMeasurable g ν →
    (∀ᵐ p ∂ν, ‖g p‖ = 1 ∧ ∀ i, H₀ p i = g p * (Â i p - A i p)) →
    ∀ r : Y,
    (∀ q : W, (∀ᵐ y ∂μ, ∃ u : ℝ → Q, ContDiff ℝ 1 u ∧ u a = 0 ∧ u b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), u t = q.fst (t, y) ∧
          q.snd (t, y) 0 = deriv u t + B 0 (t, y) * u t - u t * A 0 (t, y)) →
      (∃ U : F → Q, (∀ y, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 U (t, σ y)) ∧
        (∀ᵐ p ∂ν, q.fst p = U (ξ p) ∧ ∀ i, q.snd p i = Z U p i)) →
      (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0) →
    ∃ U : F → Q, ContDiff ℝ 1 U ∧ tsupport U ⊆ χ '' K ∧
      (∀ x ∈ V, U (χ x) = ∑ δ, v (κ δ x)) ∧
      (∀ x ∈ V, fderiv ℝ U (χ x) = ∑ δ, L (κ δ x)) ∧
      let g := fun p => ∑ i : Fin 4, ⟪r p i, Z U p i⟫_ℝ
      Integrable g ν ∧ (∫ p, g p ∂ν) = 0 ∧ (∀ p ∉ π '' K, g p = 0) := all_projected_physical_rows_annihilate_the_one_lifted_chart_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllProjectedPhysicalRowsAnnihilateTheOneLiftedChartTest
