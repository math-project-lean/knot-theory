import KnotHolonomy.ProofExecution20261113.OriginalThePulledPhysicalCorrectedSlabPairSatisfiesEveryFirstTestIntegral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalThePulledPhysicalCorrectedSlabPairSatisfiesEveryFirstTestIntegral

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFrameAndJacobianControlAllFivePulledSlabRows

universe u

section Coefficients

private abbrev Slots := PiLp 2 (fun _ : Fin 4 => ℍᵣ)

private def frameMap (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (z : E₄) : ℍᵣ →L[ℝ] ℍᵣ :=
  (A z).toContinuousLinearEquiv.toContinuousLinearMap

private def slotMap (k : Fin 4) : Slots →L[ℝ] ℍᵣ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℍᵣ) k

private def columnMap (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (M : Fin 4 → Fin 4 → E₄ → ℝ) (i : Fin 4) (z : E₄) : Slots →L[ℝ] ℍᵣ :=
  ∑ k : Fin 4, M k i z • (frameMap A z).comp (slotMap k)

private theorem columnMap_apply (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (M : Fin 4 → Fin 4 → E₄ → ℝ) (i : Fin 4) (z : E₄) (v : Slots) :
    columnMap A M i z v = ∑ k : Fin 4, M k i z • A z (v k) := by
  let L := fun k : Fin 4 => M k i z • (frameMap A z).comp (slotMap k)
  change (∑ k : Fin 4, L k) v = ∑ k : Fin 4, L k v
  rw [sum_apply]

private theorem columnMap_continuousOn {U : Set E₄}
    (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ)
    (hA : ContinuousOn (frameMap A) U)
    (hM : ∀ k i, ContinuousOn (M k i) U) (i : Fin 4) :
    ContinuousOn (columnMap A M i) U := by
  unfold columnMap
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hslot : ContinuousOn (fun _ : E₄ => slotMap k) U := continuousOn_const
  exact (hM k i).smul (hA.clm_comp hslot)

private theorem frameMap_bound (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (z : E₄) :
    ‖frameMap A z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro q
  change ‖A z q‖ ≤ 1 * ‖q‖
  simpa only [one_mul] using ((A z).norm_map q).le

private theorem entry_bound (m : Fin 4 → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hsq : ∑ k, (m k) ^ 2 ≤ K ^ 2) (k : Fin 4) :
    |m k| ≤ K := by
  have hterm : (m k) ^ 2 ≤ ∑ j, (m j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (m j) ^ 2)
      (fun j _ => sq_nonneg (m j)) (Finset.mem_univ k)
  have habs : |m k| ^ 2 ≤ K ^ 2 := by
    rw [sq_abs]
    exact hterm.trans hsq
  exact (sq_le_sq₀ (abs_nonneg _) hK).mp habs

private theorem columnMap_bound (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (M : Fin 4 → Fin 4 → E₄ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (i : Fin 4) (z : E₄) (hsq : ∑ k, (M k i z) ^ 2 ≤ K ^ 2) :
    ‖columnMap A M i z‖ ≤ 4 * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hterm (k : Fin 4) : ‖M k i z • A z (v k)‖ ≤ K * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, (A z).norm_map]
    exact mul_le_mul (entry_bound (fun j => M j i z) hK hsq k)
      (PiLp.norm_apply_le v k) (norm_nonneg _) hK
  rw [columnMap_apply]
  calc
    ‖∑ k : Fin 4, M k i z • A z (v k)‖
        ≤ ∑ k : Fin 4, ‖M k i z • A z (v k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 4, K * ‖v‖ :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ = 4 * K * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [mul_assoc]

-- Both the multiplier and the estimate must use the same restricted
-- measure. The bound still holds when the whole window has zero measure.
private theorem multiplier_on_window
    {D : Type} [NormedAddCommGroup D] {U : Set E₄} (hU : IsOpen U)
    (a : E₄ → D) (ha : ContinuousOn a U) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ z ∈ U, ‖a z‖ ≤ L) :
    ∃ h : MemLp a ⊤ (volume.restrict U), ‖h.toLp a‖ ≤ L := by
  have hm : AEStronglyMeasurable a (volume.restrict U) :=
    ha.aestronglyMeasurable hU.measurableSet
  have hb : ∀ᵐ z ∂volume.restrict U, ‖a z‖ ≤ L := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hbound z hz
  refine ⟨memLp_top_of_bound hm L hb, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_exponent_top hm]
  calc
    _ ≤ (ENNReal.ofReal L).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)
    _ = L := ENNReal.toReal_ofReal hL

private theorem actual_multipliers {U : Set E₄} (hU : IsOpen U)
    (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hA : ContinuousOn (frameMap A) U) (hM : ∀ k i, ContinuousOn (M k i) U)
    (hsq : ∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) :
    let τ := volume.restrict U
    ∃ (h₀ : MemLp (frameMap A) ⊤ τ)
      (h₁ : ∀ i, MemLp (columnMap A M i) ⊤ τ),
      ‖h₀.toLp (frameMap A)‖ ≤ 1 ∧
      ∀ i, ‖(h₁ i).toLp (columnMap A M i)‖ ≤ 4 * K := by
  intro τ
  obtain ⟨h₀, hn₀⟩ := multiplier_on_window hU (frameMap A) hA zero_le_one
    (fun z _ => frameMap_bound A z)
  have hcols (i : Fin 4) :
      ∃ h : MemLp (columnMap A M i) ⊤ τ,
        ‖h.toLp (columnMap A M i)‖ ≤ 4 * K :=
    multiplier_on_window hU (columnMap A M i)
      (columnMap_continuousOn A M hA hM i) (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hK)
      (fun z hz => columnMap_bound A M hK i z (hsq z hz i))
  exact ⟨h₀, fun i => (hcols i).choose, hn₀, fun i => (hcols i).choose_spec⟩

end Coefficients

section Pullback

variable {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} {τ : Measure E₄}
    {π : E₄ → Ω} {c : ℝ≥0∞}

private theorem unit_pullback
    (hπ : Measurable π) (hle : τ.map π ≤ c • ν)
    (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (g : Lp ℍᵣ 2 ν) (v : Lp ℍᵣ 2 τ)
    (hv : ⇑v =ᵐ[τ] fun z => frameMap A z (g (π z)))
    (hg : ∀ᵐ p ∂ν, ‖g p‖ = 1) :
    ∀ᵐ z ∂τ, ‖v z‖ = 1 := by
  have hscaled : ∀ᵐ p ∂c • ν, ‖g p‖ = 1 :=
    Measure.ae_smul_measure hg c
  have hmapped : ∀ᵐ p ∂τ.map π, ‖g p‖ = 1 :=
    hscaled.filter_mono (ae_mono hle)
  have hcomp : ∀ᵐ z ∂τ, ‖g (π z)‖ = 1 :=
    ae_of_ae_map hπ.aemeasurable hmapped
  filter_upwards [hv, hcomp] with z hz hg'
  rw [hz]
  exact ((A z).norm_map (g (π z))).trans hg'

private theorem column_pullback
    (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ)
    (M : Fin 4 → Fin 4 → E₄ → ℝ) (i : Fin 4)
    (d : Lp Slots 2 ν) (v : Lp ℍᵣ 2 τ)
    (hv : ⇑v =ᵐ[τ] fun z => columnMap A M i z (d (π z))) :
    ⇑v =ᵐ[τ] fun z => ∑ k : Fin 4, M k i z • A z (d (π z) k) := by
  filter_upwards [hv] with z hz
  exact hz.trans (columnMap_apply A M i z (d (π z)))

private theorem bound_from_multiplier {L C x y t : ℝ}
    (hL : L ≤ C) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (h : x ≤ L * t * y) : x ≤ C * t * y :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL ht) hy)

private theorem corrected_pair_bounds
    (P : Lp ℍᵣ 2 ν →L[ℝ] Lp ℍᵣ 2 τ)
    (T : Fin 4 → Lp Slots 2 ν →L[ℝ] Lp ℍᵣ 2 τ)
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hP : ∀ z, ‖P z‖ ≤ t * ‖z‖)
    (hT : ∀ i d, ‖T i d‖ ≤ 4 * K * t * ‖d‖)
    {a b : ℝ} (hab : a < b)
    (g w : Lp ℍᵣ 2 ν) (f r : Lp Slots 2 ν)
    (hw : ‖P w - P g‖ ≤ ‖P‖ * ((b - a) * ‖f‖))
    (hr : (∑ i, ‖T i r‖) ≤ (∑ i, ‖T i‖) * ‖f‖) :
    ‖P w - P g‖ ≤ t * ((b - a) * ‖f‖) ∧
    (∑ i, ‖T i r‖) ≤ 16 * K * t * ‖f‖ := by
  have hop : ‖P‖ ≤ t := P.opNorm_le_bound ht hP
  have hcols (i : Fin 4) : ‖T i‖ ≤ 4 * K * t :=
    (T i).opNorm_le_bound (by positivity) (hT i)
  have hsum : (∑ i, ‖T i‖) ≤ 16 * K * t := by
    calc
      _ ≤ ∑ _i : Fin 4, 4 * K * t := Finset.sum_le_sum (fun i _ => hcols i)
      _ = 16 * K * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hprod : 0 ≤ (b - a) * ‖f‖ :=
    mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _)
  exact ⟨hw.trans (mul_le_mul_of_nonneg_right hop hprod),
    hr.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))⟩

end Pullback

theorem the_actual_frame_and_jacobian_control_all_five_pulled_slab_rows :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖w - g‖ ≤ (b - a) * ‖f‖) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ ⊤ → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (i : Fin 4) (φ u : E₄ → ℍᵣ),
              MemLp φ 2 τ → MemLp u 2 τ →
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D
  obtain ⟨S, hleft, hunique, hcost, hpull⟩ :=
    the_pulled_physical_corrected_slab_pair_satisfies_every_first_test_integral
      X μ a b B A hab hBA raw hraw
  refine ⟨S, hleft, hunique, hcost, ?_⟩
  intro U π c τ Z hc hπ hle hU frame M K hK hframe hM hsq
  obtain ⟨h₀, h₁, hb₀, hb₁⟩ :=
    actual_multipliers hU frame M hK hframe hM hsq
  obtain ⟨P, T, hP, hT, hnP, hnT, hpair⟩ :=
    hpull U π c hc hπ hle (frameMap frame) (columnMap frame M) h₀ h₁
  have ht : 0 ≤ c.toReal ^ (1 / 2 : ℝ) := by positivity
  have hP' (z : H) : ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖ := by
    have h := bound_from_multiplier hb₀ ht (norm_nonneg z) (hnP z)
    rwa [one_mul] at h
  have hT' (i : Fin 4) (d : Y) :
      ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖ :=
    bound_from_multiplier (hb₁ i) ht (norm_nonneg d) (hnT i d)
  refine ⟨P, T, hP, ?_, hP', hT', ?_⟩
  · intro i d
    exact column_pullback (π := π) frame M i d (T i d) (hT i d)
  intro g f w r
  obtain ⟨hw, hr, hrow⟩ := hpair g f
  obtain ⟨hw', hr'⟩ :=
    corrected_pair_bounds P T hK ht hP' hT' hab g w f r hw hr
  exact ⟨hw', hr', unit_pullback hπ hle frame g (P g) (hP g), hrow⟩


private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ raw : Submodule ℝ W, (∀ q ∈ raw, Test q) →
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ R : Y →L[ℝ] V, (∀ f, ∀ q ∈ raw, ⟪f - D (R f), q.snd⟫_ℝ = 0) → R = S) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖w - g‖ ≤ (b - a) * ‖f‖) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ ⊤ → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (i : Fin 4) (φ u : E₄ → ℍᵣ),
              MemLp φ 2 τ → MemLp u 2 τ →
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := the_actual_frame_and_jacobian_control_all_five_pulled_slab_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFrameAndJacobianControlAllFivePulledSlabRows
