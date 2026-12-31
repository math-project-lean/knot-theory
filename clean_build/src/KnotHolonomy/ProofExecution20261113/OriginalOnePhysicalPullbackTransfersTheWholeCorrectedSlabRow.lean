import KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest
import Mathlib.MeasureTheory.Function.Holder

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
open OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPullbackTransfersTheWholeCorrectedSlabRow

universe u

section Pullback

variable {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω}
  {Δ : Type} [MeasurableSpace Δ] {τ : Measure Δ}
  {π : Δ → Ω} {c : ℝ≥0∞}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

-- Change measure first. This also fixes which equivalence classes are used
-- when the coordinate map has a nontrivial null preimage.
set_option maxHeartbeats 2500000 in
private theorem restrict_measure
    (hc : c ≠ ⊤) (hle : τ.map π ≤ c • ν) :
    ∃ R : Lp E 2 ν →L[ℝ] Lp E 2 (τ.map π),
      (∀ z : Lp E 2 ν, ⇑(R z) =ᵐ[τ.map π] ⇑z) ∧
      ∀ z : Lp E 2 ν, ‖R z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖ := by
  let R : Lp E 2 ν →L[ℝ] Lp E 2 (τ.map π) :=
    Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2) hc hle
  have hR : ‖R‖ ≤ c.toReal ^ (1 / (2 : ℝ≥0∞)).toReal :=
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2) hc hle
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [hexp] at hR
  refine ⟨R, fun z => Lp.coeFn_LpToLpOfMeasureLeSMul (E := E) (p := 2) hc hle z, ?_⟩
  intro z
  exact (R.le_opNorm z).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg z))

-- The second map is isometric for precisely the pushforward measure.
set_option maxHeartbeats 2500000 in
private theorem lift_coordinates
    (hc : c ≠ ⊤) (hmeas : Measurable π) (hle : τ.map π ≤ c • ν) :
    ∃ L : Lp E 2 ν →L[ℝ] Lp E 2 τ,
      (∀ z : Lp E 2 ν, ⇑(L z) =ᵐ[τ] fun x => z (π x)) ∧
      ∀ z : Lp E 2 ν, ‖L z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖ := by
  obtain ⟨R, hR, hbound⟩ := restrict_measure E (τ := τ) (π := π) (ν := ν) hc hle
  have hp : MeasurePreserving π τ (τ.map π) := ⟨hmeas, rfl⟩
  let I : Lp E 2 (τ.map π) →ₗᵢ[ℝ] Lp E 2 τ :=
    Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ π hp
  let L : Lp E 2 ν →L[ℝ] Lp E 2 τ := I.toContinuousLinearMap.comp R
  refine ⟨L, ?_, ?_⟩
  · intro z
    have hcomp := Lp.coeFn_compMeasurePreserving (E := E) (p := 2) (R z) hp
    have hrep : (⇑(R z) ∘ π) =ᵐ[τ] (⇑z ∘ π) :=
      hp.quasiMeasurePreserving.ae_eq_comp (hR z)
    change ⇑(Lp.compMeasurePreserving π hp (R z)) =ᵐ[τ] (⇑z ∘ π)
    exact hcomp.trans hrep
  · intro z
    change ‖I (R z)‖ ≤ _
    exact (I.norm_map (R z)).trans_le (hbound z)

-- Use the bilinear API at abstract types. In particular the definitional
-- equality between holderL and holder does not unfold the evaluation map.
set_option maxHeartbeats 2500000 in
private theorem holder_action
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : G →L[ℝ] E →L[ℝ] Q) (hB : ‖B‖ ≤ 1) (v : Lp G ⊤ τ) :
    ∃ C : Lp E 2 τ →L[ℝ] Lp Q 2 τ,
      (∀ d : Lp E 2 τ, ⇑(C d) =ᵐ[τ] fun x => B (v x) (d x)) ∧
      ∀ d : Lp E 2 τ, ‖C d‖ ≤ ‖v‖ * ‖d‖ := by
  let C : Lp E 2 τ →L[ℝ] Lp Q 2 τ := B.holderL τ ⊤ 2 2 v
  have happ (d : Lp E 2 τ) : C d = B.holder 2 v d := rfl
  refine ⟨C, ?_, ?_⟩
  · intro d
    rw [happ d]
    exact B.coeFn_holder (p := ⊤) (q := 2) (r := 2) v d
  · intro d
    rw [happ d]
    have hleft : ‖B‖ * ‖v‖ ≤ ‖v‖ :=
      (mul_le_mul_of_nonneg_right hB (norm_nonneg v)).trans_eq (one_mul ‖v‖)
    exact (B.norm_holder_apply_apply_le (p := ⊤) (q := 2) (r := 2) v d).trans
      (mul_le_mul_of_nonneg_right hleft (norm_nonneg d))

set_option maxHeartbeats 2500000 in
private theorem coefficient_action
    (a : Δ → E →L[ℝ] Q) (ha : MemLp a ⊤ τ) :
    ∃ C : Lp E 2 τ →L[ℝ] Lp Q 2 τ,
      (∀ d : Lp E 2 τ, ⇑(C d) =ᵐ[τ] fun x => a x (d x)) ∧
      ∀ d : Lp E 2 τ, ‖C d‖ ≤ ‖ha.toLp a‖ * ‖d‖ := by
  let B : (E →L[ℝ] Q) →L[ℝ] E →L[ℝ] Q := ContinuousLinearMap.id ℝ (E →L[ℝ] Q)
  let v : Lp (E →L[ℝ] Q) ⊤ τ := ha.toLp a
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E →L[ℝ] Q)
  obtain ⟨C, hC, hnorm⟩ :=
    holder_action E (τ := τ) (G := E →L[ℝ] Q) (Q := Q) B hB v
  refine ⟨C, ?_, hnorm⟩
  intro d
  have hv : ⇑v =ᵐ[τ] a := ha.coeFn_toLp
  refine (hC d).trans ?_
  filter_upwards [hv] with x he
  exact congrArg (fun K : E →L[ℝ] Q => K (d x)) he

set_option maxHeartbeats 2500000 in
private theorem lift_with_coefficient
    (L : Lp E 2 ν →L[ℝ] Lp E 2 τ)
    (hL : ∀ z : Lp E 2 ν, ⇑(L z) =ᵐ[τ] fun x => z (π x))
    (hLnorm : ∀ z : Lp E 2 ν, ‖L z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖)
    (a : Δ → E →L[ℝ] Q) (ha : MemLp a ⊤ τ) :
    ∃ P : Lp E 2 ν →L[ℝ] Lp Q 2 τ,
      (∀ z : Lp E 2 ν, ⇑(P z) =ᵐ[τ] fun x => a x (z (π x))) ∧
      ∀ z : Lp E 2 ν, ‖P z‖ ≤ ‖ha.toLp a‖ * c.toReal ^ (1 / 2 : ℝ) * ‖z‖ := by
  obtain ⟨C, hC, hCnorm⟩ := coefficient_action E (Q := Q) (τ := τ) a ha
  refine ⟨C.comp L, ?_, ?_⟩
  · intro z
    refine (hC (L z)).trans ?_
    filter_upwards [hL z] with x hx
    exact congrArg (fun e : E => a x e) hx
  · intro z
    calc
      ‖C (L z)‖ ≤ ‖ha.toLp a‖ * ‖L z‖ := hCnorm _
      _ ≤ ‖ha.toLp a‖ * (c.toReal ^ (1 / 2 : ℝ) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hLnorm z) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm

end Pullback

section Rows

variable {H Y : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

set_option maxHeartbeats 2500000 in
private theorem bound_value_difference
    (P : H →L[ℝ] Z) (w g : H) (C : ℝ) (h : ‖w - g‖ ≤ C) :
    ‖P w - P g‖ ≤ ‖P‖ * C := by
  rw [← map_sub]
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

set_option maxHeartbeats 2500000 in
private theorem bound_residual_sum
    (T : Fin 4 → Y →L[ℝ] Z) (r f : Y) (h : ‖r‖ ≤ ‖f‖) :
    (∑ i, ‖T i r‖) ≤ (∑ i, ‖T i‖) * ‖f‖ := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact ((T i).le_opNorm r).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

-- The parent transfers an equality of two functionals. Put the minus
-- sign on the derivative functional so the row retains its original sum.
set_option maxHeartbeats 2500000 in
private theorem split_row
    (P : H →L[ℝ] Z) (T : Y →L[ℝ] Z) (h k : Z) :
    ∃ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      ∀ z d, ⟪T d, h⟫_ℝ + ⟪P z, k⟫_ℝ = 0 ↔ L z = K d := by
  let L : H →L[ℝ] ℝ := (innerSL ℝ k).comp P
  let K : Y →L[ℝ] ℝ := -((innerSL ℝ h).comp T)
  have hL (z : H) : L z = ⟪P z, k⟫_ℝ := by
    change ⟪k, P z⟫_ℝ = _
    exact real_inner_comm _ _
  have hK (d : Y) : K d = -⟪T d, h⟫_ℝ := by
    change -⟪h, T d⟫_ℝ = _
    exact congrArg Neg.neg (real_inner_comm _ _)
  refine ⟨L, K, ?_⟩
  intro z d
  rw [hL, hK, add_comm, add_eq_zero_iff_eq_neg]

set_option maxHeartbeats 2500000 in
private theorem transfer_row
    {W : Type u} (raw : Set W) (left : W → H) (right : W → Y)
    (g w : H) (f r : Y)
    (htransfer : ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      (∀ q ∈ raw, L (left q) = K (right q)) → L g = K f → L w = K r)
    (P : H →L[ℝ] Z) (T : Y →L[ℝ] Z) (h k : Z) :
    let row := fun (z : H) (d : Y) => ⟪T d, h⟫_ℝ + ⟪P z, k⟫_ℝ
    (∀ q ∈ raw, row (left q) (right q) = 0) → row g f = 0 → row w r = 0 := by
  intro row hraw hin
  obtain ⟨L, K, heq⟩ := split_row P T h k
  have hgraph (q : W) (hq : q ∈ raw) : L (left q) = K (right q) :=
    (heq (left q) (right q)).mp (hraw q hq)
  have hstart : L g = K f := (heq g f).mp hin
  exact (heq w r).mpr (htransfer L K hgraph hstart)

end Rows

set_option maxHeartbeats 4000000 in
theorem one_physical_pullback_transfers_the_whole_corrected_slab_row :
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
        ∀ (A₀ : E₄ → ℍᵣ →L[ℝ] ℍᵣ) (A₁ : Fin 4 → E₄ → F →L[ℝ] ℍᵣ)
          (h₀ : MemLp A₀ ⊤ τ) (h₁ : ∀ i, MemLp (A₁ i) ⊤ τ),
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A₀ u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => A₁ i u (d (π u))) ∧
          (∀ z, ‖P z‖ ≤ ‖h₀.toLp A₀‖ * c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ ‖(h₁ i).toLp (A₁ i)‖ * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ ‖P‖ * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ (∑ i, ‖T i‖) * ‖f‖ ∧
            ∀ (i : Fin 4) (h k : Z),
              let row := fun (z : H) (d : Y) => ⟪T i d, h⟫_ℝ + ⟪P z, k⟫_ℝ
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA raw hraw V J D
  obtain ⟨S, hS⟩ :=
    one_corrected_slab_pair_satisfies_every_first_and_adjoint_quaternion_test
      X μ a b B A hab hBA raw hraw
  have hcost := hS.2.2.2.1
  have hslab (g : H) (f : Y) :
      let w := g - J (S f)
      let r := f - D (S f)
      (∀ q ∈ raw, ⟪r, q.snd⟫_ℝ = 0) ∧ ‖r‖ ≤ ‖f‖ ∧
      ‖w - g‖ ≤ (b - a) * ‖f‖ ∧
      ∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
        (∀ q ∈ raw, L q.fst = K q.snd) → L g = K f → L w = K r := by
    intro w r
    have h := hcost g f
    have hres := h.2.2.2.2.2
    have hdiff := hres.2.2.2.2
    exact ⟨h.1, hres.1, hdiff.1, hdiff.2.2.1⟩
  refine ⟨S, hS.1, hS.2.1, ?_, ?_⟩
  · intro g f w r
    have h := hslab g f
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  intro U π c τ Z hc hmeas hle A₀ A₁ h₀ h₁
  obtain ⟨L₀, hL₀, hL₀norm⟩ :=
    lift_coordinates ℍᵣ (ν := ν) (τ := τ) (π := π) hc hmeas hle
  obtain ⟨P, hP, hPnorm⟩ :=
    lift_with_coefficient ℍᵣ (ν := ν) (τ := τ) (Q := ℍᵣ) (π := π) (c := c)
      L₀ hL₀ hL₀norm A₀ h₀
  obtain ⟨L₁, hL₁, hL₁norm⟩ :=
    lift_coordinates F (ν := ν) (τ := τ) (π := π) hc hmeas hle
  have hfamily (i : Fin 4) :
      ∃ T : Y →L[ℝ] Z,
        (∀ d : Y, ⇑(T d) =ᵐ[τ] fun x => A₁ i x (d (π x))) ∧
        ∀ d : Y, ‖T d‖ ≤ ‖(h₁ i).toLp (A₁ i)‖ * c.toReal ^ (1 / 2 : ℝ) * ‖d‖ :=
    lift_with_coefficient F (ν := ν) (τ := τ) (Q := ℍᵣ) (π := π) (c := c)
      L₁ hL₁ hL₁norm (A₁ i) (h₁ i)
  let T : Fin 4 → Y →L[ℝ] Z := fun i => Classical.choose (hfamily i)
  refine ⟨P, T, hP, fun i => (Classical.choose_spec (hfamily i)).1,
    hPnorm, fun i => (Classical.choose_spec (hfamily i)).2, ?_⟩
  intro g f w r
  have h := hslab g f
  refine ⟨bound_value_difference (H := H) (Z := Z) P w g ((b - a) * ‖f‖) h.2.2.1,
    bound_residual_sum (Y := Y) (Z := Z) T r f h.2.1, ?_⟩
  intro i htest ktest
  exact transfer_row (W := W) (H := H) (Y := Y) (Z := Z)
    (raw : Set W) (fun q : W => q.fst) (fun q : W => q.snd)
    g w f r h.2.2.2 P (T i) htest ktest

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
        ∀ (A₀ : E₄ → ℍᵣ →L[ℝ] ℍᵣ) (A₁ : Fin 4 → E₄ → F →L[ℝ] ℍᵣ)
          (h₀ : MemLp A₀ ⊤ τ) (h₁ : ∀ i, MemLp (A₁ i) ⊤ τ),
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A₀ u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => A₁ i u (d (π u))) ∧
          (∀ z, ‖P z‖ ≤ ‖h₀.toLp A₀‖ * c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ ‖(h₁ i).toLp (A₁ i)‖ * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ ‖P‖ * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ (∑ i, ‖T i‖) * ‖f‖ ∧
            ∀ (i : Fin 4) (h k : Z),
              let row := fun (z : H) (d : Y) => ⟪T i d, h⟫_ℝ + ⟪P z, k⟫_ℝ
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := one_physical_pullback_transfers_the_whole_corrected_slab_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPullbackTransfersTheWholeCorrectedSlabRow
