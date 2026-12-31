import KnotHolonomy.ProofExecution20261113.OriginalFourTrueGradientRowsGiveTheSixPairSquaredResidual

noncomputable section

open Filter MeasureTheory
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

local notation "V₁" => Model 4
local notation "V₂" => EuclideanSpace ℝ (Fin 6)
local notation "e₀" => EuclideanSpace.basisFun (Fin 4) ℝ
local notation "fst₆" => ASDGeometry.pairFirst
local notation "snd₆" => ASDGeometry.pairSecond
local notation "opp₆" => ASDGeometry.complementaryPair

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheSameFourScalarIntegralsForceThePhysicalProjectionToVanish

universe u

private theorem zero_projection (A β : V₂) (ε : ℝ) (hA : A = 0)
    (hβ : ∀ i : Fin 6, β i = 1 / 2 * (A i + ε * A (opp₆ i))) :
    β = 0 := by
  ext i
  simp [hβ i, hA]

/- Passing through the scalar expression avoids imposing any separate
   measurability condition on the witnesses in the active branch. -/
private theorem vanish_of_scalar_identity
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (β : P → V₂) (s t : P → ℝ) (r : Fin 4 → P → ℝ)
    (he : (fun q => ‖β q‖ ^ 2) =ᵐ[μ] (fun q => s q + t q - ∑ i, r i q))
    (hs : Integrable s μ) (ht : Integrable t μ)
    (hst : (∫ q, s q ∂μ) = -(∫ q, t q ∂μ))
    (hr : ∀ i, Integrable (r i) μ ∧ (∫ q, r i q ∂μ) = 0) :
    ∀ᵐ q ∂μ, β q = 0 := by
  have hsum : Integrable (fun q => ∑ i, r i q) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hr i).1)
  have hsum0 : (∫ q, ∑ i, r i q ∂μ) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => (hr i).1)]
    exact Finset.sum_eq_zero (fun i _ => (hr i).2)
  have hint : Integrable (fun q => ‖β q‖ ^ 2) μ :=
    ((hs.add ht).sub hsum).congr he.symm
  have hz : (∫ q, ‖β q‖ ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ q, s q + t q - ∑ i, r i q ∂μ := integral_congr_ae he
      _ = 0 := by
        have hplus : Integrable (fun q => s q + t q) μ := hs.add ht
        rw [integral_sub hplus hsum, integral_add hs ht, hsum0,
          hst, neg_add_cancel, sub_zero]
  have hnn : 0 ≤ᵐ[μ] (fun q => ‖β q‖ ^ 2) :=
    Filter.Eventually.of_forall (fun q => sq_nonneg ‖β q‖)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hz] with q hq
  change ‖β q‖ ^ 2 = 0 at hq
  simpa using hq

theorem only_the_same_four_scalar_integrals_force_the_physical_projection_to_vanish :
  ∀ (P : Type u) [MeasurableSpace P] (μ : Measure P)
    (y t : P → V₁) (D H : Fin 4 → P → V₁) (A β γ G : P → V₂) (ε : P → ℝ),
    (∀ᵐ q ∂μ, (ε q = 1 ∨ ε q = -1) ∧
      (∀ i : Fin 6, β q i = 1 / 2 * (A q i + ε q * A q (opp₆ i))) ∧
      ((A q = 0 ∧ G q = 0 ∧ t q = 0 ∧ ∀ i, H i q = 0) ∨
        (∃ (F : Fin 4 → V₁) (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
            (B : Fin 4 → Fin 4 → ℝ) (χ : ℝ),
          (∀ i, y q i = Y (F i)) ∧
          (∀ i l, D i q l = F l i) ∧
          (∀ k l, B k l = - B l k) ∧
          (∀ i l, H i q l = Y (e₀ i) * t q l - ∑ k, d k (e₀ i) * B k l) ∧
          (∀ i, G q i = B (fst₆ i) (snd₆ i)) ∧
          G q = χ • β q ∧
          (∀ i, A q i = χ * (d (fst₆ i) (F (snd₆ i)) - d (snd₆ i) (F (fst₆ i)) + γ q i))))) →
    Integrable (fun q => ⟪y q, t q⟫_ℝ) μ →
    Integrable (fun q => ⟪γ q, G q⟫_ℝ) μ →
    (∫ q, ⟪y q, t q⟫_ℝ ∂μ) = -(∫ q, ⟪γ q, G q⟫_ℝ ∂μ) →
    (∀ i, Integrable (fun q => ⟪D i q, H i q⟫_ℝ) μ ∧
      (∫ q, ⟪D i q, H i q⟫_ℝ ∂μ) = 0) →
    ∀ᵐ q ∂μ, β q = 0 := by
  intro P mP μ y t D H A β γ G ε hlocal hs ht hst hr
  refine vanish_of_scalar_identity μ β (fun q => ⟪y q, t q⟫_ℝ)
    (fun q => ⟪γ q, G q⟫_ℝ) (fun i q => ⟪D i q, H i q⟫_ℝ) ?_ hs ht hst hr
  filter_upwards [hlocal] with q hq
  obtain ⟨hε, hβ, hcase⟩ := hq
  rcases hcase with ⟨hA, hG, hzero, hH⟩ |
      ⟨F, Y, d, B, χ, hy, hD, hB, hH, hG, hscale, hA⟩
  · have hz := zero_projection (A q) (β q) (ε q) hA hβ
    simp [hz, hG, hzero, hH]
  · exact OriginalFourTrueGradientRowsGiveTheSixPairSquaredResidual.four_true_gradient_rows_give_the_six_pair_squared_residual
      (y q) (t q) (fun i => D i q) (fun i => H i q) (A q) (β q) (γ q) (G q)
      (ε q) hε hβ F Y d B χ hy hD hB hH hG hscale hA

private theorem checkedExpected :
  ∀ (P : Type u) [MeasurableSpace P] (μ : Measure P)
    (y t : P → V₁) (D H : Fin 4 → P → V₁) (A β γ G : P → V₂) (ε : P → ℝ),
    (∀ᵐ q ∂μ, (ε q = 1 ∨ ε q = -1) ∧
      (∀ i : Fin 6, β q i = 1 / 2 * (A q i + ε q * A q (opp₆ i))) ∧
      ((A q = 0 ∧ G q = 0 ∧ t q = 0 ∧ ∀ i, H i q = 0) ∨
        (∃ (F : Fin 4 → V₁) (Y : V₁ →L[ℝ] ℝ) (d : Fin 4 → V₁ →L[ℝ] ℝ)
            (B : Fin 4 → Fin 4 → ℝ) (χ : ℝ),
          (∀ i, y q i = Y (F i)) ∧
          (∀ i l, D i q l = F l i) ∧
          (∀ k l, B k l = - B l k) ∧
          (∀ i l, H i q l = Y (e₀ i) * t q l - ∑ k, d k (e₀ i) * B k l) ∧
          (∀ i, G q i = B (fst₆ i) (snd₆ i)) ∧
          G q = χ • β q ∧
          (∀ i, A q i = χ * (d (fst₆ i) (F (snd₆ i)) - d (snd₆ i) (F (fst₆ i)) + γ q i))))) →
    Integrable (fun q => ⟪y q, t q⟫_ℝ) μ →
    Integrable (fun q => ⟪γ q, G q⟫_ℝ) μ →
    (∫ q, ⟪y q, t q⟫_ℝ ∂μ) = -(∫ q, ⟪γ q, G q⟫_ℝ ∂μ) →
    (∀ i, Integrable (fun q => ⟪D i q, H i q⟫_ℝ) μ ∧
      (∫ q, ⟪D i q, H i q⟫_ℝ ∂μ) = 0) →
    ∀ᵐ q ∂μ, β q = 0 := only_the_same_four_scalar_integrals_force_the_physical_projection_to_vanish.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheSameFourScalarIntegralsForceThePhysicalProjectionToVanish
