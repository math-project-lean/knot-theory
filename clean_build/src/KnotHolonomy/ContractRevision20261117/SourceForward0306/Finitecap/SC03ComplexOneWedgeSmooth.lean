import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexOneWedge
noncomputable section
set_option autoImplicit false
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)
local notation "H" k => (E →L[ℝ] (A k))

theorem complexOneCovector_norm (a : A 1) : ‖complexOneCovector a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro u
  rw [complexOneCovector_apply]
  simpa [Fin.prod_univ_one] using a.le_opNorm (fun _ => u)

theorem oneWedgePre_alt_bound (k : ℕ) (a : A 1) (b : A k) :
    ‖(complexOneCovector a).smulRight b‖ ≤ ‖a‖ * ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(complexOneCovector a v) • b‖ ≤ _
  rw [norm_smul]
  have ha := (complexOneCovector a).le_opNorm v
  calc
    ‖complexOneCovector a v‖ * ‖b‖ ≤ (‖complexOneCovector a‖ * ‖v‖) * ‖b‖ :=
      mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ (‖a‖ * ‖v‖) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (complexOneCovector_norm a) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

def oneWedgePreLinear (k : ℕ) : (A 1) →ₗ[ℝ] (A k) →ₗ[ℝ] (H k) :=
  LinearMap.mk₂ ℝ (fun a b => (complexOneCovector a).smulRight b)
    (by intro a b c; ext u v; simp only [ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.add_apply,complexOneCovector_apply,ContinuousAlternatingMap.add_apply,add_smul])
    (by intro c a b; ext u v; simp [complexOneCovector_apply,mul_assoc])
    (by intro a b c; ext u v; simp [smul_add])
    (by intro c a b; ext u v; simp [smul_comm (complexOneCovector a u) c])

def oneWedgeLinear (k : ℕ) : (A 1) →ₗ[ℝ] (A k) →ₗ[ℝ] (A (k+1)) :=
  let J : (H k) →L[ℝ] (A (k+1)) := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
  LinearMap.mk₂ ℝ (fun a b => J (oneWedgePreLinear k a b))
    (by intro a b c; rw [map_add, LinearMap.add_apply, map_add])
    (by intro t a b; rw [map_smul, LinearMap.smul_apply, map_smul])
    (by intro a b c; rw [map_add, map_add])
    (by intro t a b; rw [map_smul, map_smul])

theorem complexWedge₁_bound (k : ℕ) (a : A 1) (b : A k) :
    ‖complexWedge₁ k a b‖ ≤ (k+1 : ℝ) * ‖a‖ * ‖b‖ := by
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [complexWedge₁_apply]
  let P : ℝ := ‖a‖ * ‖b‖ * ∏ i, ‖v i‖
  have each (i : Fin (k+1)) : ‖(-1 : ℤ) ^ (i : ℕ) •
      (a (fun _ => v i) * b (i.removeNth v))‖ ≤ P := by
    have hA := a.le_opNorm (fun _ => v i)
    have hB := b.le_opNorm (i.removeNth v)
    simp only [Fin.prod_univ_one] at hA
    have hc : (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℂ) = (-1 : ℂ) ^ (i : ℕ) := by
      push_cast
      rfl
    rw [norm_zsmul ℂ,hc,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul]
    calc
      _ ≤ (‖a‖ * ‖v i‖) * (‖b‖ * ∏ j, ‖i.removeNth v j‖) :=
        mul_le_mul hA hB (norm_nonneg _) (by positivity)
      _ = P := by
        dsimp [P]
        rw [Fin.prod_univ_succAbove (fun j => ‖v j‖) i]
        simp only [Fin.removeNth]
        ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  dsimp [P]
  ring

def oneWedgeCLM (k : ℕ) : (A 1) →L[ℝ] ((A k) →L[ℝ] (A (k+1))) :=
  (oneWedgeLinear k).mkContinuous₂ (k+1 : ℝ) (fun a b => complexWedge₁_bound k a b)

theorem complexWedge₁_smooth {k : ℕ} {s : Set X} {a : X → A 1} {b : X → A k}
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) :
    ContDiffOn ℝ ∞ (fun z => complexWedge₁ k (a z) (b z)) s := by
  let L : (A 1) →L[ℝ] ((A k) →L[ℝ] (A (k+1))) := oneWedgeCLM k
  have hL : ContDiff ℝ ∞ (⇑L : (A 1) → ((A k) →L[ℝ] (A (k+1)))) :=
    @ContinuousLinearMap.contDiff ℝ (A 1) ((A k) →L[ℝ] (A (k+1))) _ _ _ _ _ ∞ L
  have hs := (hL.comp_contDiffOn ha).clm_apply hb
  change ContDiffOn ℝ ∞ (fun z => L (a z) (b z)) s at hs
  exact hs

#print axioms complexWedge₁_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
