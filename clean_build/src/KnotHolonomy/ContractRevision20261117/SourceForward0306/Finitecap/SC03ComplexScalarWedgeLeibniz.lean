import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexOneWedge
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)

def nativeZeroScalar (a : A 0) : ℂ := a Fin.elim0

def complexWedge₀ (k : ℕ) (a : A 0) (b : A k) : A k := nativeZeroScalar a • b

theorem complexWedge₀_smooth (k : ℕ) (a : E → A 0) (b : E → A k) (U : Set E)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun z => complexWedge₀ k (a z) (b z)) U :=
  ((ContinuousAlternatingMap.apply ℝ E ℂ Fin.elim0).contDiff.comp_contDiffOn ha).smul hb

theorem complexWedge₀_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (a : A 0) (b : A k) (J : F →L[ℝ] E) :
    (complexWedge₀ k a b).compContinuousLinearMap J =
      complexWedge₀ k (a.compContinuousLinearMap J) (b.compContinuousLinearMap J) := by
  ext v
  change a Fin.elim0 * b (J ∘ v) = a (J ∘ Fin.elim0) * b (J ∘ v)
  have h : J ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → E) := Subsingleton.elim _ _
  rw [h]

theorem complexWedge₀_conj (k : ℕ) (a : A 0) (b : A k) :
    Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (complexWedge₀ k a b) =
      complexWedge₀ k (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap a)
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap b) := by
  ext v
  change star (a Fin.elim0 * b v) = star (a Fin.elim0) * star (b v)
  simp

theorem extDerivWithin_zero_eval (a : E → A 0) (U : Set E) (x w : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hU : UniqueDiffWithinAt ℝ U x) :
    extDerivWithin a U x (fun _ => w) = fderivWithin ℝ (fun y => nativeZeroScalar (a y)) U x w := by
  rw [extDerivWithin_apply ha hU,Fin.sum_univ_one]
  have h : ((0 : Fin 1).removeNth fun _ => w) = (Fin.elim0 : Fin 0 → E) := Subsingleton.elim _ _
  rw [h]
  simp [nativeZeroScalar]

theorem localWedgeLeibniz₀ (k : ℕ) (a : E → A 0) (b : E → A k) (U : Set E) (x : E)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x) :
    extDerivWithin (fun y => complexWedge₀ k (a y) (b y)) U x =
      complexWedge₁ k (extDerivWithin a U x) (b x) +
      complexWedge₀ (k+1) (a x) (extDerivWithin b U x) := by
  have hA := ha.differentiableOn (by simp) x hx
  have hB := hb.differentiableOn (by simp) x hx
  have hW := (complexWedge₀_smooth k a b U ha hb).differentiableOn (by simp) x hx
  ext v
  rw [ContinuousAlternatingMap.add_apply,extDerivWithin_apply hW hU,complexWedge₁_apply]
  change _ = _ + nativeZeroScalar (a x) * (extDerivWithin b U x) v
  rw [extDerivWithin_apply hB hU, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [extDerivWithin_zero_eval _ _ _ _ hA hU]
  let aa : E → ℂ := fun y => nativeZeroScalar (a y)
  let bb : E → ℂ := fun y => b y (i.removeNth v)
  have hAd : DifferentiableWithinAt ℝ aa U x :=
    (ContinuousAlternatingMap.apply ℝ E ℂ Fin.elim0).differentiableAt.comp_differentiableWithinAt x hA
  have hBd : DifferentiableWithinAt ℝ bb U x :=
    (ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).differentiableAt.comp_differentiableWithinAt x hB
  change (-1 : ℤ) ^ (i : ℕ) • fderivWithin ℝ (aa * bb) U x (v i) =
    (-1 : ℤ) ^ (i : ℕ) • (fderivWithin ℝ aa U x (v i) * bb x) +
      aa x * ((-1 : ℤ) ^ (i : ℕ) • fderivWithin ℝ bb U x (v i))
  rw [fderivWithin_mul hU hAd hBd]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,zsmul_eq_mul]
  ring

#print axioms complexWedge₀_smooth
#print axioms complexWedge₀_comp
#print axioms complexWedge₀_conj
#print axioms localWedgeLeibniz₀
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
