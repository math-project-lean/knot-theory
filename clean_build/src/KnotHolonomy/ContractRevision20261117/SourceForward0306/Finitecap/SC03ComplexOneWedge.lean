import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexWedgeConjAndPullback
noncomputable section
set_option autoImplicit false
open Set Function
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)

def complexOneCovector (a : A 1) : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)).symm a

theorem complexOneCovector_apply (a : A 1) (u : E) : complexOneCovector a u = a (fun _ => u) := rfl

/-- Unscaled shuffle wedge of a one-form against any degree, on the
literal real tangent slots and complex coefficients. -/
def complexWedge₁ (k : ℕ) (a : A 1) (b : A k) : A (k+1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((complexOneCovector a).smulRight b)

theorem complexWedge₁_apply (k : ℕ) (a : A 1) (b : A k) (v : Fin (k+1) → E) :
    complexWedge₁ k a b v =
      ∑ i : Fin (k+1), (-1 : ℤ) ^ (i : ℕ) • (a (fun _ => v i) * b (i.removeNth v)) := by
  unfold complexWedge₁
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem complexWedge₁_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (a : A 1) (b : A k) (J : F →L[ℝ] E) :
    (complexWedge₁ k a b).compContinuousLinearMap J =
      complexWedge₁ k (a.compContinuousLinearMap J) (b.compContinuousLinearMap J) := by
  ext v
  change complexWedge₁ k a b (J ∘ v) = _
  rw [complexWedge₁_apply,complexWedge₁_apply]
  rfl

theorem complexWedge₁_conj (k : ℕ) (a : A 1) (b : A k) :
    Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (complexWedge₁ k a b) =
      complexWedge₁ k (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap a)
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap b) := by
  ext v
  change star (complexWedge₁ k a b v) = _
  rw [complexWedge₁_apply,complexWedge₁_apply]
  simp [map_sum,map_zsmul,map_mul]

#print axioms complexWedge₁_apply
#print axioms complexWedge₁_comp
#print axioms complexWedge₁_conj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
