import PD031024PairLES
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
/-- Only the actual middle cap identity is needed: endpoint errors are forced to
be killed by the adjacent differential, rather than assuming they vanish. -/
def middleHomotopy {S T : ShortComplex (ModuleCat.{0} ℚ)} (φ ψ : S ⟶ T)
    (a : S.X₂ ⟶ T.X₁) (b : S.X₃ ⟶ T.X₂)
    (h : φ.τ₂ = S.g ≫ b + a ≫ T.f + ψ.τ₂) : ShortComplex.Homotopy φ ψ where
  h₀ := φ.τ₁ - S.f ≫ a - ψ.τ₁
  h₁ := a
  h₂ := b
  h₃ := φ.τ₃ - b ≫ T.g - ψ.τ₃
  h₀_f := by
    rw [Preadditive.sub_comp,Preadditive.sub_comp,φ.comm₁₂,ψ.comm₁₂,h]
    simp only [Preadditive.comp_add,← Category.assoc,S.zero,zero_comp]
    abel
  g_h₃ := by
    rw [Preadditive.comp_sub,Preadditive.comp_sub,← φ.comm₂₃,← ψ.comm₂₃,h]
    simp only [Preadditive.add_comp,Category.assoc,T.zero,comp_zero]
    abel
  comm₁ := by abel
  comm₂ := h
  comm₃ := by abel

theorem homologyMap_eq_of_middle {S T : ShortComplex (ModuleCat.{0} ℚ)} (φ ψ : S ⟶ T)
    (a : S.X₂ ⟶ T.X₁) (b : S.X₃ ⟶ T.X₂)
    (h : φ.τ₂ = S.g ≫ b + a ≫ T.f + ψ.τ₂) :
    ShortComplex.homologyMap φ = ShortComplex.homologyMap ψ :=
  (middleHomotopy φ ψ a b h).homologyMap_congr
#print axioms homologyMap_eq_of_middle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
