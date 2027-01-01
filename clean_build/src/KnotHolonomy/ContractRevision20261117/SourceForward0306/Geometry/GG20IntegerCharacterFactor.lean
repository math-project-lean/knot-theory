import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20ActualCapCharacter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczEquiv

def integerCharacterOnH1 {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (b : X) (chi : FundamentalGroup X b →* Multiplicative ℤ) : H1Z X →+ ℤ :=
  (MonoidHom.toAdditiveLeft (Abelianization.lift chi)).comp
    (degreeOneHurewiczZ b).symm.toAddEquiv.toAddMonoidHom

theorem integerCharacterOnH1_loop {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (b : X) (chi : FundamentalGroup X b →* Multiplicative ℤ) (γ : Path b b) :
    integerCharacterOnH1 b chi (loopClassZ γ) =
      Multiplicative.toAdd (chi (FundamentalGroup.fromPath ⟦γ⟧)) := by
  rw [← degreeOneHurewiczZ_loop b γ]
  change (MonoidHom.toAdditiveLeft (Abelianization.lift chi))
    ((degreeOneHurewiczZ b).symm ((degreeOneHurewiczZ b)
      (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))))) = _
  rw [LinearEquiv.symm_apply_apply]
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.integerCharacterOnH1
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.integerCharacterOnH1_loop
