import CT06OriginalH2Class

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalCapAlgebra

open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT06OriginalH2Class

universe u
variable {X : Type u} [TopologicalSpace X]

/-- The literal SOURCE cap is additive in the evaluated, front cochain. -/
theorem originalCap_add (φ ψ : Cochain 2 X) :
    capTwoFour X (φ + ψ) = capTwoFour X φ + capTwoFour X ψ := by
  apply (integralSingularChainBasis 4 X).ext
  intro σ
  simp only [capTwoFour, Module.Basis.constr_basis, LinearMap.add_apply]
  exact add_zsmul _ _ _

theorem originalCap_sub (φ ψ : Cochain 2 X) :
    capTwoFour X (φ - ψ) = capTwoFour X φ - capTwoFour X ψ := by
  apply (integralSingularChainBasis 4 X).ext
  intro σ
  simp only [capTwoFour, Module.Basis.constr_basis, LinearMap.sub_apply]
  simpa only [sub_eq_add_neg] using
    sub_zsmul (integralSimplexChain 2 (faceTwoOfFour true σ))
      (φ (integralSimplexChain 2 (faceTwoOfFour false σ)))
      (ψ (integralSimplexChain 2 (faceTwoOfFour false σ)))

/-- The original representation relation singles out the actual H₂ class. -/
theorem original_representsH2_unique (c : Chain 2 X)
    {h k : integralSingularHomology 2 X} (hh : RepresentsH2 c h) (hk : RepresentsH2 c k) :
    h = k := by
  obtain ⟨hc, he⟩ := hh
  have hc' := (original_representsH2_iff_moduleClass c hc k).1 hk
  exact ((original_representsH2_iff_moduleClass c hc h).1 ⟨hc, he⟩).symm.trans hc'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalCapAlgebra
