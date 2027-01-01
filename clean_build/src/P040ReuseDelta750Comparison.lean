import P040ReuseDelta750Representative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
open Gauss730Coefficient Relative746
/-- Exact canonical comparison of the RESTRICTED-Q connecting map with the
ORIGINAL Q connecting map, with no class/orientation normalization premise. -/
theorem restricted_delta_comparison
    (S : ShortComplex (ChainComplex (ModuleCat ℚ) ℕ)) (hS : S.ShortExact) :
    (restrictedSequence S hS).δ 2 1 rfl ≫ (homologyComparison S.X₁ 1).hom =
      (homologyComparison S.X₃ 2).hom ≫ rationalRestriction.map (hS.δ 2 1 rfl) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := (homologyComparison S.X₃ 2).hom x
  obtain ⟨z₁,hz₁⟩ := (ModuleCat.epi_iff_surjective (S.X₁.homologyπ 1)).mp inferInstance
    (hS.δ 2 1 rfl y)
  obtain ⟨x₂,z₃,hd,hx,hz₃⟩ :=
    hS.moduleCat_exists_d_eq_of_δ_eq 2 1 rfl y z₁ hz₁.symm
  have he : (restrictChains.obj S.X₃).homologyπ 2 ((cycleComparison S.X₃ 2).inv z₃) = x := by
    apply (homologyComparison S.X₃ 2).toLinearEquiv.injective
    have hp := congrArg (fun f => f z₃) (inverseCycle_homology S.X₃ 2)
    exact hp.trans hz₃
  have hc := restricted_delta_on_lift S hS z₃ x₂ hx z₁ hd.symm
  rw [he,hz₃] at hc
  exact hc
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
