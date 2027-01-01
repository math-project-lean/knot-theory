import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeCompactSupport

/-! The literal ordinary transpose depends only on the true first germs
of the two smooth tests. No regularity of the rough value is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeTestGerms
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryReferenceCoefficients ActualOrdinaryReferenceGreen
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

theorem actualOrdinaryWeightedTranspose_test_germ
    (q : ASDGeometry.Complement S.completion) (v : Fin 4 → Model 4 → AdjointModel)
    (f1 f2 : Model 4 → AdjointModel) (F1 F2 : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (z : Model 4) (hf : f1 =ᶠ[𝓝 z] f2) (hF : ∀ c d, F1 c d =ᶠ[𝓝 z] F2 c d) :
    actualOrdinaryWeightedTranspose S q v f1 F1 z = actualOrdinaryWeightedTranspose S q v f2 F2 z := by
  have hvf := hf.eq_of_nhds
  have hd := hf.fderiv_eq (𝕜 := ℝ)
  have hvF (c d : Fin 4) := (hF c d).eq_of_nhds
  have hDF (c d : Fin 4) := (hF c d).fderiv_eq (𝕜 := ℝ)
  simp only [actualOrdinaryWeightedTranspose,ordinaryScalarSecondPairing,ordinaryRankTwoSecondPairing,
    ordinaryScalarDerivative,ordinaryTwoDerivative,hvf,hd,hvF,hDF]

#print axioms actualOrdinaryWeightedTranspose_test_germ
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeTestGerms
end
