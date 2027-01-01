import P032TE05OriginalSurface
import P032TE05OrdinaryCocycles
import P032TE05CrossReadback

/-! Actual Raw surface specialization: every degree-two summand is the
literal original AW external cocycle, in both retained cohomology models. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW TE03.OriginalSurface TE04.CohomologyReceiver
open KnotHolonomy.Topology.SingularLoopClass
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "P₀" => SurfaceProduct x d n S

theorem actualOrdinaryTwoCrossProduct_toQuotient (w : actualOrdinaryTwoSummands x d n S) :
    singularCohomologyTwoEquiv P₀ (actualOrdinaryTwoCrossProduct x d n S w) =
      actualFullTwoCrossProduct x d n S (actualOrdinaryTwoSummandsEquiv x d n S w) :=
  (singularCohomologyTwoEquiv P₀).apply_symm_apply _

theorem actualFullTwoCrossProduct_raw_20
    (a : TE06.RationalFunctional Σ₀ 2) (b : TE06.RationalFunctional Σ₀ 0)
    (ha : TE06.OriginalRationalCocycle Σ₀ 2 a) (hb : TE06.OriginalRationalCocycle Σ₀ 0 b) :
    actualFullTwoCrossProduct x d n S (rationalCohomologyClass (chainComplexQ Σ₀) 2 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Σ₀) 0 b hb,(0,0)) =
      (originalTwoQuotientEquiv (SurfaceChains x d n S)).symm
        (originalRawCrossCocycleClass Σ₀ Σ₀ 2 0 a b ha hb) := by
  letI : ∀ q, FiniteDimensional ℚ ((chainComplexQ Σ₀).homology q) :=
    surface_chainHomology_finite x d n S
  exact originalFullTwoCrossProduct_20 Σ₀ Σ₀ a b ha hb

theorem actualOrdinaryTwoSummandsEquiv_raw_20
    (a : TE06.RationalFunctional Σ₀ 2) (b : TE06.RationalFunctional Σ₀ 0)
    (ha : TE06.OriginalRationalCocycle Σ₀ 2 a) (hb : TE06.OriginalRationalCocycle Σ₀ 0 b) :
    actualOrdinaryTwoSummandsEquiv x d n S (ordinaryClassOfRationalCocycle Σ₀ 2 a ha ⊗ₜ[ℚ]
        ordinaryClassOfRationalCocycle Σ₀ 0 b hb,(0,0)) = (rationalCohomologyClass (chainComplexQ Σ₀) 2 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Σ₀) 0 b hb,(0,0)) := by
  simp only [actualOrdinaryTwoSummandsEquiv,LinearEquiv.prodCongr_apply,
    TensorProduct.congr_tmul,map_zero,ordinaryClassOfRationalCocycle_readback]

theorem actualOrdinaryTwoCrossProduct_raw_20
    (a : TE06.RationalFunctional Σ₀ 2) (b : TE06.RationalFunctional Σ₀ 0)
    (ha : TE06.OriginalRationalCocycle Σ₀ 2 a) (hb : TE06.OriginalRationalCocycle Σ₀ 0 b) :
    actualOrdinaryTwoCrossProduct x d n S (ordinaryClassOfRationalCocycle Σ₀ 2 a ha ⊗ₜ[ℚ]
        ordinaryClassOfRationalCocycle Σ₀ 0 b hb,(0,0)) =
      ordinaryClassOfRationalCocycle P₀ 2 (TE06.originalRawCrossFunctional Σ₀ Σ₀ 2 0 a b)
        (originalRawCross_is_cocycle Σ₀ Σ₀ 2 0 a b ha hb) := by
  apply (singularCohomologyTwoEquiv P₀).injective
  rw [actualOrdinaryTwoCrossProduct_toQuotient,actualOrdinaryTwoSummandsEquiv_raw_20,
    singularCohomologyTwoEquiv_rationalClass]
  exact actualFullTwoCrossProduct_raw_20 x d n S a b ha hb

theorem actualFullTwoCrossProduct_raw_11
    (a : TE06.RationalFunctional Σ₀ 1) (b : TE06.RationalFunctional Σ₀ 1)
    (ha : TE06.OriginalRationalCocycle Σ₀ 1 a) (hb : TE06.OriginalRationalCocycle Σ₀ 1 b) :
    actualFullTwoCrossProduct x d n S (0,(rationalCohomologyClass (chainComplexQ Σ₀) 1 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Σ₀) 1 b hb,0)) =
      (originalTwoQuotientEquiv (SurfaceChains x d n S)).symm
        (originalRawCrossCocycleClass Σ₀ Σ₀ 1 1 a b ha hb) := by
  letI : ∀ q, FiniteDimensional ℚ ((chainComplexQ Σ₀).homology q) :=
    surface_chainHomology_finite x d n S
  exact originalFullTwoCrossProduct_11 Σ₀ Σ₀ a b ha hb

theorem actualOrdinaryTwoSummandsEquiv_raw_11
    (a : TE06.RationalFunctional Σ₀ 1) (b : TE06.RationalFunctional Σ₀ 1)
    (ha : TE06.OriginalRationalCocycle Σ₀ 1 a) (hb : TE06.OriginalRationalCocycle Σ₀ 1 b) :
    actualOrdinaryTwoSummandsEquiv x d n S (0,(ordinaryClassOfRationalCocycle Σ₀ 1 a ha ⊗ₜ[ℚ]
        ordinaryClassOfRationalCocycle Σ₀ 1 b hb,0)) = (0,(rationalCohomologyClass (chainComplexQ Σ₀) 1 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Σ₀) 1 b hb,0)) := by
  simp only [actualOrdinaryTwoSummandsEquiv,LinearEquiv.prodCongr_apply,
    TensorProduct.congr_tmul,map_zero,ordinaryClassOfRationalCocycle_readback]

theorem actualOrdinaryTwoCrossProduct_raw_11
    (a : TE06.RationalFunctional Σ₀ 1) (b : TE06.RationalFunctional Σ₀ 1)
    (ha : TE06.OriginalRationalCocycle Σ₀ 1 a) (hb : TE06.OriginalRationalCocycle Σ₀ 1 b) :
    actualOrdinaryTwoCrossProduct x d n S (0,(ordinaryClassOfRationalCocycle Σ₀ 1 a ha ⊗ₜ[ℚ]
        ordinaryClassOfRationalCocycle Σ₀ 1 b hb,0)) =
      ordinaryClassOfRationalCocycle P₀ 2 (TE06.originalRawCrossFunctional Σ₀ Σ₀ 1 1 a b)
        (originalRawCross_is_cocycle Σ₀ Σ₀ 1 1 a b ha hb) := by
  apply (singularCohomologyTwoEquiv P₀).injective
  rw [actualOrdinaryTwoCrossProduct_toQuotient,actualOrdinaryTwoSummandsEquiv_raw_11,
    singularCohomologyTwoEquiv_rationalClass]
  exact actualFullTwoCrossProduct_raw_11 x d n S a b ha hb

theorem actualFullTwoCrossProduct_raw_02
    (a : TE06.RationalFunctional Σ₀ 0) (b : TE06.RationalFunctional Σ₀ 2)
    (ha : TE06.OriginalRationalCocycle Σ₀ 0 a) (hb : TE06.OriginalRationalCocycle Σ₀ 2 b) :
    actualFullTwoCrossProduct x d n S (0,(0,rationalCohomologyClass (chainComplexQ Σ₀) 0 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Σ₀) 2 b hb)) =
      (originalTwoQuotientEquiv (SurfaceChains x d n S)).symm
        (originalRawCrossCocycleClass Σ₀ Σ₀ 0 2 a b ha hb) := by
  letI : ∀ q, FiniteDimensional ℚ ((chainComplexQ Σ₀).homology q) :=
    surface_chainHomology_finite x d n S
  exact originalFullTwoCrossProduct_02 Σ₀ Σ₀ a b ha hb

theorem actualOrdinaryTwoSummandsEquiv_raw_02
    (a : TE06.RationalFunctional Σ₀ 0) (b : TE06.RationalFunctional Σ₀ 2)
    (ha : TE06.OriginalRationalCocycle Σ₀ 0 a) (hb : TE06.OriginalRationalCocycle Σ₀ 2 b) :
    actualOrdinaryTwoSummandsEquiv x d n S (0,(0,ordinaryClassOfRationalCocycle Σ₀ 0 a ha ⊗ₜ[ℚ]
        ordinaryClassOfRationalCocycle Σ₀ 2 b hb)) = (0,(0,rationalCohomologyClass (chainComplexQ Σ₀) 0 a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Σ₀) 2 b hb)) := by
  simp only [actualOrdinaryTwoSummandsEquiv,LinearEquiv.prodCongr_apply,
    TensorProduct.congr_tmul,map_zero,ordinaryClassOfRationalCocycle_readback]

theorem actualOrdinaryTwoCrossProduct_raw_02
    (a : TE06.RationalFunctional Σ₀ 0) (b : TE06.RationalFunctional Σ₀ 2)
    (ha : TE06.OriginalRationalCocycle Σ₀ 0 a) (hb : TE06.OriginalRationalCocycle Σ₀ 2 b) :
    actualOrdinaryTwoCrossProduct x d n S (0,(0,ordinaryClassOfRationalCocycle Σ₀ 0 a ha ⊗ₜ[ℚ]
        ordinaryClassOfRationalCocycle Σ₀ 2 b hb)) =
      ordinaryClassOfRationalCocycle P₀ 2 (TE06.originalRawCrossFunctional Σ₀ Σ₀ 0 2 a b)
        (originalRawCross_is_cocycle Σ₀ Σ₀ 0 2 a b ha hb) := by
  apply (singularCohomologyTwoEquiv P₀).injective
  rw [actualOrdinaryTwoCrossProduct_toQuotient,actualOrdinaryTwoSummandsEquiv_raw_02,
    singularCohomologyTwoEquiv_rationalClass]
  exact actualFullTwoCrossProduct_raw_02 x d n S a b ha hb

#print axioms actualOrdinaryTwoCrossProduct_raw_20
#print axioms actualOrdinaryTwoCrossProduct_raw_11
#print axioms actualOrdinaryTwoCrossProduct_raw_02
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
