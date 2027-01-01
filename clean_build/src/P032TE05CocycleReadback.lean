import P032TE05CrossProduct
import TE06OriginalExternalCocycle
import TE06OriginalRawAWCup

/-! Literal readback of all three degree-two summands. The constructed
isomorphism is the original external AW cocycle product on representatives. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open QuotientDuality
open TE03.PureAW
open TE04.CohomologyReceiver TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology

/-- Lift only the scalar universe of a genuine rational cocycle. -/
def rationalCocycleLift (C : RationalChains) (n : ℕ) (a : C.X n →ₗ[ℚ] ℚ)
    (ha : ∀ z, a (C.d (n+1) n z) = 0) :
    cocycles (E := rationalCoefficient) (C.d (n+1) n).hom :=
  ⟨originalCoefficientEquiv.symm.toLinearMap.comp a, by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change originalCoefficientEquiv.symm (a (C.d (n+1) n z)) = 0
    rw [ha,map_zero]⟩

def rationalCohomologyClass (C : RationalChains) (n : ℕ) (a : C.X n →ₗ[ℚ] ℚ)
    (ha : ∀ z, a (C.d (n+1) n z) = 0) : originalCohomology C n :=
  Submodule.Quotient.mk (rationalCocycleLift C n a ha)

theorem rationalCohomologyClass_projection (C : RationalChains) (n : ℕ)
    (a : C.X n →ₗ[ℚ] ℚ) (ha : ∀ z, a (C.d (n+1) n z) = 0)
    (z : LinearMap.range (chainHomologyPart C n)) :
    originalProjectionRationalDual C n (rationalCohomologyClass C n a ha) z = a z.val :=
  originalProjectionRationalDual_mk C n (rationalCocycleLift C n a ha) z

def originalTensorCocycleClass (X Y : TopCat.{0}) (p q : ℕ)
    (a : TE06.RationalFunctional X p) (b : TE06.RationalFunctional Y q)
    (ha : TE06.OriginalRationalCocycle X p a)
    (hb : TE06.OriginalRationalCocycle Y q b) :
    originalCohomology (awTotalComplex X Y) (p+q) :=
  rationalCohomologyClass (awTotalComplex X Y) (p+q)
    (TE06.originalTensorPairing X Y p q a b)
    (TE06.originalTensorPairing_is_cocycle X Y p q a b ha hb)

theorem originalRawCross_is_cocycle (X Y : TopCat.{0}) (p q : ℕ)
    (a : TE06.RationalFunctional X p) (b : TE06.RationalFunctional Y q)
    (ha : TE06.OriginalRationalCocycle X p a)
    (hb : TE06.OriginalRationalCocycle Y q b) :
    TE06.OriginalRationalCocycle (actualProduct X Y) (p+q)
      (TE06.originalRawCrossFunctional X Y p q a b) := by
  intro z
  have h := congrArg (fun f : (chainComplexQ (actualProduct X Y)).X (p+q+1) ⟶
      (awTotalComplex X Y).X (p+q) => f z)
    ((actualAWChainMap X Y).comm (p+q+1) (p+q))
  change (awTotalComplex X Y).d (p+q+1) (p+q) ((actualAWChainMap X Y).f (p+q+1) z) =
    (actualAWChainMap X Y).f (p+q) ((chainComplexQ (actualProduct X Y)).d (p+q+1) (p+q) z) at h
  change TE06.originalTensorPairing X Y p q a b
    ((actualAWChainMap X Y).f (p+q) ((chainComplexQ (actualProduct X Y)).d (p+q+1) (p+q) z)) = 0
  rw [← h]
  exact TE06.originalTensorPairing_is_cocycle X Y p q a b ha hb _

def originalRawCrossCocycleClass (X Y : TopCat.{0}) (p q : ℕ)
    (a : TE06.RationalFunctional X p) (b : TE06.RationalFunctional Y q)
    (ha : TE06.OriginalRationalCocycle X p a)
    (hb : TE06.OriginalRationalCocycle Y q b) :
    originalCohomology (chainComplexQ (actualProduct X Y)) (p+q) :=
  rationalCohomologyClass (chainComplexQ (actualProduct X Y)) (p+q)
    (TE06.originalRawCrossFunctional X Y p q a b)
    (originalRawCross_is_cocycle X Y p q a b ha hb)

theorem originalTensorFactorDual_rational_tmul (X Y : TopCat.{0}) (p q : ℕ)
    [FiniteDimensional ℚ ((chainComplexQ X).homology p)]
    [FiniteDimensional ℚ ((chainComplexQ Y).homology q)]
    (a : TE06.RationalFunctional X p) (b : TE06.RationalFunctional Y q)
    (ha : TE06.OriginalRationalCocycle X p a)
    (hb : TE06.OriginalRationalCocycle Y q b) :
    originalTensorFactorDual X Y p q
      (rationalCohomologyClass (chainComplexQ X) p a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) q b hb) =
    (TE06.tensorRationalFunctional X Y p q a b).comp
      (TensorRange.inclusion (chainHomologyPart (chainComplexQ X) p)
        (chainHomologyPart (chainComplexQ Y) q)) := by
  letI := chainProjection_finiteDimensional (chainComplexQ X) p
  letI := chainProjection_finiteDimensional (chainComplexQ Y) q
  apply TensorProduct.ext'
  intro u v
  change TensorProduct.dualDistribEquiv ℚ (chainProjectionImage X p) (chainProjectionImage Y q)
    (TensorProduct.congr (originalProjectionRationalDual (chainComplexQ X) p)
      (originalProjectionRationalDual (chainComplexQ Y) q)
      (rationalCohomologyClass (chainComplexQ X) p a ha ⊗ₜ[ℚ]
        rationalCohomologyClass (chainComplexQ Y) q b hb)) (u ⊗ₜ[ℚ] v) = _
  rw [TensorProduct.congr_tmul,TensorProduct.dualDistribEquiv_tmul_tmul,
    rationalCohomologyClass_projection,rationalCohomologyClass_projection]
  change b v.val * a u.val = TE06.tensorRationalFunctional X Y p q a b (u.val ⊗ₜ[ℚ] v.val)
  rw [TE06.tensorRationalFunctional_pure,mul_comm]

theorem tensorTwoProjectionDual_rationalClass (X Y : TopCat.{0})
    (a : (awTotalComplex X Y).X 2 →ₗ[ℚ] ℚ)
    (ha : ∀ z, a ((awTotalComplex X Y).d 3 2 z) = 0)
    (z : LinearMap.range (homologyTensorPTotal X Y 2).hom) :
    tensorTwoProjectionDual X Y (rationalCohomologyClass (awTotalComplex X Y) 2 a ha) z = a z.val :=
  originalTwoProjectionRationalDualOfContraction_mk (awTotalComplex X Y)
    (homologyTensorTwoContraction X Y) (rationalCocycleLift (awTotalComplex X Y) 2 a ha) z

theorem tensorTwoProjectionDual_originalClass (X Y : TopCat.{0})
    (a : (awTotalComplex X Y).X 2 →ₗ[ℚ] ℚ)
    (ha : ∀ z, a ((awTotalComplex X Y).d 3 2 z) = 0)
    (z : LinearMap.range (homologyTensorPTotal X Y 2).hom) :
    tensorTwoProjectionDual X Y ((originalTwoQuotientEquiv (awTotalComplex X Y)).symm
      (rationalCohomologyClass (awTotalComplex X Y) 2 a ha)) z = a z.val :=
  tensorTwoProjectionDual_rationalClass X Y a ha z

variable (X Y : TopCat.{0})
  [∀ n, FiniteDimensional ℚ ((chainComplexQ X).homology n)]
  [∀ n, FiniteDimensional ℚ ((chainComplexQ Y).homology n)]

theorem tensorTwoProjectionDual_cross (w : originalTwoCohomologySummands X Y) :
    tensorTwoProjectionDual X Y (originalTensorTwoCrossEquiv X Y w) =
      (homologyTwoImageEquiv X Y).dualMap (originalTwoSummandsDual X Y w) := by
  rw [originalTensorTwoCrossEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

theorem originalTwoSummandsDual_20_eval
    (a : originalCohomology (chainComplexQ X) 2 ⊗[ℚ] originalCohomology (chainComplexQ Y) 0)
    (z : homologyTwoSummands X Y) :
    originalTwoSummandsDual X Y (a,(0,0)) z = originalTensorFactorDual X Y 2 0 a z.1 := by
  change originalTensorFactorDual X Y 2 0 a z.1 +
    (originalTensorFactorDual X Y 1 1 0 z.2.1 + originalTensorFactorDual X Y 0 2 0 z.2.2) = _
  simp only [map_zero,LinearMap.zero_apply,add_zero]

theorem originalTwoSummandsDual_11_eval
    (a : originalCohomology (chainComplexQ X) 1 ⊗[ℚ] originalCohomology (chainComplexQ Y) 1)
    (z : homologyTwoSummands X Y) :
    originalTwoSummandsDual X Y (0,(a,0)) z = originalTensorFactorDual X Y 1 1 a z.2.1 := by
  change originalTensorFactorDual X Y 2 0 0 z.1 +
    (originalTensorFactorDual X Y 1 1 a z.2.1 + originalTensorFactorDual X Y 0 2 0 z.2.2) = _
  simp only [map_zero,LinearMap.zero_apply,zero_add,add_zero]

theorem originalTwoSummandsDual_02_eval
    (a : originalCohomology (chainComplexQ X) 0 ⊗[ℚ] originalCohomology (chainComplexQ Y) 2)
    (z : homologyTwoSummands X Y) :
    originalTwoSummandsDual X Y (0,(0,a)) z = originalTensorFactorDual X Y 0 2 a z.2.2 := by
  change originalTensorFactorDual X Y 2 0 0 z.1 +
    (originalTensorFactorDual X Y 1 1 0 z.2.1 + originalTensorFactorDual X Y 0 2 a z.2.2) = _
  simp only [map_zero,LinearMap.zero_apply,zero_add]

#print axioms originalTensorFactorDual_rational_tmul
#print axioms tensorTwoProjectionDual_cross

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
