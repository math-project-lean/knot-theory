import P032TE05OriginalQuotient

/-! The original receiver applied to any constructed projection contraction,
in particular the tensor contraction assembled for TE05. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open QuotientDuality
open TE04.CohomologyReceiver
open KnotHolonomy.Geometry.SurfaceHomology

def originalProjectionDualOfContraction (C : RationalChains) (n : ℕ)
    (D : ProjectionContraction (previousDifferential C n) (C.d (n+1) n).hom) :
    originalCohomology C n ≃ₗ[ℚ] (LinearMap.range D.P →ₗ[ℚ] rationalCoefficient) :=
  cohomologyEquivProjectionDual D (chainDifferential_squared C n)

def originalProjectionRationalDualOfContraction (C : RationalChains) (n : ℕ)
    (D : ProjectionContraction (previousDifferential C n) (C.d (n+1) n).hom) :
    originalCohomology C n ≃ₗ[ℚ] Module.Dual ℚ (LinearMap.range D.P) :=
  (originalProjectionDualOfContraction C n D).trans (originalDualCoefficientEquiv _)

def originalTwoProjectionDualOfContraction (C : RationalChains)
    (D : ProjectionContraction (C.d 2 1).hom (C.d 3 2).hom) :
    OriginalCohomologyTwo C ≃ₗ[ℚ] (LinearMap.range D.P →ₗ[ℚ] rationalCoefficient) :=
  (originalTwoQuotientEquiv C).trans (originalProjectionDualOfContraction C 2 D)

def originalTwoProjectionRationalDualOfContraction (C : RationalChains)
    (D : ProjectionContraction (C.d 2 1).hom (C.d 3 2).hom) :
    OriginalCohomologyTwo C ≃ₗ[ℚ] Module.Dual ℚ (LinearMap.range D.P) :=
  (originalTwoQuotientEquiv C).trans (originalProjectionRationalDualOfContraction C 2 D)

theorem originalProjectionDualOfContraction_mk (C : RationalChains) (n : ℕ)
    (D : ProjectionContraction (previousDifferential C n) (C.d (n+1) n).hom)
    (a : cocycles (E := rationalCoefficient) (C.d (n+1) n).hom)
    (z : LinearMap.range D.P) :
    originalProjectionDualOfContraction C n D (Submodule.Quotient.mk a) z =
      a.val z.val := rfl

/-- The inverse extends the functional by the actual projection and then
takes its genuine cohomology class. -/
theorem originalProjectionDualOfContraction_symm (C : RationalChains) (n : ℕ)
    (D : ProjectionContraction (previousDifferential C n) (C.d (n+1) n).hom)
    (b : LinearMap.range D.P →ₗ[ℚ] rationalCoefficient) :
    (originalProjectionDualOfContraction C n D).symm b =
      Submodule.Quotient.mk (extendFromProjection D b) := by
  apply (originalProjectionDualOfContraction C n D).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (restriction_extend D b).symm

theorem originalTwoProjectionDualOfContraction_mk (C : RationalChains)
    (D : ProjectionContraction (C.d 2 1).hom (C.d 3 2).hom)
    (a : OriginalCycleTwo.{0} C) (z : LinearMap.range D.P) :
    originalTwoProjectionDualOfContraction C D (Submodule.Quotient.mk a) z =
      a.val z.val := rfl

theorem originalTwoProjectionRationalDualOfContraction_mk (C : RationalChains)
    (D : ProjectionContraction (C.d 2 1).hom (C.d 3 2).hom)
    (a : OriginalCycleTwo.{0} C) (z : LinearMap.range D.P) :
    originalTwoProjectionRationalDualOfContraction C D
      (Submodule.Quotient.mk a) z = (a.val z.val).down := rfl

theorem originalProjectionDual_mk (C : RationalChains) (n : ℕ)
    (a : cocycles (E := rationalCoefficient) (C.d (n+1) n).hom)
    (z : LinearMap.range (chainHomologyPart C n)) :
    originalProjectionDual C n (Submodule.Quotient.mk a) z = a.val z.val := by
  cases n <;> rfl

theorem originalProjectionRationalDual_mk (C : RationalChains) (n : ℕ)
    (a : cocycles (E := rationalCoefficient) (C.d (n+1) n).hom)
    (z : LinearMap.range (chainHomologyPart C n)) :
    originalProjectionRationalDual C n (Submodule.Quotient.mk a) z =
      (a.val z.val).down := by
  cases n <;> rfl

#print axioms originalTwoProjectionDualOfContraction
#print axioms originalTwoProjectionRationalDualOfContraction

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
