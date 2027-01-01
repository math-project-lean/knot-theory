import P032TE05QuotientDuality
import P032TE05Contraction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! All projection and homotopy equations used by the quotient duality are
derived from the constructed B/H/L splitting of the given rational chain
complex. The quotient is then identified with Mathlib's actual homology. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open QuotientDuality

theorem chainDifferential_squared (C : RationalChains) (n : ℕ)
    (z : C.X (n+1)) :
    previousDifferential C n ((C.d (n+1) n).hom z) = 0 :=
  congrArg (fun f : C.X (n+1) ⟶ C.X (n-1) => f z)
    (C.d_comp_d (n+1) n (n-1))

/-- The contraction data used for duality has no unproved hypotheses. -/
def chainProjectionContraction (C : RationalChains) (n : ℕ) :
    ProjectionContraction (previousDifferential C n) (C.d (n+1) n).hom := by
  cases n with
  | zero =>
    refine {
      P := chainHomologyPart C 0
      Hlow := 0
      Hhigh := chainHAdj C 0
      idempotent := chainHomologyPart_idempotent C 0
      d_projection := ?_
      projection_d := chainHomologyPart_d C 0
      homotopy := ?_ }
    · exact chainHomologyPart_mem_cycles C 0
    · intro z
      exact (zero_add _).trans (chainContraction_zero C z)
  | succ n =>
    exact {
      P := chainHomologyPart C (n+1)
      Hlow := chainHAdj C n
      Hhigh := chainHAdj C (n+1)
      idempotent := chainHomologyPart_idempotent C (n+1)
      d_projection := chainHomologyPart_mem_cycles C (n+1)
      projection_d := chainHomologyPart_d C (n+1)
      homotopy := chainContraction_succ C n }

theorem chainProjectionContraction_P (C : RationalChains) (n : ℕ) :
    (chainProjectionContraction C n).P = chainHomologyPart C n := by
  cases n <;> rfl

abbrev chainCohomologyQuotient (C : RationalChains) (n : ℕ)
    (E : Type) [AddCommGroup E] [Module ℚ E] :=
  cohomology (E := E) (previousDifferential C n) (C.d (n+1) n).hom
    (chainDifferential_squared C n)

abbrev chainHomologyQuotient (C : RationalChains) (n : ℕ) :=
  homologyQuotient (previousDifferential C n) (C.d (n+1) n).hom
    (chainDifferential_squared C n)

theorem chain_next (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ n => exact ChainComplex.next_nat_succ n

/-- Mathlib's categorical homology is the actual cycles/boundaries quotient. -/
def chainHomologyQuotientEquiv (C : RationalChains) (n : ℕ) :
    C.homology n ≃ₗ[ℚ] chainHomologyQuotient C n :=
  ((C.homologyIsoSc' (n+1) n (n-1) (ChainComplex.prev ℕ n) (chain_next n)) ≪≫
    (C.sc' (n+1) n (n-1)).moduleCatHomologyIso).toLinearEquiv

theorem chain_boundary_range (C : RationalChains) (n : ℕ) :
    LinearMap.range (boundaryToCycles (previousDifferential C n)
      (C.d (n+1) n).hom (chainDifferential_squared C n)) =
    boundaryInCycles (chainBoundaries C n) (chainCycles C n) := by
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,rfl⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,Subtype.ext hw⟩

/-- The chosen H summand is the actual homology, in every degree. -/
def chainHomologyRepresentativeEquiv (C : RationalChains) (n : ℕ) :
    C.homology n ≃ₗ[ℚ]
      homologyRepresentatives (chainBoundaries C n) (chainCycles C n) :=
  (chainHomologyQuotientEquiv C n).trans
    ((Submodule.quotEquivOfEq _ _ (chain_boundary_range C n)).trans
      (homologyRepresentativeEquiv (chainBoundaries C n) (chainCycles C n)))

/-- The image of the constructed projection is the actual homology. -/
def chainHomologyProjectionEquiv (C : RationalChains) (n : ℕ) :
    C.homology n ≃ₗ[ℚ] LinearMap.range (chainHomologyPart C n) := by
  have e := homologyEquivProjection (chainProjectionContraction C n)
    (chainDifferential_squared C n)
  rw [chainProjectionContraction_P] at e
  exact (chainHomologyQuotientEquiv C n).trans e

/-- Finite dimensionality is transported from actual homology; no
finite-dimensionality of the singular chain groups is assumed. -/
theorem chainProjection_finiteDimensional (C : RationalChains) (n : ℕ)
    [FiniteDimensional ℚ (C.homology n)] :
    FiniteDimensional ℚ (LinearMap.range (chainHomologyPart C n)) :=
  FiniteDimensional.of_surjective (chainHomologyProjectionEquiv C n).toLinearMap
    (chainHomologyProjectionEquiv C n).surjective

theorem chainProjection_finiteDimensional_iff (C : RationalChains) (n : ℕ) :
    FiniteDimensional ℚ (LinearMap.range (chainHomologyPart C n)) ↔
      FiniteDimensional ℚ (C.homology n) := by
  constructor
  · intro h
    letI := h
    exact FiniteDimensional.of_surjective
      (chainHomologyProjectionEquiv C n).symm.toLinearMap
      (chainHomologyProjectionEquiv C n).symm.surjective
  · intro h
    letI := h
    exact chainProjection_finiteDimensional C n

/-- Actual cohomology is the dual of the image of the constructed chain
projection, for arbitrary coefficient modules over ℚ and arbitrary dimensions. -/
def chainCohomologyProjectionDual (C : RationalChains) (n : ℕ)
    (E : Type) [AddCommGroup E] [Module ℚ E] :
    chainCohomologyQuotient C n E ≃ₗ[ℚ]
      (LinearMap.range (chainHomologyPart C n) →ₗ[ℚ] E) := by
  have e := cohomologyEquivProjectionDual (E := E) (chainProjectionContraction C n)
    (chainDifferential_squared C n)
  rw [chainProjectionContraction_P] at e
  exact e

/-- Universal coefficients, proved from the actual B/H/L contraction and
quotients; this is a conclusion for every rational chain complex. -/
def chainActualUCT (C : RationalChains) (n : ℕ)
    (E : Type) [AddCommGroup E] [Module ℚ E] :
    chainCohomologyQuotient C n E ≃ₗ[ℚ] (C.homology n →ₗ[ℚ] E) :=
  (actualQuotientUCT (E := E) (chainProjectionContraction C n)
    (chainDifferential_squared C n)).trans
    (LinearEquiv.arrowCongr (chainHomologyQuotientEquiv C n).symm
      (LinearEquiv.refl ℚ E))

theorem chainActualUCT_mk (C : RationalChains) (n : ℕ)
    (E : Type) [AddCommGroup E] [Module ℚ E]
    (a : cocycles (E := E) (C.d (n+1) n).hom)
    (z : chainCycles C n) :
    chainActualUCT C n E
      ((coboundaries (previousDifferential C n) (C.d (n+1) n).hom
        (chainDifferential_squared C n)).mkQ a)
      ((chainHomologyQuotientEquiv C n).symm
        ((LinearMap.range (boundaryToCycles (previousDifferential C n)
          (C.d (n+1) n).hom (chainDifferential_squared C n))).mkQ z)) = a.val z.val := by
  change actualQuotientUCT (chainProjectionContraction C n) (chainDifferential_squared C n)
    ((coboundaries _ _ _).mkQ a)
    ((chainHomologyQuotientEquiv C n)
      ((chainHomologyQuotientEquiv C n).symm ((LinearMap.range _).mkQ z))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact actualQuotientUCT_mk_mk _ _ _ _

#print axioms chainHomologyRepresentativeEquiv
#print axioms chainCohomologyProjectionDual
#print axioms chainActualUCT

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
