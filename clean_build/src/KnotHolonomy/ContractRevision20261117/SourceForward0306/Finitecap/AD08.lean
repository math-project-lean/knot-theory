import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08Normalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08OriginalCube

/-!
# AD08: normalization of the retained original relative four-cocycle

The pointwise construction accepts the retained cocycle itself.  Its class is
the original CP050 alpha.  A separate closed instance uses literally the
CP046 injective factorization with the original rational injective structure.
The cycle used for evaluation is the rational image of the original signed
24-simplex cube, as constructed in `AD08OriginalCube`.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair
open KnotHolonomy.ContractRevision20261109.SourceOriginalCubeFourClass001
open KnotHolonomy.ContractRevision20261109.SourceOriginalCubeModelClass001
open KnotHolonomy.ContractRevision20261109.SourceRationalRelativeKronecker
open TauCeti.ChainComplex
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace AD08

abbrev R := rationalCoefficient
abbrev P := TopPair.toSSetPair.obj ambientFourPuncturedPair
abbrev C := ambientFourPuncturedPair.singularChainComplex R
abbrev D := ambientFourPuncturedPair.singularCochainComplex R ℚ R

/-- The supplied representative is retained as an actual cochain. -/
def underlying (φ : D.cycles 4) : C.X 4 ⟶ R := D.iCycles 4 φ

theorem underlying_closed (φ : D.cycles 4) : C.d 5 4 ≫ underlying φ = 0 :=
  d_comp_linearYonedaObj_iCycles 4 5 φ

def normalizedCochain (φ : D.cycles 4) : C.X 4 ⟶ R :=
  Normalization.normalized P (underlying φ)

def beta (φ : D.cycles 4) : C.X 3 ⟶ R :=
  Normalization.correction P (underlying φ)

theorem normalizedCochain_closed (φ : D.cycles 4) :
    C.d ((ComplexShape.up ℕ).next 4) 4 ≫ normalizedCochain φ = 0 := by
  have hφ : C.d ((ComplexShape.up ℕ).next 4) 4 ≫ underlying φ = 0 :=
    d_comp_linearYonedaObj_iCycles 4 _ φ
  rw [normalizedCochain, Normalization.normalized, ← Category.assoc,
    ← (AD07.Relative.relativeP P).comm _ _, Category.assoc, hφ, comp_zero]

def normalizedCocycle (φ : D.cycles 4) : D.cycles 4 :=
  cocycleOfComp ℚ R (normalizedCochain φ) (normalizedCochain_closed φ) (𝟙 R)

theorem normalizedCocycle_readback (φ : D.cycles 4) :
    underlying (normalizedCocycle φ) = normalizedCochain φ := by
  rw [underlying, normalizedCocycle, iCycles_cocycleOfComp, Category.comp_id]

theorem difference_eq_coboundary (φ : D.cycles 4) :
    underlying φ - normalizedCochain φ = C.d 4 3 ≫ beta φ :=
  Normalization.difference_eq_coboundary P (underlying φ) (underlying_closed φ)

/-- The coboundary uses the actual old linear-Yoneda differential, with its
original sign convention. -/
theorem difference_eq_actual_differential (φ : D.cycles 4) :
    underlying φ - normalizedCochain φ = D.d 3 4 (beta φ) := by
  rw [linearYonedaObj_d_apply]
  exact difference_eq_coboundary φ

theorem difference_eq_toCycles (φ : D.cycles 4) :
    φ - normalizedCocycle φ = D.toCycles 3 4 (beta φ) := by
  apply HomologicalComplex.moduleCat_iCycles_injective D 4
  rw [map_sub, linearYonedaObj_iCycles_toCycles_apply]
  change underlying φ - underlying (normalizedCocycle φ) = C.d 4 3 ≫ beta φ
  rw [normalizedCocycle_readback]
  exact difference_eq_coboundary φ

/-- This is a coboundary argument for the given representative, without
choosing another representative through the Kronecker equivalence. -/
theorem normalized_class_eq (φ : D.cycles 4) :
    D.homologyπ 4 (normalizedCocycle φ) = D.homologyπ 4 φ := by
  have h : D.homologyπ 4 φ - D.homologyπ 4 (normalizedCocycle φ) = 0 := by
    rw [← map_sub, difference_eq_toCycles]
    exact linearYonedaObj_homologyπ_toCycles_apply 3 4 (beta φ)
  exact (sub_eq_zero.mp h).symm

def normalizedClass (φ : D.cycles 4) :
    ambientFourPuncturedPair.singularCohomology R ℚ R 4 :=
  D.homologyπ 4 (normalizedCocycle φ)

theorem normalizedClass_eq_original (φ : D.cycles 4)
    (hφ : D.homologyπ 4 φ = originalCubeModelClass) :
    normalizedClass φ = originalCubeModelClass :=
  (normalized_class_eq φ).trans hφ

theorem normalized_class_cube (φ : D.cycles 4)
    (hφ : D.homologyπ 4 φ = originalCubeModelClass) :
    (ambientFourPuncturedPair.singularKronecker (R := R) (M := R) ℚ 4
      (normalizedClass φ)) originalAmbientCubeFourClassQ = ULift.up (1 : ℚ) := by
  rw [normalizedClass_eq_original φ hφ]
  exact originalCubeModelClass_normalized

/-- Evaluation is on the actual relative chain representative, rather than
on a homology class passed off as a chain. -/
theorem normalized_original_cube (φ : D.cycles 4)
    (hφ : D.homologyπ 4 φ = originalCubeModelClass) :
    normalizedCochain φ OriginalCube.chain = ULift.up (1 : ℚ) := by
  have h := congrArg (fun f : C.cycles 4 ⟶ R => f OriginalCube.cycle)
    (kronecker_homologyπ (k := ℚ) (X := C) (Y := R) 4 (normalizedCocycle φ))
  change (kronecker ℚ C R 4 (normalizedClass φ))
      (C.homologyπ 4 OriginalCube.cycle) =
        underlying (normalizedCocycle φ)
          (C.iCycles 4 OriginalCube.cycle) at h
  rw [OriginalCube.class_eq, normalizedCocycle_readback] at h
  exact h.symm.trans (normalized_class_cube φ hφ)

theorem original_cube_pointwise (φ : D.cycles 4) :
    normalizedCochain φ OriginalCube.chain = underlying φ OriginalCube.chain :=
  Normalization.on_cycle P (underlying φ) (underlying_closed φ)
    OriginalCube.chain OriginalCube.boundary

theorem beta_relative (φ : D.cycles 4) :
    (SSet.chainComplexMap P.hom R).f 3 ≫ (P.chainComplexπ R).f 3 ≫ beta φ = 0 :=
  Normalization.correction_relative P (underlying φ)

theorem ambient_kills_degenerate (φ : D.cycles 4)
    (z : (P.right.chainComplex R).X 4)
    (hz : z ∈ AD07.Normalization.degeneratePart P.right 4) :
    normalizedCochain φ ((P.chainComplexπ R).f 4 z) = 0 :=
  Normalization.kills_degeneratePart P (underlying φ) z hz

/-- Each original ambient degeneracy, specialized to the same original pair. -/
theorem ambient_kills_degeneracy (φ : D.cycles 4) (i : Fin 4) :
    AD07.Normalization.degeneracy P.right 3 i ≫ (P.chainComplexπ R).f 4 ≫
      normalizedCochain φ = 0 :=
  Normalization.kills_degeneracy P (underlying φ) i

/-- Each literal original degenerate simplex generator is annihilated. -/
theorem ambient_kills_degenerate_generator (φ : D.cycles 4)
    (i : Fin 4) (s : P.right _⦋3⦌) :
    P.right.ιChainComplex (P.right.σ i s) ≫ (P.chainComplexπ R).f 4 ≫
      normalizedCochain φ = 0 :=
  Normalization.kills_degenerate_generator P (underlying φ) i s

/-- The literal retained historical injective extension; the instance is the
same original rationalModuleInjective, not an unrelated choice. -/
def retainedFactorThru : C.X 4 ⟶ R := by
  letI := rationalModuleInjective R
  exact Injective.factorThru (C.homologyπ 4 ≫ originalCubeCoordinateQ) (C.iCycles 4)

theorem retainedFactorThru_closed :
    C.d ((ComplexShape.up ℕ).next 4) 4 ≫ retainedFactorThru = 0 := by
  letI := rationalModuleInjective R
  unfold retainedFactorThru
  rw [← C.toCycles_i, Category.assoc, Injective.comp_factorThru,
    toCycles_comp_homologyπ_assoc, zero_comp]

def retainedCocycle : D.cycles 4 :=
  cocycleOfComp ℚ R retainedFactorThru retainedFactorThru_closed (𝟙 R)

theorem retainedCocycle_readback : underlying retainedCocycle = retainedFactorThru := by
  rw [underlying, retainedCocycle, iCycles_cocycleOfComp, Category.comp_id]

theorem retainedCocycle_sameOriginalAlpha :
    D.homologyπ 4 retainedCocycle = originalCubeModelClass := by
  letI := rationalModuleInjective R
  refine rationalRelativeClass_unique ambientFourPuncturedPair R R 4 originalCubeCoordinateQ _ ?_
  change kronecker ℚ C R 4
      (homologyClassOfComp ℚ R retainedFactorThru retainedFactorThru_closed (𝟙 R)) =
    originalCubeCoordinateQ
  rw [← cancel_epi (C.homologyπ 4), homologyπ_kronecker_homologyClassOfComp,
    Category.comp_id, retainedFactorThru, Injective.comp_factorThru]

end AD08

/-- Complete AD08 output for the retained representative of the original
alpha.  Every field is proved by `AD08.ofRetained` from the original AD07. -/
structure AD08Data (φ : AD08.D.cycles 4) where
  normalized : AD08.D.cycles 4
  correction : AD08.C.X 3 ⟶ AD08.R
  normalized_formula : AD08.underlying normalized =
    (AD07.Relative.relativeP AD08.P).f 4 ≫ AD08.underlying φ
  correction_formula : correction =
    (AD07.Relative.relativeHomotopy AD08.P).hom 3 4 ≫ AD08.underlying φ
  coboundary : AD08.underlying φ - AD08.underlying normalized =
    AD08.C.d 4 3 ≫ correction
  correction_relative : (SSet.chainComplexMap AD08.P.hom AD08.R).f 3 ≫
    (AD08.P.chainComplexπ AD08.R).f 3 ≫ correction = 0
  class_retained : AD08.D.homologyπ 4 normalized = AD08.D.homologyπ 4 φ
  class_original : AD08.D.homologyπ 4 normalized = originalCubeModelClass
  original_cube_value : AD08.underlying normalized
    AD08.OriginalCube.chain =
    ULift.up (1 : ℚ)
  ambient_degenerate : ∀ z : (AD08.P.right.chainComplex AD08.R).X 4,
    z ∈ AD07.Normalization.degeneratePart AD08.P.right 4 →
      AD08.underlying normalized
        ((AD08.P.chainComplexπ AD08.R).f 4 z) = 0

namespace AD08

def ofRetained (φ : D.cycles 4) (hφ : D.homologyπ 4 φ = originalCubeModelClass) :
    AD08Data φ where
  normalized := normalizedCocycle φ
  correction := beta φ
  normalized_formula := normalizedCocycle_readback φ
  correction_formula := rfl
  coboundary := by rw [normalizedCocycle_readback]; exact difference_eq_coboundary φ
  correction_relative := beta_relative φ
  class_retained := normalized_class_eq φ
  class_original := normalizedClass_eq_original φ hφ
  original_cube_value := by rw [normalizedCocycle_readback]; exact normalized_original_cube φ hφ
  ambient_degenerate := by
    intro z hz
    rw [normalizedCocycle_readback]
    exact ambient_kills_degenerate φ z hz

/-- Closed original instance: no new geometric, numerical or normalization
assumption is taken as an argument. -/
def actual : AD08Data retainedCocycle :=
  ofRetained retainedCocycle retainedCocycle_sameOriginalAlpha

theorem actual_class_eq_original : normalizedClass retainedCocycle = originalCubeModelClass :=
  actual.class_original

theorem actual_cube_value : normalizedCochain retainedCocycle OriginalCube.chain =
    ULift.up (1 : ℚ) :=
  normalized_original_cube retainedCocycle retainedCocycle_sameOriginalAlpha

theorem actual_class_cube :
    (ambientFourPuncturedPair.singularKronecker (R := R) (M := R) ℚ 4
      (normalizedClass retainedCocycle)) originalAmbientCubeFourClassQ = ULift.up (1 : ℚ) :=
  normalized_class_cube retainedCocycle retainedCocycle_sameOriginalAlpha

#print axioms difference_eq_actual_differential
#print axioms normalized_class_eq
#print axioms normalized_original_cube
#print axioms ambient_kills_degenerate
#print axioms retainedCocycle_sameOriginalAlpha
#print axioms ofRetained
#print axioms actual
#print axioms actual_cube_value

end AD08
end KnotHolonomy.ContractRevision20261117.SourceForward0306
