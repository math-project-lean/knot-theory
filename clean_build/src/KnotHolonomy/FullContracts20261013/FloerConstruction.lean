import KnotHolonomy.FullContracts20261013.FloerObjects
import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import KnotHolonomy.ProofContracts20261013.RepresentationShared
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementGaugeClassification
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# TASK 034 proposal: finite count from an actual operator's determinant orientation

The operator-derived count mechanism. Actual ASD/Floer application requires
the literal analytic carrier and linearization bindings specified below.

The caller must instantiate M with the complete actual unparametrized moduli
space, and D x with its actual gauge-fixed and translation-reduced linearization.
A raw parametrized trajectory operator with a translation kernel is not suitable.
No integer-valued sign input, arbitrary reference trivialization, or infinite-set
fallback occurs below. Finite-dimensionality is mandatory: `finrank` alone would
otherwise give degree zero even for an infinite-dimensional space.

The geometry/analysis owner must prove FinitenessGoal, the finite-dimensional
kernel/cokernel obligations, and DimensionZeroGoal for that same actual M and D.
It must construct the actual determinant orientation family and the actual
transport/gluing maps; orientability and compatibility remain explicit output
obligations. Neither those results nor the actual carrier are supplied here.
-/

noncomputable section
open scoped BigOperators TensorProduct

namespace KnotHolonomy.FullContracts20261013.FloerConstruction.CountMechanism

universe u v w

section OneOperator

variable {E : Type v} {F : Type w}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

abbrev Cokernel (D : E →ₗ[ℝ] F) := F ⧸ D.range

/-- Obligations extracted from the actual Fredholm theorem, not new assumptions
inserted into an ASD configuration structure. -/
def FiniteKernelCokernelGoal (D : E →ₗ[ℝ] F) : Prop :=
  FiniteDimensional ℝ D.ker ∧ FiniteDimensional ℝ (Cokernel D)

/-- Regular isolated points require the reduced linearization to have zero kernel
and cokernel. Fredholm index zero alone is insufficient. -/
def RegularIsolatedGoal (D : E →ₗ[ℝ] F) : Prop :=
  D.ker = ⊥ ∧ D.range = ⊤

/-- Only usable together with actual finite-dimensional kernel/cokernel evidence. -/
def DimensionZeroGoal (D : E →ₗ[ℝ] F) : Prop :=
  Module.finrank ℝ D.ker = 0 ∧ Module.finrank ℝ (Cokernel D) = 0

/-- The determinant line of this very operator. The finite-dimensional hypotheses
are explicit parameters, preventing a silent use of infinite-dimensional
`finrank = 0` as the determinant construction. -/
abbrev DeterminantLine (D : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ D.ker] [FiniteDimensional ℝ (Cokernel D)] :=
  (⋀[ℝ]^(Module.finrank ℝ D.ker) D.ker) ⊗[ℝ]
    Module.Dual ℝ
      (⋀[ℝ]^(Module.finrank ℝ (Cokernel D)) (Cokernel D))

abbrev DeterminantOrientation (D : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ D.ker] [FiniteDimensional ℝ (Cokernel D)] :=
  Orientation ℝ (DeterminantLine D) (Fin 1)

/-- Canonical comparison for an acyclic operator: wedge^0 ker and wedge^0 coker
both identify canonically with ℝ. No arbitrary basis or sign choice is used. -/
def acyclicTrivialization (D : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ D.ker] [FiniteDimensional ℝ (Cokernel D)]
    (hK : Module.finrank ℝ D.ker = 0)
    (hC : Module.finrank ℝ (Cokernel D) = 0) :
    DeterminantLine D ≃ₗ[ℝ] ℝ :=
  let eK : (⋀[ℝ]^(Module.finrank ℝ D.ker) D.ker) ≃ₗ[ℝ] ℝ :=
    by
      rw [hK]
      exact exteriorPower.zeroEquiv ℝ D.ker
  let eC : (⋀[ℝ]^(Module.finrank ℝ (Cokernel D)) (Cokernel D)) ≃ₗ[ℝ] ℝ :=
    by
      rw [hC]
      exact exteriorPower.zeroEquiv ℝ (Cokernel D)
  (TensorProduct.congr eK
    (eC.symm.dualMap.trans (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ))).trans
    (TensorProduct.lid ℝ ℝ)

/-- Positive orientation is fixed by 1 in the actual real line. -/
def positiveRealOrientation : Orientation ℝ ℝ (Fin 1) :=
  (Module.Basis.singleton (Fin 1) ℝ).orientation

/-- A genuine determinant orientation compared with the canonical acyclic one.
The else branch is -1 because a real line has exactly two orientations. It is
not an arbitrary negative score and there is no zero/default case. -/
def pointSign (D : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ D.ker] [FiniteDimensional ℝ (Cokernel D)]
    (hK : Module.finrank ℝ D.ker = 0)
    (hC : Module.finrank ℝ (Cokernel D) = 0)
    (o : DeterminantOrientation D) : ℤ := by
  classical
  exact if Orientation.map (Fin 1) (acyclicTrivialization D hK hC) o =
      positiveRealOrientation then 1 else -1

/-- Algebraic verification target for the proposed implementation, not a supplied
geometric theorem or a hidden field in a count structure. -/
def PointSignComparisonGoal (D : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ D.ker] [FiniteDimensional ℝ (Cokernel D)]
    (hK : Module.finrank ℝ D.ker = 0)
    (hC : Module.finrank ℝ (Cokernel D) = 0)
    (o : DeterminantOrientation D) : Prop :=
  (pointSign D hK hC o = 1 ↔
    Orientation.map (Fin 1) (acyclicTrivialization D hK hC) o =
      positiveRealOrientation) ∧
  (pointSign D hK hC o = -1 ↔
    Orientation.map (Fin 1) (acyclicTrivialization D hK hC) o =
      -positiveRealOrientation)

end OneOperator

/-- The entire actual moduli space must be finite; replacing it by an arbitrary
finite subset would change the count and is not permitted. -/
def FinitenessGoal (M : Type u) : Prop := Finite M

section ActualFamily

variable {M : Type u} {E : M → Type v} {F : M → Type w}
variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
variable [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
variable (D : ∀ x, E x →ₗ[ℝ] F x)
variable [∀ x, FiniteDimensional ℝ (D x).ker]
variable [∀ x, FiniteDimensional ℝ (Cokernel (D x))]

/-- Raw count. There is intentionally no totalization on infinite moduli spaces.
Obtain this Fintype instance only after the actual FinitenessGoal is proved. -/
def rawCount [Fintype M]
    (hK : ∀ x, Module.finrank ℝ (D x).ker = 0)
    (hC : ∀ x, Module.finrank ℝ (Cokernel (D x)) = 0)
    (o : ∀ x, DeterminantOrientation (D x)) : ℤ :=
  ∑ x, pointSign (D x) (hK x) (hC x) (o x)

/-- A concrete comparison goal once an actual geometric determinant-line
transport e has been constructed. This does not construct e or prove the
existence/coherence of an orientation family. Actual gauge and gluing families
must be specified by the ASD owner before universally quantifying this goal. -/
def OrientationComparisonGoal
    (o : ∀ x, DeterminantOrientation (D x)) (x y : M)
    (e : DeterminantLine (D x) ≃ₗ[ℝ] DeterminantLine (D y)) : Prop :=
  Orientation.map (Fin 1) e (o x) = o y

end ActualFamily

end KnotHolonomy.FullContracts20261013.FloerConstruction.CountMechanism

namespace KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

/-- Actual curvature-zero native smooth connections on the original complement.
This is the smooth layer; weighted singular admissibility is a separate comparison. -/
def FlatConnection (K : Representative) :=
  {A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K // ∀ p, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.curvature A p = 0}

/-- Existing parallel-transport holonomy of this very connection, not a supplied representation. -/
def holonomy {K : Representative} (A : FlatConnection K) (b : Complement K) :
    FundamentalGroup (Complement K) b →* SU2 :=
  complementFlatHolonomy K A.val.val A.val.property.1 A.val.property.2 A.property b

/-- Literal positively oriented meridional conjugacy condition at the fixed frequency. -/
def MeridionalCondition (x : TargetSpectralPoint) (A : FlatConnection x.representative) : Prop :=
  ∃ u : SU2,
    holonomy A (targetBasepoint x.m) (targetBasedMeridian x.m) =
      u * KnotHolonomy.Family.SU2Characters.meridian (2 * Real.pi * (x.omega : ℝ)) * u⁻¹

/-- Flat connections satisfying the original geometric meridian condition. -/
def MeridionalFlatConnection (x : TargetSpectralPoint) :=
  {A : FlatConnection x.representative // MeridionalCondition x A}

/-- Restriction of the genuine smooth gauge relation, with no analytic membership claim. -/
def meridionalGaugeSetoid (x : TargetSpectralPoint) : Setoid (MeridionalFlatConnection x) where
  r A B := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.GaugeEquivalent A.val.val B.val.val
  iseqv := by
    constructor
    · intro A
      exact KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.gaugeEquivalent_refl A.val.val
    · intro A B h
      exact KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.gaugeEquivalent_symm h
    · intro A B C hAB hBC
      exact KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.gaugeEquivalent_trans hAB hBC

def MeridionalFlatQuotient (x : TargetSpectralPoint) := Quotient (meridionalGaugeSetoid x)

def meridionalFlatClass {x : TargetSpectralPoint} (A : MeridionalFlatConnection x) :
    MeridionalFlatQuotient x := Quotient.mk (meridionalGaugeSetoid x) A

/-- The actual based smooth gauge relation is retained separately from the unbased relation. -/
def meridionalBasedGaugeSetoid (x : TargetSpectralPoint) : Setoid (MeridionalFlatConnection x) where
  r A B := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.BasedGaugeEquivalent (targetBasepoint x.m) A.val.val B.val.val
  iseqv := by
    constructor
    · intro A
      exact (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.basedGaugeSetoid x.representative (targetBasepoint x.m)).iseqv.refl A.val.val
    · intro A B h
      exact (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.basedGaugeSetoid x.representative (targetBasepoint x.m)).iseqv.symm h
    · intro A B C hAB hBC
      exact (KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.basedGaugeSetoid x.representative (targetBasepoint x.m)).iseqv.trans hAB hBC

def MeridionalBasedFlatQuotient (x : TargetSpectralPoint) :=
  Quotient (meridionalBasedGaugeSetoid x)

/-- Irreducibility is the absence of a complex invariant line for the actual holonomy action. -/
def HolonomyIrreducible {K : Representative} (A : FlatConnection K) (b : Complement K) : Prop :=
  ¬ ∃ L : Submodule ℂ (Fin 2 → ℂ), Module.finrank ℂ L = 1 ∧
    ∀ (γ : FundamentalGroup (Complement K) b) (v : Fin 2 → ℂ), v ∈ L →
      ((holonomy A b γ : Matrix2).mulVec v) ∈ L

/-- Unbased irreducible smooth classes, retaining the reducible classes in the ambient quotient. -/
def IrreducibleMeridionalFlatClass (x : TargetSpectralPoint) :=
  {q : MeridionalFlatQuotient x // ∃ A : MeridionalFlatConnection x,
    meridionalFlatClass A = q ∧ HolonomyIrreducible A.val (targetBasepoint x.m)}

/-- Exact native smooth classification goal; the existing holonomy theorem supplies this layer.
It does not imply a singular weighted gauge equivalence. -/
def BasedHolonomyClassificationGoal : Prop :=
  ∀ (x : TargetSpectralPoint) (A B : MeridionalFlatConnection x),
    holonomy A.val (targetBasepoint x.m) = holonomy B.val (targetBasepoint x.m) ↔
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.BasedGaugeEquivalent (targetBasepoint x.m) A.val.val B.val.val

/-- Reuse the existing native holonomy theorem, changing only the bundled carrier. -/
theorem basedHolonomyClassification : BasedHolonomyClassificationGoal := by
  intro x A B
  unfold holonomy
  change complementFlatHolonomy (KnotHolonomy.Handoff20261011.TargetConvention.targetRepresentative x.m)
    A.val.val.val A.val.val.property.1 A.val.val.property.2 A.val.property (targetBasepoint x.m) =
    complementFlatHolonomy (KnotHolonomy.Handoff20261011.TargetConvention.targetRepresentative x.m)
    B.val.val.val B.val.val.property.1 B.val.val.property.2 B.val.property (targetBasepoint x.m) ↔ _
  rw [complementFlatHolonomy_eq_iff_basedGauge]
  constructor
  · rintro ⟨g, hg, hgs, hAB⟩
    refine ⟨⟨g, hgs⟩, hg, ?_⟩
    exact Subtype.ext hAB
  · rintro ⟨g, hg, hAB⟩
    refine ⟨g.val, hg, g.property, ?_⟩
    exact congrArg Subtype.val hAB

/-- Expose the full unbased holonomy relation, without silently using a framed representation. -/
def UnbasedHolonomyClassificationGoal : Prop :=
  ∀ (x : TargetSpectralPoint) (A B : MeridionalFlatConnection x),
    (∃ u : SU2, ∀ γ : FundamentalGroup (Complement x.representative) (targetBasepoint x.m),
      holonomy B.val (targetBasepoint x.m) γ =
        u * holonomy A.val (targetBasepoint x.m) γ * u⁻¹) ↔
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.GaugeEquivalent A.val.val B.val.val

end KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
