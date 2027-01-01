import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import CT01LiteralRationalHomologyDenominators

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option warningAsError false

open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalCoefficient

variable {M V ι : Type*} [AddCommGroup M] [Module ℤ M]
  [AddCommGroup V] [vZ : Module ℤ V] [vQ : Module ℚ V]

/-- Integer scalar actions are unique. The explicit scalar dictionaries here
also account for the original ModuleCat integral action. -/
local instance rationalTower :
    @IsScalarTower ℤ ℚ V
      ⟨fun z q => algebraMap ℤ ℚ z * q⟩ ⟨vQ.smul⟩ ⟨vZ.smul⟩ := by
  refine @IsScalarTower.mk ℤ ℚ V
    ⟨fun z q => algebraMap ℤ ℚ z * q⟩ ⟨vQ.smul⟩ ⟨vZ.smul⟩ ?_
  intro z q v
  change ((z : ℚ) * q) • v = vZ.smul z (q • v)
  rw [mul_smul]
  exact (Int.cast_smul_eq_zsmul ℚ z (q • v)).trans
    (int_smul_eq_zsmul vZ z (q • v)).symm

/-- Clearing the actual rational denominators and a torsion integral kernel
are precisely the universal localization conditions for integral homology. -/
def localizedOfDenominators (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x)
    (ht : ∀ x : M, c x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0) :
    IsLocalizedModule (nonZeroDivisors ℤ) c where
  map_units s := (isLocalizedModule_id (nonZeroDivisors ℤ) V ℚ).map_units s
  surj y := by
    obtain ⟨m, hm, x, hx⟩ := hc y
    refine ⟨(x, ⟨(m : ℤ), ?_⟩), ?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt hm)
    · simpa only [Submonoid.smul_def, Nat.cast_smul_eq_nsmul] using hx
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨m, hm, hx⟩ := ht (x₁ - x₂) (by rw [map_sub, h, sub_self])
    refine ⟨⟨(m : ℤ), ?_⟩, ?_⟩
    · exact mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt hm)
    · simpa only [Submonoid.smul_def, Nat.cast_smul_eq_nsmul,
        smul_sub, sub_eq_zero] using hx

/-- The rational basis consists of the literal images of the integral basis
under the actual coefficient map; it is not an independently selected basis. -/
def localizedBasis (b : Module.Basis ι ℤ M) (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x)
    (ht : ∀ x : M, c x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0) :
    Module.Basis ι ℚ V := by
  letI := localizedOfDenominators c hc ht
  exact b.ofIsLocalizedModule ℚ (nonZeroDivisors ℤ) c

theorem localizedBasis_apply (b : Module.Basis ι ℤ M) (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x)
    (ht : ∀ x : M, c x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0) (i : ι) :
    localizedBasis b c hc ht i = c (b i) := by
  letI := localizedOfDenominators c hc ht
  exact b.ofIsLocalizedModule_apply ℚ (nonZeroDivisors ℤ) c i

theorem localizedBasis_finrank [Fintype ι]
    (b : Module.Basis ι ℤ M) (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x)
    (ht : ∀ x : M, c x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0) :
    Module.finrank ℚ V = Fintype.card ι :=
  Module.finrank_eq_card_basis (localizedBasis b c hc ht)

theorem localizedBasis_finite [Finite ι]
    (b : Module.Basis ι ℤ M) (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x)
    (ht : ∀ x : M, c x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0) :
    Module.Finite ℚ V :=
  Module.Finite.of_basis (localizedBasis b c hc ht)

/-- The integral rank and rational dimension agree for every module under
this actual localization, including modules with torsion. No freeness
assumption is used in this rank equality. -/
theorem localized_finrank_eq (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x)
    (ht : ∀ x : M, c x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0) :
    Module.finrank ℚ V = Module.finrank ℤ M := by
  letI := localizedOfDenominators c hc ht
  exact (IsLocalization.finrank_eq ℚ (nonZeroDivisors ℤ) le_rfl).trans
    (IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) c le_rfl)

/-- Vanishing of integral homology gives vanishing of this same rational
homology via the proved actual denominator-clearing statement. -/
theorem subsingletonOfClearing [Subsingleton M] (c : M →ₗ[ℤ] V)
    (hc : ∀ y : V, ∃ m : ℕ, 0 < m ∧ ∃ x : M, m • y = c x) :
    Subsingleton V := by
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨m, hm, x, hx⟩ := hc y
  have hx0 : x = 0 := Subsingleton.elim _ _
  have hy : (m : ℚ) • y = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul, hx0, map_zero] using hx
  exact (smul_eq_zero.mp hy).resolve_left (by exact_mod_cast Nat.ne_of_gt hm)

#print axioms localizedBasis
#print axioms subsingletonOfClearing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT03RationalCoefficient
