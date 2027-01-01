import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10

/-! The original homological side of the P029 → SC28 relative receiver.
This file contains no DR04 parameter and does not assert the SC28 comparison.
Its homological form is fixed by the already proved original PD11 inverse and
the independently constructed PD12 physical cup/Kronecker pairing. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap CurrentCoefficients

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev RationalRelative := ((dualQ (actualCapPair x d n hn)).homology 2 : Type)
abbrev ComplexRelative := ℂ ⊗[ℚ] RationalRelative x d n hn
abbrev Homological := ((complexH 2).obj (TopCat.of (SC20Actual.Filled x d n)) : Type)

/-- The genuine scalar extension of the physical original PD map, followed by
PD12's exact comparison to the original complex singular homology. -/
def D_Z : ComplexRelative x d n hn ≃ₗ[ℂ] Homological x d n :=
  ((complexify.mapIso (PD11.originalPhysicalDuality x d n hn).toModuleIso) ≪≫
    PD12.originalOrdinaryHomologyIso x d n 2).toLinearEquiv

/-- An independent homological form: both inverse arguments are the original
PD11 inverse, and the scalar form is PD12's physical first-conjugated pairing.
No de Rham map occurs in this definition. -/
def Q_Z (u v : Homological x d n) : ℂ :=
  PD12.originalPhysicalHermitian x d n hn
    ((D_Z x d n hn).symm u) ((D_Z x d n hn).symm v)

theorem Q_Z_PD_inverse (u v : Homological x d n) :
    Q_Z x d n hn u v = PD12.originalPhysicalHermitian x d n hn
      ((D_Z x d n hn).symm u) ((D_Z x d n hn).symm v) := rfl

theorem Q_Z_D_Z (A B : ComplexRelative x d n hn) :
    Q_Z x d n hn (D_Z x d n hn A) (D_Z x d n hn B) =
      PD12.originalPhysicalHermitian x d n hn A B := by
  simp only [Q_Z, LinearEquiv.symm_apply_apply]

/-- Explicit original PD inverse / relative forget / Kronecker readback.
In particular the first scalar is conjugated, and the second is not. -/
theorem Q_Z_original_Kronecker (a b : ℂ) (A B : RationalRelative x d n hn) :
    Q_Z x d n hn (D_Z x d n hn (a ⊗ₜ[ℚ] A)) (D_Z x d n hn (b ⊗ₜ[ℚ] B)) =
      star a * b * kroneckerH2 (awQChains (capTop x d n))
        ((forgetCapH2 x d n hn).hom ((PD12.originalCapRelativeValue x d n hn).hom B))
        (PD11.originalPhysicalDuality x d n hn A) := by
  rw [Q_Z_D_Z]
  exact PD12.originalPhysicalHermitian_native x d n hn a b A B

theorem Q_Z_first_conjugation (c : ℂ) (u v : Homological x d n) :
    Q_Z x d n hn (c • u) v = star c * Q_Z x d n hn u v := by
  unfold Q_Z
  rw [map_smul, map_smulₛₗ]
  rfl

theorem Q_Z_second_linearity (c : ℂ) (u v : Homological x d n) :
    Q_Z x d n hn u (c • v) = c * Q_Z x d n hn u v := by
  unfold Q_Z
  rw [map_smul, map_smul]
  rfl

/-- The requested positive normalization, kept separate from the historical
SC10 mixed form whose literal signed integral has factor -1/n. -/
def positiveScale : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ)

theorem positiveScale_real_pos (hn : 0 < n) : 0 < (1 / (n : ℝ) : ℝ) :=
  one_div_pos.mpr (Nat.cast_pos.mpr hn)

def normalizedHomological (u v : Homological x d n) : ℂ :=
  positiveScale n * Q_Z x d n hn u v

theorem normalizedHomological_literal (u v : Homological x d n) :
    normalizedHomological x d n hn u v =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn u v := rfl

theorem normalizedHomological_first_conjugation (c : ℂ) (u v : Homological x d n) :
    normalizedHomological x d n hn (c • u) v =
      star c * normalizedHomological x d n hn u v := by
  unfold normalizedHomological
  rw [Q_Z_first_conjugation]
  exact mul_left_comm _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28

