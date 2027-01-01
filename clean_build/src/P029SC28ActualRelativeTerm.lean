import P029SC28ActualComplexD
import P029SC28CoefficientBridge
import P029SC28PositiveRelative
import P029SC28PDEta

/-! The actual original SC28 relative expression at the P029 ordinary
cohomology target.  This file constructs the homological relative terms;
it does not assert the independent full SC28 pairing comparison theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev RelativeSingularCohomology :=
  (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff
    (AD06.relativeOrdinary x d n hn)).homology 2

abbrev OriginalHomology := P029SC28.Homological x d n

/-- Actual D_Z: the original coefficient adjunction followed by capping with
the original PD11/PD12 physical relative fundamental class. -/
def D_Z : RelativeSingularCohomology x d n hn →ₗ[ℂ] OriginalHomology x d n :=
  (P029SC28.Actual.complexD_Z x d n hn).comp
    (P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom

/-- Independent original homological form from PD inverse/forget/Kronecker.
This definition does not involve D_Z here or any de Rham comparison. -/
def Q_Z (u v : OriginalHomology x d n) : ℂ := P029SC28.Q_Z x d n hn u v

/-- Original SC10 relative form, explicitly given the positive 1/n convention. -/
def Q_rel_pos (a b : SC01.HRel x d n hn 2) : ℂ :=
  P029SC28.Q_rel_pos x d n hn a b

/-- The original relative right-hand side consumed by SC28.  Its two
arguments will be the actual DR_rel alpha and DR_rel beta. -/
def relativeTerm (A B : RelativeSingularCohomology x d n hn) : ℂ :=
  ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn (D_Z x d n hn A) (D_Z x d n hn B)

theorem D_Z_original_cap (A : RelativeSingularCohomology x d n hn) :
    D_Z x d n hn A = P029SC28.ComplexCap.capH24 (DG01.actualCapPair x d n hn)
      ((P029SC28.CoefficientBridge.originalRelativeCohomologyIso x d n hn 2).hom.hom A)
      (P029SC28.Actual.originalFundamental x d n hn) := rfl

theorem relativeTerm_literal (A B : RelativeSingularCohomology x d n hn) :
    relativeTerm x d n hn A B =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Q_Z x d n hn
        (D_Z x d n hn A) (D_Z x d n hn B) := rfl

theorem Q_Z_original_PD_inverse (u v : OriginalHomology x d n) :
    Q_Z x d n hn u v = PD12.originalPhysicalHermitian x d n hn
      ((P029SC28.D_Z x d n hn).symm u) ((P029SC28.D_Z x d n hn).symm v) := rfl

theorem relativeTerm_first_conjugation (c : ℂ)
    (A B : RelativeSingularCohomology x d n hn) :
    relativeTerm x d n hn (c • A) B = star c * relativeTerm x d n hn A B := by
  unfold relativeTerm Q_Z
  rw [map_smul, P029SC28.Q_Z_first_conjugation]
  exact mul_left_comm _ _ _

theorem relativeTerm_second_linearity (c : ℂ)
    (A B : RelativeSingularCohomology x d n hn) :
    relativeTerm x d n hn A (c • B) = c * relativeTerm x d n hn A B := by
  unfold relativeTerm Q_Z
  rw [map_smul, P029SC28.Q_Z_second_linearity]
  exact mul_left_comm _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28

