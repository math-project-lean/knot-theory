import SC25OriginalThreeCube
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualRelativeHomologyLocalization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- The literal retained four-cube cycle, placed in the same categorical
cycles object used by the original relative prism. -/
def originalFourCycles : (integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).cycles 4 :=
  ((integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).sc 4).moduleCatCyclesIso.inv.hom
    PD04.literalFourCycle

theorem originalFourCycles_chain :
    ((integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).iCycles 4).hom originalFourCycles =
      ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 4))).g.f 4).hom
        (KnotHolonomy.FullContracts20261013.ExceptionalPairing.cubeChain 4 PD04.fourOriginal) := by
  change (((integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).sc 4).iCycles).hom
    ((((integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).sc 4).moduleCatCyclesIso.inv).hom
      PD04.literalFourCycle) = _
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  exact PD04.literalFourCycle_chain

theorem originalFourCycles_class :
    ((integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).homologyπ 4).hom originalFourCycles =
      PD04.literalFourClass := rfl

theorem originalFourClass_nsmul_ne_zero (m : ℕ) (hm : 0 < m) :
    m • PD04.literalFourClass ≠ 0 := by
  obtain ⟨e,he,_⟩ := PD04.four_true_local_calibration
  intro hz
  have h := congrArg e hz
  rw [map_nsmul,he,map_zero] at h
  have hm0 : m = 0 := by simpa using h
  omega

theorem originalFourClass_rational_ne_zero :
    (DG01.RationalCap.integerToRationalRelativeH ({0}ᶜ : Set (PD04.V 4)) 4).hom
      PD04.literalFourClass ≠ 0 := by
  intro hz
  obtain ⟨m,hm,hz'⟩ := (PD04.actual_relative_integer_to_rational
    ({0}ᶜ : Set (PD04.V 4)) 4).2 PD04.literalFourClass hz
  exact originalFourClass_nsmul_ne_zero m hm hz'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
