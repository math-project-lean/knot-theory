import PD081057ShortCycleReadbackV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem originalRelativeCapHom_representative (P : TopPair.{0})
    (a : (relQ P).X 2 ⟶ coeff) (ha : (relQ P).d 3 2 ≫ a = 0)
    (z : (relQ P).X 4) (hz : (relQ P).d 4 3 z = 0) :
    originalRelativeCapHom P a ha (relCy4 P z hz) = capped P a ha z hz := by
  apply short_cycle_readback (relQ P) (awQChains P.right) 5 4 3 3 2 1
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

theorem originalRelativeCapHom_eq_capH24 (P : TopPair.{0})
    (a : (relQ P).X 2 ⟶ coeff) (ha : (relQ P).d 3 2 ≫ a = 0)
    (Z : (relQ P).homology 4) :
    originalRelativeCapHom P a ha Z = capH24 P (relCoclass P a ha) Z := by
  obtain ⟨z,hz,hZ⟩ := (relQ P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z
  change relCy4 P z hz = Z at hZ
  rw [← hZ, capH24_representatives]
  exact originalRelativeCapHom_representative P a ha z hz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
