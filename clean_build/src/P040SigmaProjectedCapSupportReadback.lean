import P040SigmaProjectedCapPointReadback
import P040ProjectedCapSupportReadback

/-! The actual public cap at every closed base support is the restriction
of the computed original projected cap, with literal quotient naturality. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
open DG01 DG01.RationalCap DG07 PD03Reentry1024 P040DG06 P040DG06Glue P040SigmaModel
variable (Y : TopCat.{0}) [T2Space Y] (T : Set (Y × Y))

variable (τ : (dualQ (tubeDiagonalPair T)).X 2)
variable (hτ : ((dualQ (tubeDiagonalPair T)).d 2 3).hom τ = 0)
variable (z : (relQ (tubeDiagonalPair T)).cycles 4)
variable (c : (awQChains (TopCat.of T)).X 4)
variable (read : (pairπ (tubeDiagonalPair T) 4).hom c =
  ((relQ (tubeDiagonalPair T)).iCycles 4).hom z)

theorem projectedRelativeCap_support_readback (C : Set Y) (hC : IsClosed C) :
    (TopPair.singularHomologyMap (tubeFirstSupportPair Y T C) coeff 2).hom
      ((publicHomologyCap (TopCat.of T) (tubeOffDiagonal Y T) (tubeBaseSupport Y T C)ᶜ
        SC20.actual PD01Data.actual PD02Data.actual 2 τ hτ
        (tubeOffDiagonal_open Y T) (tubeBaseSupport_closed Y T C hC).isOpen_compl 2).hom
          ((TopPair.singularHomologyMap (tubeRelativeToSupport Y T C) coeff 4).hom
            (((relQ (tubeDiagonalPair T)).homologyπ 4).hom z))) =
    (PD06.absoluteRestriction Y 2 C).hom
      (projectedRelativeCapClass Y τ hτ z c read) := by
  rw [absoluteRestriction_is_quotient]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 2
  have hf := congrArg H.map (tubeSupportFirst_forget Y T C)
  rw [H.map_comp,H.map_comp] at hf
  have he := ConcreteCategory.congr_hom hf
    (((awQChains (TopCat.of T)).homologyπ 2).hom
      (relativeCapCycle (TopCat.of T) (tubeOffDiagonal Y T) τ hτ z c read))
  have hr := originalRelativeCap_public_readback (TopCat.of T) (tubeOffDiagonal Y T)
    (tubeBaseSupport Y T C)ᶜ τ hτ (tubeOffDiagonal_open Y T)
    (tubeBaseSupport_closed Y T C hC).isOpen_compl z c read
  exact (congrArg (TopPair.singularHomologyMap (tubeFirstSupportPair Y T C) coeff 2).hom hr).trans he

#print axioms projectedRelativeCap_support_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
