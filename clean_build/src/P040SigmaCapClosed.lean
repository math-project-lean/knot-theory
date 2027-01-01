import DG07OriginalDiagonalOutput

/-! The actual cap-closedness obligation follows from the existing PD02
boundary/support laws, the closed relative Thom cochain, and the actual
relative product-cycle readback. No closed-cap assumption is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07 PD02Reentry1012

theorem relativeCocycle2_ambient (P : TopPair.{0}) (τ : (dualQ P).X 2)
    (hτ : ((dualQ P).d 2 3).hom τ = 0) :
    (awQChains P.right).d 3 2 ≫ (pairπ P 2 ≫ τ) = 0 := by
  have hc : (relQ P).d 3 2 ≫ τ = 0 := hτ
  have h : (awQChains P.right).d 3 2 ≫ pairπ P 2 =
      pairπ P 3 ≫ (relQ P).d 3 2 :=
    (((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 3 2).symm
  rw [←Category.assoc,h,Category.assoc,hc,comp_zero]

theorem relativeProduct_boundary_zero (P : TopPair.{0})
    (z : (relQ P).cycles 4) (c : (awQChains P.right).X 4)
    (read : (pairπ P 4).hom c = ((relQ P).iCycles 4).hom z) :
    (pairπ P 3).hom (((awQChains P.right).d 4 3).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom
    (((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 4 3) c
  change ((relQ P).d 4 3).hom ((pairπ P 4).hom c) =
    (pairπ P 3).hom (((awQChains P.right).d 4 3).hom c) at h
  rw [read] at h
  exact h.symm.trans (ConcreteCategory.congr_hom ((relQ P).iCycles_d 4 3) z)

/-- The original relative support quotient kills the boundary cap. -/
theorem relativeProduct_boundary_cap_zero (P : TopPair.{0})
    (τ : (dualQ P).X 2) (z : (relQ P).cycles 4) (c : (awQChains P.right).X 4)
    (read : (pairπ P 4).hom c = ((relQ P).iCycles 4).hom z) :
    (rationalAWChains P.right 2 1 (pairπ P 2 ≫ τ)).hom
      (((awQChains P.right).d 4 3).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom
    (relativeCap_readback SC20.actual PD01Data.actual P 2 1 τ)
    (((awQChains P.right).d 4 3).hom c)
  rw [PD01Data.actual.cap_eq] at h
  change (relativeCap SC20.actual PD01Data.actual P 2 1 τ).hom
      ((pairπ P 3).hom (((awQChains P.right).d 4 3).hom c)) =
    (rationalAWChains P.right 2 1 (pairπ P 2 ≫ τ)).hom
      (((awQChains P.right).d 4 3).hom c) at h
  rw [relativeProduct_boundary_zero P z c read,map_zero] at h
  exact h.symm

theorem relativeThomCap_closed (P : TopPair.{0})
    (τ : (dualQ P).X 2) (hτ : ((dualQ P).d 2 3).hom τ = 0)
    (z : (relQ P).cycles 4) (c : (awQChains P.right).X 4)
    (read : (pairπ P 4).hom c = ((relQ P).iCycles 4).hom z) :
    ((awQChains P.right).d 2 1).hom
      ((rationalAWChains P.right 2 2 (pairπ P 2 ≫ τ)).hom c) = 0 := by
  have h := PD03Reentry1024.closed_cap_boundary P.right SC20.actual PD01Data.actual
    PD02Data.actual 2 1 (pairπ P 2 ≫ τ) (relativeCocycle2_ambient P τ hτ)
  simp only [PD01Data.actual.cap_eq] at h
  norm_num at h
  have hc := ConcreteCategory.congr_hom h c
  exact hc.trans (relativeProduct_boundary_cap_zero P τ z c read)

#print axioms relativeThomCap_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
