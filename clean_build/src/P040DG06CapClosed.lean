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
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap DG07 PD02Reentry1012

theorem relativeCocycle4_ambient (P : TopPair.{0}) (τ : (dualQ P).X 4)
    (hτ : ((dualQ P).d 4 5).hom τ = 0) :
    (awQChains P.right).d 5 4 ≫ (pairπ P 4 ≫ τ) = 0 := by
  have hc : (relQ P).d 5 4 ≫ τ = 0 := hτ
  have h : (awQChains P.right).d 5 4 ≫ pairπ P 4 =
      pairπ P 5 ≫ (relQ P).d 5 4 :=
    (((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 5 4).symm
  rw [←Category.assoc,h,Category.assoc,hc,comp_zero]

theorem relativeProduct_boundary_zero (P : TopPair.{0})
    (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    (pairπ P 7).hom (((awQChains P.right).d 8 7).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom
    (((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 8 7) c
  change ((relQ P).d 8 7).hom ((pairπ P 8).hom c) =
    (pairπ P 7).hom (((awQChains P.right).d 8 7).hom c) at h
  rw [read] at h
  exact h.symm.trans (ConcreteCategory.congr_hom ((relQ P).iCycles_d 8 7) z)

/-- The original relative support quotient kills the boundary cap. -/
theorem relativeProduct_boundary_cap_zero (P : TopPair.{0})
    (τ : (dualQ P).X 4) (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    (rationalAWChains P.right 4 3 (pairπ P 4 ≫ τ)).hom
      (((awQChains P.right).d 8 7).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom
    (relativeCap_readback SC20.actual PD01Data.actual P 4 3 τ)
    (((awQChains P.right).d 8 7).hom c)
  rw [PD01Data.actual.cap_eq] at h
  change (relativeCap SC20.actual PD01Data.actual P 4 3 τ).hom
      ((pairπ P 7).hom (((awQChains P.right).d 8 7).hom c)) =
    (rationalAWChains P.right 4 3 (pairπ P 4 ≫ τ)).hom
      (((awQChains P.right).d 8 7).hom c) at h
  rw [relativeProduct_boundary_zero P z c read,map_zero] at h
  exact h.symm

theorem relativeThomCap_closed (P : TopPair.{0})
    (τ : (dualQ P).X 4) (hτ : ((dualQ P).d 4 5).hom τ = 0)
    (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    ((awQChains P.right).d 4 3).hom
      ((rationalAWChains P.right 4 4 (pairπ P 4 ≫ τ)).hom c) = 0 := by
  have h := PD03Reentry1024.closed_cap_boundary P.right SC20.actual PD01Data.actual
    PD02Data.actual 4 3 (pairπ P 4 ≫ τ) (relativeCocycle4_ambient P τ hτ)
  simp only [PD01Data.actual.cap_eq] at h
  norm_num at h
  have hc := ConcreteCategory.congr_hom h c
  exact hc.trans (relativeProduct_boundary_cap_zero P τ z c read)

/-- The precise fixed receiver's cap field is therefore computed closed. -/
theorem originalTubeThomCap_closed {Y : TopCat.{0}} (T : Set (Y × Y))
    (τ : (dualQ (tubeDiagonalPair T)).X 4)
    (hτ : ((dualQ (tubeDiagonalPair T)).d 4 5).hom τ = 0)
    (z : (relQ (tubeDiagonalPair T)).cycles 8)
    (c : (awQChains (TopCat.of T)).X 8)
    (read : (pairπ (tubeDiagonalPair T) 8).hom c =
      ((relQ (tubeDiagonalPair T)).iCycles 8).hom z) :
    ((awQChains (TopCat.of T)).d 4 3).hom (tubeThomCap T τ c) = 0 :=
  relativeThomCap_closed (tubeDiagonalPair T) τ hτ z c read

#print axioms relativeThomCap_closed
#print axioms originalTubeThomCap_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
