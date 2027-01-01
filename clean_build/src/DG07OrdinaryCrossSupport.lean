import DG07RelativeCrossSupport
import DG07RelativeSupportMaps

/-! The actual ordinary product-support representative of the cross of
the two retained PD inverse classes. Its support is exactly K_A × K_B;
its ordinary forget is the original cross modulo a proved coboundary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap SC20Actual SC22 SC24

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev originalProductSupportPair (A B : OriginalH2 x d n hn) : SSetPair :=
  ordinaryUnionPair (originalCrossLeftComplement x d n hn A)
    (originalCrossRightComplement x d n hn B)

theorem originalProductSupportPair_literal (A B : OriginalH2 x d n hn) :
    originalProductSupportPair x d n hn A B =
      TopPair.toSSetPair.obj (TopPair.ofSubset (X:=originalProductSpace x d n hn)
        ((originalPhysicalSupport x d n hn A).val ×ˢ
          (originalPhysicalSupport x d n hn B).val)ᶜ) := by
  unfold originalProductSupportPair ordinaryUnionPair
  rw [originalCrossComplement_union]

def originalProductCrossLift (A B : OriginalH2 x d n hn) :
    OrdinarySupportLift (originalCrossLeftComplement x d n hn A)
      (originalCrossRightComplement x d n hn B) 3
        (originalRelativeCrossCup x d n hn A B) :=
  ordinarySupportLift _ _ (originalCrossLeftComplement_open x d n hn A)
    (originalCrossRightComplement_open x d n hn B) 3
    (originalRelativeCrossCup x d n hn A B) (originalRelativeCrossCup_closed x d n hn A B)

def originalProductSupportedCrossCup (A B : OriginalH2 x d n hn) :
    RelativeCochain (originalProductSupportPair x d n hn A B) 4 :=
  (originalProductCrossLift x d n hn A B).cochain

theorem originalProductSupportedCrossCup_closed (A B : OriginalH2 x d n hn) :
    relativeCochainD (originalProductSupportPair x d n hn A B) 4
      (originalProductSupportedCrossCup x d n hn A B) = 0 :=
  (originalProductCrossLift x d n hn A B).closed

def originalProductSupportPrimitive (A B : OriginalH2 x d n hn) :
    Cochain (TopCat.toSSet.obj (originalProductSpace x d n hn)) 3 :=
  relativeForget (originalCrossSmallPair x d n hn A B) 3
    (originalProductCrossLift x d n hn A B).primitive

theorem originalProductSupportedCrossCup_forget (A B : OriginalH2 x d n hn) :
    @Sub.sub (Cochain (TopCat.toSSet.obj (originalProductSpace x d n hn)) 4) inferInstance
      (originalProductCrossCup x d n hn A B)
      (relativeForget (originalProductSupportPair x d n hn A B) 4
        (originalProductSupportedCrossCup x d n hn A B)) =
      cochainD _ 3 (originalProductSupportPrimitive x d n hn A B) := by
  exact (congrArg (fun t : Cochain (TopCat.toSSet.obj (originalProductSpace x d n hn)) 4 =>
      @Sub.sub (Cochain (TopCat.toSSet.obj (originalProductSpace x d n hn)) 4) inferInstance t
        (relativeForget (originalProductSupportPair x d n hn A B) 4
          (originalProductSupportedCrossCup x d n hn A B)))
    (originalRelativeCrossCup_forget x d n hn A B)).symm.trans
      (originalProductCrossLift x d n hn A B).forget_coboundary

theorem originalProductSupportedCrossCup_on_cycle (A B : OriginalH2 x d n hn)
    (z : ((TopCat.toSSet.obj (originalProductSpace x d n hn)).chainComplex rationalCoeff).X 4)
    (hz : (((TopCat.toSSet.obj (originalProductSpace x d n hn)).chainComplex rationalCoeff).d 4 3).hom z = 0) :
    (relativeForget (originalProductSupportPair x d n hn A B) 4
      (originalProductSupportedCrossCup x d n hn A B)).hom z =
        (originalProductCrossCup x d n hn A B).hom z := by
  exact ((originalProductCrossLift x d n hn A B).forget_on_cycle z hz).symm.trans
    (congrArg (fun t : Cochain (TopCat.toSSet.obj (originalProductSpace x d n hn)) 4 => t.hom z)
      (originalRelativeCrossCup_forget x d n hn A B))

def originalProductSupportedCrossClass (A B : OriginalH2 x d n hn) :
    (P022Homological.dualComplex
      ((originalProductSupportPair x d n hn A B).chainComplex rationalCoeff) complexCoeff).homology 4 :=
  let C := P022Homological.dualComplex
    ((originalProductSupportPair x d n hn A B).chainComplex rationalCoeff) complexCoeff
  (C.homologyπ 4).hom (C.moduleCatCyclesMk
    (originalProductSupportedCrossCup x d n hn A B) 5 (by simp)
      (originalProductSupportedCrossCup_closed x d n hn A B))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
