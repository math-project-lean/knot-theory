import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import SurfaceMarks036
import LiftIndependence036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 550000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

open OX07 SC24

theorem cycle_cover {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (n : ℕ)
    (h : capOk N Set.univ n) (c : Ch M n) (hc : bd M n c = 0) :
    ∃ t : (chains (nativeSingular N)).X n,
      ((chains (nativeSingular N)).d n (n - 1)).hom t = 0 ∧
        ∃ b : Ch M (n + 1), ((inclusion (nativeSingular N)).f n).hom t = c - face M n b := by
  have hSupp : c ∈ onSet Set.univ n :=
    (onSet_iff Set.univ c).mpr (fun _ _ _ => Set.mem_univ _)
  have hNative : bd M n c ∈ lifted N (n - 1) := hc.symm ▸ (lifted N (n - 1)).zero_mem
  obtain ⟨b, _, ⟨t, ht⟩⟩ := h c hSupp hNative
  let K := nativeSingular N
  have hMono : Mono ((inclusion K).f (n - 1)) := inclusion_mono K (n - 1)
  have hInj := (ModuleCat.mono_iff_injective ((inclusion K).f (n - 1))).mp hMono
  refine ⟨t, ?_, b, ht⟩
  apply hInj
  calc
    _ = bd M n (((inclusion K).f n).hom t) :=
      (ConcreteCategory.congr_hom ((inclusion K).comm n (n - 1)) t).symm
    _ = 0 := by rw [ht, map_sub, hc, bd_twice, sub_zero]
    _ = _ := (map_zero ((inclusion K).f (n - 1)).hom).symm

theorem cycle_surj {M : Type} [TopologicalSpace M] (N : NativeAtlasData M)
    (h : capOk N Set.univ 4) (u : ((ordinarySSet (M := M)).chainComplex rationalCoeff).homology 4) :
    ∃ c : ((nativeSSet N).chainComplex rationalCoeff).cycles 4,
      (((ordinarySSet (M := M)).chainComplex rationalCoeff).homologyπ 4).hom
        (nativeCycleImage N 4 c) = u := by
  let E := (ordinarySSet (M := M)).chainComplex rationalCoeff
  let D := (nativeSSet N).chainComplex rationalCoeff
  have down : (ComplexShape.down ℕ).next 4 = 3 :=
    (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down_Rel])
  have up : (ComplexShape.down ℕ).prev 4 = 5 :=
    (ComplexShape.down ℕ).prev_eq' (by simp [ComplexShape.down_Rel])
  obtain ⟨a, ha, hu⟩ := E.exists_homologyπ_moduleCatCyclesMk_eq 3 down u
  obtain ⟨t, ht, b, hb⟩ := cycle_cover N 4 h a ha
  let z : D.cycles 4 := D.moduleCatCyclesMk t 3 down ht
  have htRead : (D.iCycles 4).hom z = t := by
    dsimp only [z]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hRead :
      (E.iCycles 4).hom (nativeCycleImage N 4 z) = ((inclusion (nativeSingular N)).f 4).hom t := by
    have hNat := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (inclusion (nativeSingular N)) 4) z
    change (E.iCycles 4).hom (nativeCycleImage N 4 z) =
      ((inclusion (nativeSingular N)).f 4).hom ((D.iCycles 4).hom z) at hNat
    exact hNat.trans (congrArg ((inclusion (nativeSingular N)).f 4).hom htRead)
  have hClass : (E.homologyπ 4).hom (E.moduleCatCyclesMk a 3 down ha) =
      (E.homologyπ 4).hom (nativeCycleImage N 4 z) := by
    apply (E.moduleCat_homologyπ_eq_iff (n := 4) (m := 5) up _ _).mpr
    refine ⟨b, ?_⟩
    change face M 4 b = (E.iCycles 4).hom (E.moduleCatCyclesMk a 3 down ha) -
      (E.iCycles 4).hom (nativeCycleImage N 4 z)
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hRead, hb]
    exact (sub_sub_cancel a (face M 4 b)).symm
  exact ⟨z, hClass.symm.trans hu⟩

#print axioms cycle_cover
#print axioms cycle_surj

end Knot036.Chains
end
