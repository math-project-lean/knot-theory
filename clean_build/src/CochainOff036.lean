import SC25RationalImageCycle
import SC25BoundaryClockGerm
import OutgoingRetainedCross
import OffEvaluation036
import RelativeSpan036
import NativeCube036
import MapEvaluation036
import NativeComparison036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

open DG01.RationalCap
theorem lifting_relation (U : Set M)
    (a b : ((qSubsetPair U).chainComplex DG01.coeff).cycles 4)
    (h : (((qSubsetPair U).chainComplex DG01.coeff).homologyπ 4).hom a =
      (((qSubsetPair U).chainComplex DG01.coeff).homologyπ 4).hom b)
    (x y : Ch M 4)
    (hx : (((qSubsetPair U).chainComplex DG01.coeff).iCycles 4).hom a = ((qSubsetπ U).f 4).hom x)
    (hy : (((qSubsetPair U).chainComplex DG01.coeff).iCycles 4).hom b = ((qSubsetπ U).f 4).hom y) :
    ∃ c : Ch M 5, x - y - face M 4 c ∈ onSet U 4 := by
  have hp : (ComplexShape.down ℕ).prev 4 = 5 :=
    (ComplexShape.down ℕ).prev_eq' (by simp [ComplexShape.down_Rel])
  let D := (qSubsetPair U).chainComplex DG01.coeff
  obtain ⟨w,hw⟩ := (D.moduleCat_homologyπ_eq_iff hp a b).mp h
  obtain ⟨c,rfl⟩ := relative_surj U 5 w
  refine ⟨c,relative_kernel U 4 _ ?_⟩
  have he : (D.d 5 4).hom (((qSubsetπ U).f 5).hom c) =
      ((qSubsetπ U).f 4).hom (face M 4 c) :=
    ConcreteCategory.congr_hom ((qSubsetπ U).comm 5 4) c
  change (D.d 5 4).hom (((qSubsetπ U).f 5).hom c) =
    (((qSubsetPair U).chainComplex DG01.coeff).iCycles 4).hom a -
    (((qSubsetPair U).chainComplex DG01.coeff).iCycles 4).hom b at hw
  rw [hx,hy,he] at hw
  rw [map_sub,map_sub,hw,sub_self]

theorem lift_away [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (L : isLinearAtlas N) (p : M) (x y : Ch M 4)
    (hx : x ∈ lifted N 4) (hy : y ∈ lifted N 4)
    (he : ∃ c : Ch M 5, x - y - face M 4 c ∈ onSet {p}ᶜ 4) :
    ∃ K, IsCompact K ∧ p ∉ K ∧ ∃ c : Ch M 5,
      x - y - face M 4 c ∈ onSet K 4 ∧ x - y - face M 4 c ∈ lifted N 4 := by
  obtain ⟨c,hc⟩ := he
  have hd : bd M 4 (x-y-face M 4 c) ∈ lifted N (4-1) := by
    rw [map_sub,bd_twice,sub_zero]
    exact bd_fits (nativeSingular N) ((lifted N 4).sub_mem hx hy)
  obtain ⟨z,hz,hz'⟩ := relative_fill B L 4 {p}ᶜ isOpen_compl_singleton _ hc hd
  have hv : x-y-face M 4 c-face M 4 z ∈ onSet {p}ᶜ 4 :=
    (onSet _ _).sub_mem hc (face_fits _ hz)
  obtain ⟨K,hK,hU,hV⟩ := compact_carrier _ _ hv
  refine ⟨K,hK,fun h => hU h rfl,c+z,?_⟩
  rw [map_add,←sub_sub]
  exact ⟨hV,hz'⟩

#print axioms lifting_relation
#print axioms lift_away
end Knot036.Box
end
