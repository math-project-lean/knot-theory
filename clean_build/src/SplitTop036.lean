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
set_option maxHeartbeats 450000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

theorem overlap {U V : Set M} (a b : Ch M n) (ha : a ∈ onSet U n) (hb : b ∈ onSet V n)
    (h : a + b ∈ lifted N n) :
    ∃ d : Ch M n, d ∈ onSet (U ∩ V) n ∧ a - d ∈ lifted N n ∧ b + d ∈ lifted N n := by
  classical
  let R := fun s => s ∉ (nativeSingular N).obj (Opposite.op ⦋n⦌)
  let d := (weights M n).symm ((weights M n a).filter R)
  have he (s : Simp M n) : weights M n d s = if R s then weights M n a s else 0 := by
    rw [show weights M n d = _ from (weights M n).apply_symm_apply _, Finsupp.filter_apply]
  have h1 : a - d ∈ lifted N n := by
    refine (fits_iff _ _).mpr ?_
    intro s hs
    by_contra hk
    have hr : R s := hk
    apply hs
    rw [map_sub,Finsupp.sub_apply,he,if_pos hr,sub_self]
  have h2 : b + d ∈ lifted N n := by
    have h3 := (lifted N n).sub_mem h h1
    rw [show a + b - (a - d) = b + d by abel] at h3
    exact h3
  refine ⟨d,(onSet_iff _ _).mpr ?_,h1,h2⟩
  intro s hs z
  have hr : R s := by
    by_cases hn : R s
    · exact hn
    · exact (hs ((he s).trans (if_neg hn))).elim
  have hz : weights M n b s ≠ 0 := by
    intro hw
    apply hr
    apply (fits_iff _ _).mp h2
    rwa [map_add,Finsupp.add_apply,hw,zero_add]
  have ha₀ : weights M n a s ≠ 0 := by rwa [he,if_pos hr] at hs
  exact ⟨(onSet_iff U a).mp ha s ha₀ z,(onSet_iff V b).mp hb s hz z⟩

theorem face_fits (K : Species M) {c : Ch M (n+1)} (h : c ∈ fits K (n+1)) :
    face M n c ∈ fits K n := by k036_done bd_fits (n:=n+1) K h

private theorem slide_right {E : Type*} [AddCommGroup E] (w x y : E) :
    w + y = w + x - (x - y) := by abel
private theorem slide_two {E : Type*} [AddCommGroup E] (a b x p q : E) :
    a + b - (p+q) = a-x-p+(b+x-q) := by abel

theorem join_cells {U V : Set M} (ha : capOk N U (n+1)) (hb : capOk N V (n+1))
    (hk : capOk N (U ∩ V) n) (a b : Ch M (n+1)) (ha₀ : a ∈ onSet U (n+1))
    (hb₀ : b ∈ onSet V (n+1)) (hh : face M n (a+b) ∈ lifted N n) :
    ∃ p : Ch M (n+2), p ∈ onSet (U ∪ V) (n+2) ∧ a + b - face M (n+1) p ∈ lifted N (n+1) := by
  rw [map_add] at hh
  obtain ⟨d,hd,hda,hdb⟩ := overlap (N:=N) (U:=U) (V:=V) (n:=n) (face M n a) (face M n b)
    (show face M n a ∈ onSet U n from face_fits _ ha₀)
    (show face M n b ∈ onSet V n from face_fits _ hb₀) hh
  have he : bd M n d ∈ lifted N (n-1) := by
    have hw := bd_fits (nativeSingular N) hda
    rw [map_sub,bd_twice,zero_sub] at hw
    exact (lifted N (n-1)).neg_mem_iff.mp hw
  obtain ⟨z,hz,hy⟩ := hk d hd he
  have hx : face M n (a-z) ∈ lifted N n := by
    rw [map_sub,← sub_add_sub_cancel (face M n a) d (face M n z)]
    exact (lifted N n).add_mem hda hy
  have hx' : face M n (b+z) ∈ lifted N n := by
    have ht := (lifted N n).sub_mem hdb hy
    rw [map_add,slide_right (face M n b) d (face M n z)]
    exact ht
  obtain ⟨p,hp,hep⟩ := ha (a-z) ((onSet _ _).sub_mem ha₀ (onSet_mono (U:=U ∩ V) (V:=U) inter_subset_left hz)) hx
  obtain ⟨q,hq,heq⟩ := hb (b+z) ((onSet _ _).add_mem hb₀ (onSet_mono (U:=U ∩ V) (V:=V) inter_subset_right hz)) hx'
  refine ⟨p+q,(onSet _ _).add_mem (onSet_mono subset_union_left hp)
    (onSet_mono subset_union_right hq),?_⟩
  rw [map_add,slide_two a b z _ _]
  exact (lifted N (n+1)).add_mem hep heq

#print axioms overlap
#print axioms face_fits
#print axioms join_cells
end Knot036.Chains
end
