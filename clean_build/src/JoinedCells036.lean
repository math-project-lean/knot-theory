import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import SmallPrism036
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import SplitTop036
import CompactSimplex036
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

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

theorem cap_join [T2Space M] {U V : Set M} (hu : IsOpen U) (hv : IsOpen V)
    (ha : capOk N U (n+1)) (hb : capOk N V (n+1)) (hk : capOk N (U ∩ V) n) :
    capOk N (U ∪ V) (n+1) := by
  intro c hc hd
  have hd₀ : face M n c ∈ lifted N n := by k036_done hd
  obtain ⟨K,hK,hku,hkc⟩ := compact_carrier (U ∪ V) c hc
  let W : Option Bool → Set M := fun i => i.elim Kᶜ (fun b => if b then V else U)
  have ho (i) : IsOpen (W i) := by
    rcases i with _|(_|_)
    · exact hK.isClosed.isOpen_compl
    · exact hu
    · exact hv
  have hcov : ⋃ i, W i = univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y ∈ K
    · rcases hku hy with h|h
      · exact mem_iUnion.mpr ⟨some false,h⟩
      · exact mem_iUnion.mpr ⟨some true,h⟩
    exact mem_iUnion.mpr ⟨none,hy⟩
  obtain ⟨p,hp,w,hw,hw',he⟩ := shrink_step N K W ho hcov n c hkc hd₀
  have hpart (s : Simp M (n+1)) (hs : weights M (n+1) w s ≠ 0) :
      (∀ z, spl s z ∈ U) ∨ (∀ z, spl s z ∈ V) := by
    have hi := (fits_iff _ _).mp hw' s hs
    obtain ⟨i,h⟩ := hi.2
    have hh (z) : spl s z ∈ W i := h ⟨z,rfl⟩
    rcases i with _|(_|_)
    · have h0 := (onSet_iff K w).mp hw s hs
      left
      intro z
      exact False.elim ((show spl s z ∉ K from hh z) (h0 z))
    · exact Or.inl hh
    · exact Or.inr hh
  have hface : face M n w ∈ lifted N n := by
    have h₀ := face_fits (nativeSingular N) he
    have hz : face M n (face M (n+1) p) = 0 := by k036_done bd_twice p
    rw [map_sub,map_sub,hz,sub_zero] at h₀
    have h1 := (lifted N n).sub_mem hd₀ h₀
    rwa [sub_sub_cancel] at h1
  obtain ⟨a,b,ha₀,hb₀,rfl⟩ := divide_chain U V w hpart
  obtain ⟨q,hq,hf⟩ := join_cells ha hb hk a b ha₀ hb₀ hface
  refine ⟨p+q,(onSet _ _).add_mem (onSet_mono hku hp) hq,?_⟩
  have key := (lifted N (n+1)).add_mem he hf
  rw [sub_add_sub_cancel] at key
  rw [map_add,← sub_sub]
  exact key

#print axioms cap_join
end Knot036.Chains
end
