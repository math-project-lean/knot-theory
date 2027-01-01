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
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

theorem compact_carrier {M : Type} [TopologicalSpace M] {n : ℕ}
    (U : Set M) (c : Ch M n) (hc : c ∈ onSet U n) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ c ∈ onSet K n := by
  let T := (weights M n c).support
  let K : Set M := ⋃ s ∈ T, Set.range (spl s)
  refine ⟨K, T.isCompact_biUnion (fun s _ => isCompact_range (spl s).continuous), ?_, ?_⟩
  · change (⋃ s ∈ T, Set.range (spl s)) ⊆ U
    refine Set.iUnion₂_subset fun s hs => ?_
    rintro x ⟨z, rfl⟩
    exact (onSet_iff U c).mp hc s (Finsupp.mem_support_iff.mp hs) z
  · apply (onSet_iff K c).mpr
    intro s hs z
    change spl s z ∈ ⋃ t ∈ T, Set.range (spl t)
    exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2
      ⟨Finsupp.mem_support_iff.mpr hs, ⟨z, rfl⟩⟩⟩

theorem divide_chain {M : Type} [TopologicalSpace M] {n : ℕ}
    (U V : Set M) (c : Ch M n)
    (h : ∀ s, weights M n c s ≠ 0 → (∀ z, spl s z ∈ U) ∨ (∀ z, spl s z ∈ V)) :
    ∃ a b : Ch M n, a ∈ onSet U n ∧ b ∈ onSet V n ∧ c = a + b := by
  classical
  let P (s : Simp M n) : Prop := ∀ z, spl s z ∈ U
  let a : Ch M n := (weights M n).symm ((weights M n c).filter P)
  let b : Ch M n := c - a
  have hA (s : Simp M n) : weights M n a s = if P s then weights M n c s else 0 := by
    dsimp only [a]
    rw [LinearEquiv.apply_symm_apply, Finsupp.filter_apply]
  have hB (s : Simp M n) : weights M n b s = weights M n c s - weights M n a s := by
    dsimp only [b]
    rw [map_sub, Finsupp.sub_apply]
  refine ⟨a, b, (onSet_iff U a).mpr ?_, (onSet_iff V b).mpr ?_, ?_⟩
  · intro s hs
    show P s
    by_contra hn
    exact hs (by rw [hA, if_neg hn])
  · intro s hs
    have hn : ¬ P s := by
      intro hsU
      exact hs (by rw [hB, hA, if_pos hsU, sub_self])
    have hcs : weights M n c s ≠ 0 := by
      intro hz
      exact hs (by rw [hB, hA, if_neg hn, hz, sub_self])
    exact (h s hcs).resolve_left hn
  · change c = a + (c - a)
    rw [add_comm a, sub_add_cancel]

theorem native_vertex {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (c : Ch M 0) :
    c ∈ lifted N 0 := by
  apply (fits_iff (nativeSingular N) c).mpr
  intro s _
  change nativeSmooth N (Opposite.op ⦋0⦌) s
  intro z
  obtain ⟨i, v, hv, hproj⟩ := N.covers (spl s z)
  refine ⟨i, (Set.univ : Set (Fin 1 → ℝ)), isOpen_univ, Set.mem_univ _,
    (fun _ => v), contDiffOn_const, (fun _ _ => hv), ?_⟩
  intro w _
  have he : z = w := Subsingleton.elim _ _
  exact hproj.trans (congrArg (fun p => spl s p) he)

#print axioms compact_carrier
#print axioms divide_chain
#print axioms native_vertex

end Knot036.Chains
end
