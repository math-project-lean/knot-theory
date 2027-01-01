import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import TwoLinear036
import SectionPath036
import ClassEquivalence036
import PointSplit036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import UnitCup036
import ChartRay036
import BallAngles036

noncomputable section
set_option quotPrecheck false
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

theorem coherent_sign {M : Type} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    {N : NativeAtlasData M} (B : NativeAtlasLaws N) (E : E4 ≃L[ℝ] N.Model)
    (F : InvariantForm N 4 → ℝ) (vol : InvariantForm N 4)
    (hv : ∀ i z, z ∈ N.domain i → 0 < value (N := N) E vol i z)
    (h : ∀ i z, z ∈ N.domain i → ∃ m, ReadBox (N := N) E F i z m)
    (h0 : ∃ p, Good (N := N) E F p) :
    (∀ p, Good (N := N) E F p) ∧
      ∀ i z, z ∈ N.domain i → ∃ m, 0 < m ∧ ReadBox (N := N) E F i z m := by
  have small_test (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i)
      (U : Set M) (hU : U ∈ 𝓝 (N.projection i z)) :
      ∃ a : InvariantForm N 4, NN (N := N) E a ∧ Inside U a ∧ 0 < value (N := N) E a i z := by
    obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.mp hU
    obtain ⟨χ, hχ, hRange, hZero, hOne⟩ := coarse_cut N B (N.projection i z) V hV hzV
    refine ⟨weight χ hχ vol, ?_, ?_, ?_⟩
    · intro j w hw
      rw [value_weight]
      exact mul_nonneg (hRange _).1 (hv j w hw).le
    · intro j w hw hOut
      change χ (N.projection j w) • vol.coefficient j w = 0
      rw [hZero _ (fun hMem => hOut (hVU hMem))]
      exact zero_smul ℝ (vol.coefficient j w)
    · rw [value_weight, hOne.self_of_nhds, one_mul]
      exact hv i z hz
  have read_pos (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i) (m : ℝ)
      (hm : ReadBox (N := N) E F i z m) (hGood : Good (N := N) E F (N.projection i z)) :
      0 < m := by
    obtain ⟨U, hU, hRead⟩ := hm
    obtain ⟨V, hV, hGoodRead⟩ := hGood
    obtain ⟨a, ha, hs, hVal⟩ := small_test i z hz (U ∩ V) (inter_mem hU hV)
    have hNonneg := hGoodRead a ha (hs.mono inter_subset_right)
    have hStrict := (hRead a ha (hs.mono inter_subset_left)).2 hVal
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hNonneg)) hStrict
  let G : Set M := {p | Good (N := N) E F p}
  have hOpen : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨U, hU, hRead⟩ := hp
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
    exact mem_of_superset (hV.mem_nhds hpV) (fun q hq =>
      ⟨U, mem_of_superset (hV.mem_nhds hq) hVU, hRead⟩)
  have hOpenCompl : IsOpen Gᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨i, z, hz, rfl⟩ := N.covers p
    obtain ⟨m, U, hU, hRead⟩ := h i z hz
    have hNotPos : ¬ 0 < m := by
      intro hPos
      apply hp
      refine ⟨U, hU, ?_⟩
      intro a ha hs
      by_contra hn
      exact (not_lt_of_ge (hRead a ha hs).1) (mul_neg_of_pos_of_neg hPos (lt_of_not_ge hn))
    have hNotZero : m ≠ 0 := by
      intro hm
      obtain ⟨a, ha, hs, hVal⟩ := small_test i z hz U hU
      have hStrict := (hRead a ha hs).2 hVal
      rw [hm, zero_mul] at hStrict
      exact (lt_irrefl (0 : ℝ)) hStrict
    have hNeg : m < 0 := lt_of_le_of_ne (le_of_not_gt hNotPos) hNotZero
    obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.mp hU
    refine mem_of_superset (hV.mem_nhds hzV) ?_
    intro q hq hqGood
    obtain ⟨j, w, hw, rfl⟩ := N.covers q
    obtain ⟨r, hr⟩ := h j w hw
    have hrPos := read_pos j w hw r hr hqGood
    obtain ⟨W, hW, hWRead⟩ := hr
    have hUq : U ∈ 𝓝 (N.projection j w) := mem_of_superset (hV.mem_nhds hq) hVU
    obtain ⟨a, ha, hs, hVal⟩ := small_test j w hw (U ∩ W) (inter_mem hUq hW)
    have hStrict := (hWRead a ha (hs.mono inter_subset_right)).2 hVal
    have hFpos : 0 < F a := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hrPos.le (le_of_not_gt hn))) hStrict
    exact (not_lt_of_ge (hRead a ha (hs.mono inter_subset_left)).1)
      (mul_neg_of_neg_of_pos hNeg hFpos)
  have hUniv : G = univ :=
    (show IsClopen G from ⟨isOpen_compl_iff.mp hOpenCompl, hOpen⟩).eq_univ h0
  have hAll (p : M) : Good (N := N) E F p := by
    change p ∈ G
    rw [hUniv]
    exact mem_univ p
  refine ⟨hAll, ?_⟩
  intro i z hz
  obtain ⟨m, hm⟩ := h i z hz
  exact ⟨m, read_pos i z hz m hm (hAll _), hm⟩

#print axioms coherent_sign

end Knot036.Box
end
