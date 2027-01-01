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

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

private theorem complement_smooth {χ : M → ℝ} (hχ : SmoothScalar N χ) :
    SmoothScalar N (fun p => 1 - χ p) := by
  intro i
  exact contDiffOn_const.sub (hχ i)

private theorem weight_nonnegative (E : E4 ≃L[ℝ] N.Model)
    {χ : M → ℝ} (hχ : SmoothScalar N χ) (h0 : ∀ p, 0 ≤ χ p)
    {a : InvariantForm N 4} (ha : NN (N := N) E a) :
    NN (N := N) E (weight χ hχ a) := by
  intro i z hz
  rw [value_weight]
  exact mul_nonneg (h0 _) (ha i z hz)

private theorem weight_inside {χ : M → ℝ} (hχ : SmoothScalar N χ)
    {U : Set M} (hOff : ∀ p, p ∉ U → χ p = 0) (a : InvariantForm N 4) :
    Inside U (weight χ hχ a) := by
  intro i z _ hz
  change χ (N.projection i z) • a.coefficient i z = 0
  rw [hOff _ hz] <;> exact zero_smul ℝ (a.coefficient i z)

private theorem weight_decomposition (F : InvariantForm N 4 → ℝ)
    (hadd : ∀ a b c : InvariantForm N 4,
      (∀ i z, z ∈ N.domain i → a.coefficient i z = b.coefficient i z + c.coefficient i z) →
        F a = F b + F c)
    {χ : M → ℝ} (hχ : SmoothScalar N χ) (a : InvariantForm N 4) :
    F a = F (weight χ hχ a) + F (weight (fun p => 1 - χ p) (complement_smooth hχ) a) := by
  apply hadd
  intro i z _
  change a.coefficient i z = χ (N.projection i z) • a.coefficient i z +
    (1 - χ (N.projection i z)) • a.coefficient i z
  have hh := add_smul (χ (N.projection i z)) (1 - χ (N.projection i z)) (a.coefficient i z)
  rw [show χ (N.projection i z) + (1 - χ (N.projection i z)) = 1 by ring] at hh
  exact (one_smul ℝ (a.coefficient i z)).symm.trans hh

theorem finite_positive [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (E : E4 ≃L[ℝ] N.Model) (F : InvariantForm N 4 → ℝ)
    (hadd : ∀ a b c : InvariantForm N 4,
      (∀ i z, z ∈ N.domain i → a.coefficient i z = b.coefficient i z + c.coefficient i z) →
        F a = F b + F c)
    (h : ∀ p, Good (N := N) E F p) (a : InvariantForm N 4) (ha : NN (N := N) E a) :
    0 ≤ F a := by
  classical
  have hGood (p : M) : ∃ U ∈ 𝓝 p, ∀ a : InvariantForm N 4, NN (N := N) E a →
      Inside U a → 0 ≤ F a := h p
  choose U hU hPos using hGood
  have hCut (p : M) : ∃ χ : M → ℝ, SmoothScalar N χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ∉ U p → χ x = 0) ∧ ∀ᶠ x in 𝓝 p, χ x = 1 := by
    obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.mp (hU p)
    obtain ⟨χ, hχ, hBound, hOff, hOne⟩ := coarse_cut N B p W hW hpW
    exact ⟨χ, hχ, hBound, fun x hx => hOff x (mt (@hWU _) hx), hOne⟩
  choose χ hχ hBound hOff hOne using hCut
  have hPlateau (p : M) : ∃ V : Set M, V ⊆ {x | χ p x = 1} ∧ IsOpen V ∧ p ∈ V := by
    have hMem : {x | χ p x = 1} ∈ 𝓝 p := hOne p
    exact mem_nhds_iff.mp hMem
  choose V hVOne hV hpV using hPlateau
  have hCover : (Set.univ : Set M) ⊆ ⋃ p, V p :=
    fun p _ => Set.mem_iUnion.mpr ⟨p, hpV p⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hV hCover
  have hFinite (K : Finset M) : ∀ v : InvariantForm N 4, NN (N := N) E v →
      Inside (⋃ p ∈ K, V p) v → 0 ≤ F v := by
    induction K using Finset.induction_on with
    | empty =>
        intro v _ hIn
        have hZero (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i) :
            v.coefficient i z = 0 := hIn i z hz (by simp)
        have hEq := hadd v v v (fun i z hz => by rw [hZero i z hz, zero_add])
        linarith only [hEq]
    | @insert p K _ ih =>
        intro v hv hIn
        have hLeft := hPos p _ (weight_nonnegative E (hχ p) (fun x => (hBound p x).1) hv)
          (weight_inside (hχ p) (hOff p) v)
        have hRightInside : Inside (⋃ q ∈ K, V q)
            (weight (fun x => 1 - χ p x) (complement_smooth (hχ p)) v) := by
          intro i z hz hOutside
          change (1 - χ p (N.projection i z)) • v.coefficient i z = 0
          by_cases hp : N.projection i z ∈ V p
          · have hOneHere : χ p (N.projection i z) = 1 := hVOne p hp
            rw [hOneHere, sub_self] <;> exact zero_smul ℝ (v.coefficient i z)
          · have hout : N.projection i z ∉ ⋃ q ∈ insert p K, V q := by
              rw [Finset.set_biUnion_insert]
              intro hMem
              exact Or.elim hMem hp hOutside
            rw [hIn i z hz hout]
            apply ContinuousAlternatingMap.ext
            intro w
            change (1 - χ p (N.projection i z)) • (0 : ℂ) = 0
            simp
        have hRight := ih _
          (weight_nonnegative E (complement_smooth (hχ p)) (fun x => sub_nonneg.mpr (hBound p x).2) hv)
          hRightInside
        rw [weight_decomposition F hadd (hχ p) v]
        exact add_nonneg hLeft hRight
  exact hFinite J a ha (fun i z _ hz => (hz (hJ (Set.mem_univ (N.projection i z)))).elim)

theorem strict_positive [T2Space M] [CompactSpace M] (B : NativeAtlasLaws N)
    (E : E4 ≃L[ℝ] N.Model) (F : InvariantForm N 4 → ℝ)
    (hadd : ∀ a b c : InvariantForm N 4,
      (∀ i z, z ∈ N.domain i → a.coefficient i z = b.coefficient i z + c.coefficient i z) →
        F a = F b + F c)
    (h : ∀ p, Good (N := N) E F p) (a : InvariantForm N 4) (ha : NN (N := N) E a)
    (hh : ∀ i z, z ∈ N.domain i → ∃ m, 0 < m ∧ ReadBox (N := N) E F i z m)
    (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i) (hpos : 0 < value (N := N) E a i z) :
    0 < F a := by
  obtain ⟨m, hm, hBox⟩ := hh i z hz
  obtain ⟨U, hU, hRead⟩ := hBox
  obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.mp hU
  obtain ⟨χ, hχ, hBound, hOff, hOne⟩ := coarse_cut N B (N.projection i z) W hW hpW
  have hAt : 0 < value (N := N) E (weight χ hχ a) i z := by
    rw [value_weight, hOne.self_of_nhds, one_mul]
    exact hpos
  have hWeighted : 0 < m * F (weight χ hχ a) :=
    (hRead _ (weight_nonnegative E hχ (fun x => (hBound x).1) ha) ((weight_inside hχ hOff a).mono hWU)).2 hAt
  have hLeft : 0 < F (weight χ hχ a) := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt hn))) hWeighted
  have hRight := finite_positive B E F hadd h _
    (weight_nonnegative E (complement_smooth hχ) (fun x => sub_nonneg.mpr (hBound x).2) ha)
  rw [weight_decomposition F hadd hχ a]
  exact add_pos_of_pos_of_nonneg hLeft hRight

#print axioms finite_positive
#print axioms strict_positive

end Knot036.Box
end
