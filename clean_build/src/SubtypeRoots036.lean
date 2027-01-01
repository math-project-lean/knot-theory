import NativeGradient
import RadialPositive
import RadialMetric
import ZeroTags036
import CapGMatch
import PartialZero
import EndZone
import ReverseMatched
import SelectedOutput
import OutgoingPosting
import FullEndStar
import NativePack
import ReadOperator
import IncomingPosting
import RegularDetection
import RegularEndExtension
import ZeroEnergy
import DualOnCover
import CylinderHodgeInverse
import PhysicalTrace
import OrdinaryFirst
import CylinderRanks
import AddedFirst
import CapCoefficients
import AllRanks
import PhysicalQuadrant
import PhysicalCapEnergy
import EndRawFirst
import AddedStar

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter Topology Manifold
open scoped Manifold ContDiff BigOperators

namespace Knot036.Chart

section Subtype

variable {X : Type*} (S : Set X)

def widenZeros (K : Finset (↥S)) : Finset X :=
  K.map ⟨Subtype.val, Subtype.val_injective⟩

def widenSign (s : (↥S) → ℝ) (x : X) : ℝ := by
  classical
  exact if h : x ∈ S then s ⟨x, h⟩ else 0

theorem widen_mem (K : Finset (↥S)) (x : X) (hx : x ∈ widenZeros S K) : x ∈ S := by
  unfold widenZeros at hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
  exact y.property

theorem widen_iff (K : Finset (↥S)) (y : ↥S) : y.val ∈ widenZeros S K ↔ y ∈ K := by
  unfold widenZeros
  constructor
  · intro hy
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hy
    exact (Subtype.ext he : z = y) ▸ hz
  · intro hy
    exact Finset.mem_map.mpr ⟨y, hy, rfl⟩

theorem widen_read (s : (↥S) → ℝ) (y : ↥S) : widenSign S s y.val = s y := by
  simp only [widenSign, dif_pos y.property]

theorem widen_sum (K : Finset (↥S)) (s : (↥S) → ℝ) :
    (∑ x ∈ widenZeros S K, widenSign S s x) = ∑ y ∈ K, s y := by
  unfold widenZeros
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl (fun y _ => widen_read S s y)

end Subtype

open KnotHolonomy.ContractRevision20261117.SourceForward0306

local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TE09.Plane M]
  [IsManifold 𝓘(ℝ,TE09.Plane) ∞ M] [hT2 : T2Space M] [hCompact : CompactSpace M]
  {E : M → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  {A : TE09.OrientedBundleAtlas E}

include hT2 hCompact in
theorem actual_zero_sign (D : TE09Data A) :
    letI : Fintype ↥D.Z := D.finite_zeros.fintype
    (∑ y ∈ D.zeros, sectionSign D y) =
      ∑ z : ↥D.Z, ((SignType.sign (D.verticalDerivative z).det : ℤ) : ℝ) := by
  classical
  letI : Fintype ↥D.Z := D.finite_zeros.fintype
  refine (section_index D).trans ?_
  apply Finset.sum_congr rfl
  intro z _
  let L : TE09.Plane ≃ₗ[ℝ] TE09.Plane :=
    LinearEquiv.ofBijective (D.verticalDerivative z).toLinearMap (D.verticalDerivative_bijective z)
  have hne : (D.verticalDerivative z).det ≠ 0 := L.isUnit_det'.ne_zero
  by_cases hp : 0 < (D.verticalDerivative z).det
  · simp only [if_pos hp, sign_eq_one_iff.mpr hp, SignType.coe_one, Int.cast_one]
  · have hn : (D.verticalDerivative z).det < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
    simp only [if_neg hp, sign_eq_neg_one_iff.mpr hn, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]

#print axioms widenZeros
#print axioms widenSign
#print axioms widen_mem
#print axioms widen_iff
#print axioms widen_read
#print axioms widen_sum
#print axioms actual_zero_sign

end Knot036.Chart
end
