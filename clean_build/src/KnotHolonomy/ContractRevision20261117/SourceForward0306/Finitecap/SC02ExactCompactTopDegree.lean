import KnotHolonomy.ContractRevision20261114.ActualCapComplexLinearDifferential030
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF02
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114
open ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev ActualNativeTopForm := capComplexSmoothSubmodule x d n hn 4

def actualTopFormSupport (a : ActualNativeTopForm x d n hn) : Set (ActualCapInterior x d n hn) :=
  closure {p | a.val p ≠ 0}

theorem actualTopFormSupport_add (a b : ActualNativeTopForm x d n hn) :
    actualTopFormSupport x d n hn (a+b) ⊆
      actualTopFormSupport x d n hn a ∪ actualTopFormSupport x d n hn b := by
  unfold actualTopFormSupport
  rw [←closure_union]
  apply closure_mono
  intro p hp
  by_cases ha : a.val p = 0
  · by_cases hb : b.val p = 0
    · exfalso
      apply hp
      change a.val p + b.val p = 0
      rw [ha,hb,zero_add]
    · exact Or.inr hb
  · exact Or.inl ha

theorem actualTopFormSupport_smul (c : ℂ) (a : ActualNativeTopForm x d n hn) :
    actualTopFormSupport x d n hn (c • a) ⊆ actualTopFormSupport x d n hn a := by
  unfold actualTopFormSupport
  apply closure_mono
  intro p hp ha
  apply hp
  change c • a.val p = 0
  change a.val p = 0 at ha
  rw [ha]
  apply ContinuousAlternatingMap.ext
  intro v
  change c * (0 : ℂ) = 0
  exact mul_zero c

theorem actualNativeTopFormSupport_zero :
    actualTopFormSupport x d n hn 0 = ∅ := by
  unfold actualTopFormSupport
  simp

/-- The genuine compactly supported degree-four submodule of the retained
030 complex smooth carrier. The choice-free support is on the exact cap interior. -/
def actualCompactNativeTopForms : Submodule ℂ (ActualNativeTopForm x d n hn) where
  carrier := {a | IsCompact (actualTopFormSupport x d n hn a)}
  zero_mem' := by
    change IsCompact (actualTopFormSupport x d n hn 0)
    rw [actualNativeTopFormSupport_zero]
    exact isCompact_empty
  add_mem' := by
    intro a b ha hb
    exact (ha.union hb).of_isClosed_subset isClosed_closure (actualTopFormSupport_add x d n hn a b)
  smul_mem' := by
    intro c a ha
    exact ha.of_isClosed_subset isClosed_closure (actualTopFormSupport_smul x d n hn c a)

#print axioms actualCompactNativeTopForms
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
