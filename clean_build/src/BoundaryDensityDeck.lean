import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualAtlas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Lean.Util.CollectAxioms

/-! Exact multiplicity of the original boundary projection away from its
normal axis. The deck indices are the original ZMod n and their original
primitive-root rotations. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function MeasureTheory
open scoped Topology

namespace P038.BoundaryDensity
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection

theorem deckRoot_injective (n : ℕ) (hn : n ≠ 0) : Injective (deckRoot n hn) := by
  letI : NeZero n := ⟨hn⟩
  intro g h hgh
  have hg : deckRoot n hn g = primitiveDeckRoot n ^ g.val := by
    simpa only [ZMod.natCast_zmod_val] using deckRoot_natCast n hn g.val
  have hh : deckRoot n hn h = primitiveDeckRoot n ^ h.val := by
    simpa only [ZMod.natCast_zmod_val] using deckRoot_natCast n hn h.val
  have hv := (primitiveDeckRoot_primitive hn).pow_inj
    (ZMod.val_lt g) (ZMod.val_lt h) ((hg.symm.trans hgh).trans hh)
  exact ZMod.val_injective n hv

theorem normalRotation_free {z : E2} (hz : z ≠ 0) :
    Injective (fun c : Circle => normalRotation c z) := by
  intro c d h
  have hz' : normalComplexCLM z ≠ 0 := by
    intro h0
    exact hz (normalComplexCLM_injective (h0.trans (map_zero normalComplexCLM).symm))
  apply Subtype.ext
  have hc := congrArg normalComplexCLM h
  rw [normalRotation_complex, normalRotation_complex] at hc
  exact mul_right_cancel₀ hz' hc

theorem fullDeck_free (n : ℕ) (hn : n ≠ 0) (x : E3)
    (hx : (splitModel x).2 ≠ 0) : Injective (fun g : ZMod n => fullDeck n hn g x) := by
  intro g h he
  apply deckRoot_injective n hn
  apply normalRotation_free hx
  simpa only [split_fullDeck] using congrArg (fun y => (splitModel y).2) he

/-- The actual original fibre, inside any invariant subset of its original
chart, is equivalent to exactly ZMod n. No multiplicity is assumed. -/
def fullProjectionFiberEquiv (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) (hU : U ⊆ fullChartDomain K s)
    (hdeck : ∀ g : ZMod n, ∀ x ∈ U, fullDeck n hn g x ∈ U)
    (x : E3) (hx : x ∈ U) (haxis : (splitModel x).2 ≠ 0) :
    ZMod n ≃ {y : E3 // y ∈ U ∧ fullProjection K n s y = fullProjection K n s x} :=
  Equiv.ofBijective (fun g => ⟨fullDeck n hn g x,
    hdeck g x hx, fullProjection_deck K n hn s g x⟩) (by
    constructor
    · intro g h he
      exact fullDeck_free n hn x haxis (congrArg Subtype.val he)
    · intro y
      obtain ⟨g, hg⟩ := (fullProjection_fibres K n hn s x y (hU hx) (hU y.property.1)).mp
        y.property.2.symm
      exact ⟨g, Subtype.ext hg⟩)

theorem fullProjection_fiber_card (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (s : Circle) (U : Set E3) (hU : U ⊆ fullChartDomain K s)
    (hdeck : ∀ g : ZMod n, ∀ x ∈ U, fullDeck n hn g x ∈ U)
    (x : E3) (hx : x ∈ U) (haxis : (splitModel x).2 ≠ 0) :
    Nat.card {y : E3 // y ∈ U ∧ fullProjection K n s y = fullProjection K n s x} = n := by
  letI : NeZero n := ⟨hn⟩
  rw [Nat.card_congr (fullProjectionFiberEquiv K n hn s U hU hdeck x hx haxis).symm,
    Nat.card_eq_fintype_card, ZMod.card]

section OriginalActualAtlas
open KnotHolonomy.FullContracts20261013
open BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

theorem originalActualFull_fiber_card (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (s : Circle) (x : E3)
    (hx : x ∈ nativeDomain S hS side s) (haxis : (splitModel x).2 ≠ 0) :
    Nat.card {y : E3 // y ∈ nativeDomain S hS side s ∧
      fullProjection (ASDGeometry.endKnot (K := K) side) n s y =
        fullProjection (ASDGeometry.endKnot (K := K) side) n s x} = n :=
  fullProjection_fiber_card _ n hS.metric.1.ne' s (nativeDomain S hS side s)
    (nativeDomain_subset S hS side s)
    (fun g _ hg => nativeDomain_deck S hS side s g hg) x hx haxis

end OriginalActualAtlas

theorem normalAxis_volume_zero :
    (volume : Measure E3) {x | (splitModel x).2 = 0} = 0 := by
  let L : E3 →ₗ[ℝ] E2 := (LinearMap.snd ℝ E1 E2).comp splitModel.toLinearMap
  change volume (LinearMap.ker L : Set E3) = 0
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro h
  have he := LinearMap.congr_fun h
    (splitModel.symm (0, EuclideanSpace.basisFun (Fin 2) ℝ 0))
  have hz : EuclideanSpace.basisFun (Fin 2) ℝ 0 = 0 := by simpa [L] using he
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0 hz

theorem normalAxis_withDensity_zero (rho : E3 → ENNReal) :
    (volume.withDensity rho) {x | (splitModel x).2 = 0} = 0 :=
  (withDensity_absolutelyContinuous volume rho) normalAxis_volume_zero

#print axioms deckRoot_injective
#print axioms fullDeck_free
#print axioms fullProjectionFiberEquiv
#print axioms normalAxis_volume_zero

end P038.BoundaryDensity
