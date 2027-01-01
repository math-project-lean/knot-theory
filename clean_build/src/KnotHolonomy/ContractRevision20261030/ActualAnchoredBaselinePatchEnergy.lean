import KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches
import KnotHolonomy.ContractRevision20261030.ActualSlabLinearEnergy

/-!
SOURCE_ONLY until exact whole-file native validation.

The fixed actual end anchor is chosen before this estimate. The final
contract does not require a single local constant uniform in every
fallback anchor, so that stronger sufficient condition is not imposed.
The original baseline cover, actual end map and literal restricted
expanded-slab energies are unchanged. Constants still precede every
outward shift and data value. Local patch estimates are intermediate
obligations to be supplied, never new final Input assumptions.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualAnchoredBaselinePatchEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndTranslationSlabs
open NativeTimeSlabCover NativeCompactSlabGluing NativeEndPhysicalInverse
open KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
variable {delta : Bool → ℝ}
  (hphi : ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

/-- Same finite original baseline cover and one fixed actual anchor.
The patch constants and their finite sum precede n and the data; the
finite cover is never substituted for the original universal N(x). -/
theorem actualBaselinePatch_fixed_anchor_end_slab_energy
    (side : Bool) (anchor : endSource (G := S.completion) side) (k : ℕ) {A : Type*}
    (f e : A → ASDGeometry.Complement S.completion → ℝ≥0∞)
    (hpatch : ∀ p : ActualBaselineFixedPatch S hS hphi side k,
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ (n : ℕ) (hn : 2 ≤ n) (a : A),
          (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor ((n : ℝ)-2)
              (nativeTailTranslationAmount_nonneg n hn) ''
            ((Subtype.val : ASDGeometry.Complement S.completion →
              Completion.Ambient d) ⁻¹' p.ambient), f a q ∂S.measure) ≤
          C * ∫⁻ q in actualExpandedTimeSlab S.completion n, e a q ∂S.measure) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (a : A),
        (∫⁻ q in {q : ASDGeometry.Complement S.completion |
          q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
          f a q ∂S.measure) ≤
        C * ∫⁻ q in actualExpandedTimeSlab S.completion n, e a q ∂S.measure := by
  classical
  obtain ⟨t,p,_,_,_,_,hcover⟩ :=
    actualBaselineSlab_finite_fixed_patches S hS hphi side k
  choose C hC hbound using fun i : t => hpatch (p i)
  refine ⟨∑ i : t, C i,ENNReal.sum_lt_top.mpr (fun i _ => hC i),?_⟩
  intro n hn a
  let T := nativePhysicalEndTranslation S.completion side anchor ((n : ℝ)-2)
    (nativeTailTranslationAmount_nonneg n hn)
  let V (i : t) := T '' ((Subtype.val : ASDGeometry.Complement S.completion →
    Completion.Ambient d) ⁻¹' (p i).ambient)
  let E : ℝ≥0∞ := ∫⁻ q in actualExpandedTimeSlab S.completion n, e a q ∂S.measure
  have hslab := nativePhysicalEndTranslation_baseline_slab_image S.completion side anchor n hn
  calc
    _ = ∫⁻ q in T '' nativePhysicalEndTimeSlab S.completion side 2 3, f a q ∂S.measure :=
      congrArg (fun U => ∫⁻ q in U, f a q ∂S.measure) hslab.symm
    _ ≤ ∫⁻ q in ⋃ i : t, V i, f a q ∂S.measure :=
      lintegral_mono_set (hcover anchor ((n : ℝ)-2) (nativeTailTranslationAmount_nonneg n hn))
    _ ≤ ∑ i : t, ∫⁻ q in V i, f a q ∂S.measure := by
      simpa using nativeLIntegral_finite_union_le S.measure (f a) Finset.univ V
    _ ≤ ∑ i : t, C i*E := Finset.sum_le_sum (fun i _ => hbound i n hn a)
    _ = _ := (Finset.sum_mul _ _ _).symm

#print axioms actualBaselinePatch_fixed_anchor_end_slab_energy
end KnotHolonomy.ContractRevision20261030.ActualAnchoredBaselinePatchEnergy
end
