import I07OriginalDeckAction
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Topology of the actual original normal uniformizer. All statements use
the literal original normalUniformizingCoordinates, with no cap chart or
alternative native covering inserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalUniformizerTopology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone CompatibleCover
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverSections Geometry.GG13 Geometry.GG17 I07OriginalDeckAction

theorem originalUniformizing_surjective (n : ℕ) (hn : 0 < n) :
    Surjective (normalUniformizingCoordinates n) := by
  intro y
  obtain ⟨v, hv⟩ := coverMap_surjective hn.ne' (normalProjection y)
  refine ⟨tangentialProjection y + normalInclusion v, ?_⟩
  simp only [normalUniformizingCoordinates, map_add, tangential_tangential,
    tangential_inclusion, normal_tangential, normal_inclusion, add_zero, zero_add]
  rw [hv, coordinate_split]

theorem originalUniformizing_proper (n : ℕ) :
    IsProperMap (normalUniformizingCoordinates n) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨normalUniformizingCoordinates_continuous n,
      fun C hC => actualNormalUniformizingCoordinates_preimage_isCompact n C hC⟩

theorem originalUniformizing_quotient (n : ℕ) (hn : 0 < n) :
    Topology.IsQuotientMap (normalUniformizingCoordinates n) :=
  (originalUniformizing_proper n).isClosedMap.isQuotientMap
    (normalUniformizingCoordinates_continuous n) (originalUniformizing_surjective n hn)


theorem originalUniformizing_deck (n : ℕ) (hn : 0 < n) (a : ZMod n) (z : Model 4) :
    normalUniformizingCoordinates n (originalDeck n a z) = normalUniformizingCoordinates n z :=
  KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalCharts.actualNormalUniformizingCoordinates_deck n hn (a.val : ℤ) z

theorem originalUniformizing_fibres (n : ℕ) (hn : 0 < n) (z w : Model 4) :
    normalUniformizingCoordinates n z = normalUniformizingCoordinates n w ↔
      ∃ a : ZMod n, originalDeck n a z = w := by
  constructor
  · intro h
    have ht : tangentialProjection z = tangentialProjection w := by
      simpa only [normalUniformizingCoordinates, map_add, tangential_tangential,
        tangential_inclusion, add_zero] using congrArg tangentialProjection h
    have hp : coverMap n (normalProjection z) = coverMap n (normalProjection w) := by
      simpa only [normalUniformizingCoordinates, map_add, normal_tangential,
        normal_inclusion, zero_add] using congrArg normalProjection h
    by_cases hz : normalProjection z = 0
    · have hw : normalProjection w = 0 := by
        apply norm_eq_zero.mp
        simpa only [coverMap_norm, hz, norm_zero] using (congrArg norm hp).symm
      refine ⟨0, ?_⟩
      rw [originalDeck_zero]
      calc z = tangentialProjection z := by
             simpa only [hz, map_zero, add_zero] using (coordinate_split z).symm
           _ = tangentialProjection w := ht
           _ = w := by simpa only [hw, map_zero, add_zero] using coordinate_split w
    · obtain ⟨c, hc, hcw⟩ := (coverMap_fiber_iff n hz (normalProjection w)).mp hp.symm
      obtain ⟨a, ha⟩ := circle_root_eq_deck n hn c hc
      refine ⟨a, ?_⟩
      change tangentialProjection z +
        normalInclusion (normalRotation (deckCircle n (a.val : ℤ)) (normalProjection z)) = w
      rw [← ha, ← hcw, ht, coordinate_split]
  · rintro ⟨a, rfl⟩
    exact (originalUniformizing_deck n hn a z).symm

theorem originalUniformizing_image_preimage (n : ℕ) (hn : 0 < n) (U : Set (Model 4)) :
    normalUniformizingCoordinates n ⁻¹' (normalUniformizingCoordinates n '' U) =
      ⋃ a : ZMod n, (originalDeck n a) ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨w, hw, hN⟩
    obtain ⟨a, ha⟩ := (originalUniformizing_fibres n hn z w).mp hN.symm
    exact Set.mem_iUnion.mpr ⟨a, by simpa only [Set.mem_preimage, ha] using hw⟩
  · intro hz
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
    exact ⟨originalDeck n a z, ha, originalUniformizing_deck n hn a z⟩

theorem originalUniformizing_open (n : ℕ) (hn : 0 < n) :
    IsOpenMap (normalUniformizingCoordinates n) := by
  intro U hU
  apply (originalUniformizing_quotient n hn).isOpen_preimage.mp
  rw [originalUniformizing_image_preimage n hn]
  exact isOpen_iUnion (fun a => hU.preimage (originalDeck n a).continuous)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalUniformizerTopology

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalUniformizerTopology
#print axioms originalUniformizing_surjective
#print axioms originalUniformizing_proper
#print axioms originalUniformizing_quotient

#print axioms originalUniformizing_fibres
#print axioms originalUniformizing_open
