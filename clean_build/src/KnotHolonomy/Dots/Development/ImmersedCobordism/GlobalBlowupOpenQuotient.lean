import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupOpenTransfers

/-! # The actual quotient is open and each actual piece embeds openly -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalBlowupQuotient_isQuotientMap (d : ImmersedDisk K) :
    IsQuotientMap (globalBlowupQuotient d) := isQuotientMap_quotient_mk'

theorem globalBlowupQuotient_continuous (d : ImmersedDisk K) :
    Continuous (globalBlowupQuotient d) := (globalBlowupQuotient_isQuotientMap d).continuous

theorem global_saturation_exterior (d : ImmersedDisk K) (U : Set (GlobalBlowupPieces d)) :
    Sum.inl ⁻¹' (globalBlowupQuotient d ⁻¹' (globalBlowupQuotient d '' U)) =
      Sum.inl ⁻¹' U ∪ globalExteriorTransfer d (Sum.inr ⁻¹' U) := by
  ext a
  constructor
  · rintro ⟨z, hz, he⟩
    cases z with
    | inl b =>
      have hh : b = a := (globalBlowupQuotient_eq_iff d (.inl b) (.inl a)).mp he
      subst b
      exact Or.inl hz
    | inr b =>
      exact Or.inr ⟨b, hz, ((globalBlowupQuotient_eq_iff d (.inr b) (.inl a)).mp he).symm⟩
  · rintro (ha | ⟨b, hb, he⟩)
    · exact ⟨.inl a, ha, rfl⟩
    · exact ⟨.inr b, hb, (globalBlowupQuotient_eq_iff d (.inr b) (.inl a)).mpr he.symm⟩

theorem global_saturation_local (d : ImmersedDisk K) (U : Set (GlobalBlowupPieces d)) :
    Sum.inr ⁻¹' (globalBlowupQuotient d ⁻¹' (globalBlowupQuotient d '' U)) =
      Sum.inr ⁻¹' U ∪ globalLocalTransfer d (Sum.inl ⁻¹' U) := by
  ext b
  constructor
  · rintro ⟨z, hz, he⟩
    cases z with
    | inl a =>
      exact Or.inr ⟨a, hz, (globalBlowupQuotient_eq_iff d (.inl a) (.inr b)).mp he⟩
    | inr c =>
      have hh : c = b := (globalBlowupQuotient_eq_iff d (.inr c) (.inr b)).mp he
      subst c
      exact Or.inl hz
  · rintro (hb | ⟨a, ha, he⟩)
    · exact ⟨.inr b, hb, rfl⟩
    · exact ⟨.inl a, ha, (globalBlowupQuotient_eq_iff d (.inl a) (.inr b)).mpr he⟩

theorem global_saturation_isOpen (d : ImmersedDisk K) (U : Set (GlobalBlowupPieces d)) (hU : IsOpen U) :
    IsOpen (globalBlowupQuotient d ⁻¹' (globalBlowupQuotient d '' U)) := by
  apply isOpen_sum_iff.mpr
  rw [global_saturation_exterior, global_saturation_local]
  have hl := hU.preimage continuous_inl
  have hr := hU.preimage continuous_inr
  exact ⟨hl.union (globalExteriorTransfer_isOpen d _ hr), hr.union (globalLocalTransfer_isOpen d _ hl)⟩

theorem globalBlowupQuotient_isOpenMap (d : ImmersedDisk K) : IsOpenMap (globalBlowupQuotient d) := by
  intro U hU
  exact (globalBlowupQuotient_isQuotientMap d).isOpen_preimage.mp (global_saturation_isOpen d U hU)

theorem globalBlowupQuotient_isOpenQuotientMap (d : ImmersedDisk K) :
    IsOpenQuotientMap (globalBlowupQuotient d) :=
  ⟨globalBlowupQuotient_surjective d, globalBlowupQuotient_continuous d, globalBlowupQuotient_isOpenMap d⟩

/-- The old open exterior is genuinely an open subspace of the quotient. -/
theorem globalExteriorInclusion_isOpenEmbedding (d : ImmersedDisk K) : IsOpenEmbedding (globalExteriorInclusion d) :=
  .of_continuous_injective_isOpenMap ((globalBlowupQuotient_continuous d).comp continuous_inl)
    (globalExteriorInclusion_injective d) ((globalBlowupQuotient_isOpenMap d).comp isOpenMap_inl)

/-- The full disjoint local coproduct is genuinely an open subspace, preserving every exceptional point. -/
theorem globalLocalInclusion_isOpenEmbedding (d : ImmersedDisk K) : IsOpenEmbedding (globalLocalInclusion d) :=
  .of_continuous_injective_isOpenMap ((globalBlowupQuotient_continuous d).comp continuous_inr)
    (globalLocalInclusion_injective d) ((globalBlowupQuotient_isOpenMap d).comp isOpenMap_inr)

instance globalBlowup_secondCountable (d : ImmersedDisk K) : SecondCountableTopology (GlobalBlowup d) :=
  (globalBlowupQuotient_isOpenQuotientMap d).secondCountableTopology

end KnotHolonomy.Dots.Development.ImmersedCobordism
