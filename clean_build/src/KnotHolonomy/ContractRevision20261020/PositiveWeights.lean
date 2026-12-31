import KnotHolonomy.FullContracts20261013.ASDSetup

/-! Additive contract revision. The original declarations and carriers are
unchanged. Positivity concerns the SAME smooth scalar lift on each complete
uniformizingSource, including its axis, not a second independent witness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.ASDDomains
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)

/-- One witness simultaneously satisfies the three original scalar conditions
and strict positivity on the full source. No global uniform lower bound is added. -/
def PositiveOrbifoldScalar (phi : ASDGeometry.Complement G → ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∀ s : Completion.Surface d, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource G ν (atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (atlas.charts s).chart,
        f z.val = phi (ASDAdjoint.coverPoint ν (atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart, 0 < f z)

/-- Witness-preserving forgetting only. No converse is asserted. -/
theorem positiveOrbifoldScalar_to_original
    {phi : ASDGeometry.Complement G → ℝ}
    (h : PositiveOrbifoldScalar E atlas phi) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar E atlas phi := by
  intro s
  obtain ⟨f, hsmooth, hmatch, hdeck, _hpositive⟩ := h s
  exact ⟨f, hsmooth, hmatch, hdeck⟩

/-- Retains the original complement bounds and exact tails for every t > 1.
Only the axis-inclusive scalar admission is strengthened. -/
def RegularEndRescalingCondition (reducible : Bool → Prop) (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement G → ℝ) : Prop :=
  KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
    (G := G) reducible delta phi ∧ PositiveOrbifoldScalar E atlas phi

theorem regularEndRescalingCondition_to_original
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OriginalEndRescalingCondition
      E atlas reducible delta phi :=
  ⟨h.1, positiveOrbifoldScalar_to_original E atlas h.2⟩
end KnotHolonomy.ContractRevision20261020.ASDDomains

namespace KnotHolonomy.ContractRevision20261020.ASDSetup.Raw
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)

/-- Uses the original Raw's very same bundle, atlas, delta and weight. -/
def RegularEndWeightConditions (reducibleEnds : Bool → Prop) : Prop :=
  KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducibleEnds S.delta S.weight

theorem regularEndWeightConditions_to_original
    {reducibleEnds : Bool → Prop}
    (h : RegularEndWeightConditions S reducibleEnds) :
    S.EndWeightConditions reducibleEnds :=
  KnotHolonomy.ContractRevision20261020.ASDDomains.regularEndRescalingCondition_to_original
    S.bundle S.atlas h
end KnotHolonomy.ContractRevision20261020.ASDSetup.Raw
