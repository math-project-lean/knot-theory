import I07OriginalCoverJetBridge
import I07OriginalUniformizerTopology

/-! A local native atlas made from the literal original full uniformizer.
The base is its original open chart target. The one chart keeps its complete
axis, and all cyclic deck arrows are retained. This is a genuine local
producer, not an equality postulated between unrelated atlas parameters. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalAtlas
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open I07OriginalDeckAction I07OriginalUniformizerTopology
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open I07OriginalCoverJetBridge NativeFiniteJets

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

abbrev Base := ↥(S.atlas.charts s).chart.chart.target
abbrev domain : Set (Model 4) :=
  uniformizingSource S.completion nu (S.atlas.charts s).chart

def basePoint : Base S s := ⟨Completion.surfaceMap disk s, S.atlas.covers_surface s⟩

/-- The outside value only totalizes a map whose chart domain stays unchanged. -/
def projection (z : Model 4) : Base S s := by
  classical
  exact if hz : z ∈ domain S s then
    ⟨uniformizingMap S.completion nu (S.atlas.charts s).chart z,
      (S.atlas.charts s).chart.chart.map_source hz⟩
    else basePoint S s

theorem projection_val (z : Model 4) (hz : z ∈ domain S s) :
    (projection S s z).val = uniformizingMap S.completion nu (S.atlas.charts s).chart z := by
  simp [projection, hz]

theorem projection_continuous : ContinuousOn (projection S s) (domain S s) := by
  apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
  have hf : ContinuousOn (uniformizingMap S.completion nu (S.atlas.charts s).chart)
      (domain S s) :=
    (S.atlas.charts s).chart.chart.continuousOn.comp
      (normalUniformizingCoordinates_continuous nu).continuousOn (fun _ hz => hz)
  exact hf.congr (fun z hz => projection_val S s z hz)

theorem projection_open (W : Set (Model 4)) (hW : IsOpen W) (hsub : W ⊆ domain S s) :
    IsOpen (projection S s '' W) := by
  let C := (S.atlas.charts s).chart
  have hN : IsOpen (normalUniformizingCoordinates nu '' W) :=
    originalUniformizing_open nu (S.atlas.charts s).positive_order W hW
  have hsubN : normalUniformizingCoordinates nu '' W ⊆ C.chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub hz
  have hf : IsOpen (uniformizingMap S.completion nu C '' W) := by
    change IsOpen ((C.chart ∘ normalUniformizingCoordinates nu) '' W)
    rw [Set.image_comp]
    exact C.chart.isOpen_image_of_subset_source hN hsubN
  have he : projection S s '' W =
      Subtype.val ⁻¹' (uniformizingMap S.completion nu C '' W) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (projection_val S s z (hsub hz)).symm⟩
    · rintro ⟨z, hz, hq⟩
      refine ⟨z, hz, Subtype.ext ?_⟩
      exact (projection_val S s z (hsub hz)).trans hq
  rw [he]
  exact hf.preimage continuous_subtype_val

theorem projection_surjective (q : Base S s) :
    ∃ z, z ∈ domain S s ∧ projection S s z = q := by
  let C := (S.atlas.charts s).chart
  obtain ⟨z, hz⟩ := originalUniformizing_surjective nu (S.atlas.charts s).positive_order
    (C.chart.symm q.val)
  have hd : z ∈ domain S s := by
    change normalUniformizingCoordinates nu z ∈ C.chart.source
    rw [hz]
    exact C.chart.map_target q.property
  refine ⟨z, hd, Subtype.ext ?_⟩
  rw [projection_val S s z hd]
  change C.chart (normalUniformizingCoordinates nu z) = q.val
  rw [hz, C.chart.right_inv q.property]

theorem rotation_mem (a : ZMod nu) (z : Model 4) (hz : z ∈ domain S s) :
    originalDeck nu a z ∈ domain S s := by
  change normalUniformizingCoordinates nu (originalDeck nu a z) ∈
    (S.atlas.charts s).chart.chart.source
  rw [originalUniformizing_deck nu (S.atlas.charts s).positive_order]
  exact hz

theorem rotation_projection (a : ZMod nu) (z : Model 4) (hz : z ∈ domain S s) :
    projection S s (originalDeck nu a z) = projection S s z := by
  apply Subtype.ext
  rw [projection_val S s _ (rotation_mem S s a z hz), projection_val S s z hz]
  change (S.atlas.charts s).chart.chart
      (normalUniformizingCoordinates nu (originalDeck nu a z)) = _
  rw [originalUniformizing_deck nu (S.atlas.charts s).positive_order]
  rfl

theorem projection_fibres (z w : Model 4) (hz : z ∈ domain S s) (hw : w ∈ domain S s) :
    projection S s z = projection S s w ↔ ∃ a : ZMod nu, originalDeck nu a z = w := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    rw [projection_val S s z hz, projection_val S s w hw] at hv
    have hN : normalUniformizingCoordinates nu z = normalUniformizingCoordinates nu w :=
      (S.atlas.charts s).chart.chart.injOn hz hw hv
    exact (originalUniformizing_fibres nu (S.atlas.charts s).positive_order z w).mp hN
  · rintro ⟨a, rfl⟩
    exact (rotation_projection S s a z hz).symm

theorem rotation_derivative (a : ZMod nu) (z : Model 4) (hz : z ∈ domain S s) :
    (originalDeckEquiv nu (S.atlas.charts s).positive_order a).toContinuousLinearMap =
      fderivWithin ℝ (fun y => originalDeck nu a y) (domain S s) z := by
  rw [fderivWithin_of_isOpen (S.atlas.charts s).uniformizing_open hz]
  exact (originalDeck nu a).fderiv.symm

def atlas : NativeAtlasData (Base S s) where
  dimension := 4
  Chart := Unit
  domain _ := domain S s
  domain_open _ := (S.atlas.charts s).uniformizing_open
  projection _ := projection S s
  projection_continuous _ := projection_continuous S s
  projection_open _ := projection_open S s
  covers q := by
    obtain ⟨z, hz, hq⟩ := projection_surjective S s q
    exact ⟨(), z, hz, hq⟩
  order _ := nu
  order_pos _ := (S.atlas.charts s).positive_order
  deck _ a := originalDeck nu a
  deck_mem _ := rotation_mem S s
  deck_zero _ z _ := originalDeck_zero nu z
  deck_add _ a b z _ := originalDeck_add nu (S.atlas.charts s).positive_order a b z
  deck_projection _ := rotation_projection S s
  projection_fibres _ := projection_fibres S s
  deck_smooth _ a := (originalDeck nu a).contDiff.contDiffOn
  deckDerivative _ a _ := originalDeckEquiv nu (S.atlas.charts s).positive_order a
  deckDerivative_eq _ := rotation_derivative S s
  Arrow := ZMod nu
  sourceChart _ := ()
  targetChart _ := ()
  arrowDomain _ := domain S s
  arrowDomain_open _ := (S.atlas.charts s).uniformizing_open
  arrowDomain_subset _ := Subset.rfl
  arrow a := originalDeck nu a
  arrow_mem := rotation_mem S s
  arrow_projection := rotation_projection S s
  arrow_smooth a := (originalDeck nu a).contDiff.contDiffOn
  derivative a _ := originalDeckEquiv nu (S.atlas.charts s).positive_order a
  derivative_eq := rotation_derivative S s

theorem atlas_domain (i : (atlas S s).Chart) :
    (atlas S s).domain i = uniformizingSource S.completion nu (S.atlas.charts s).chart := rfl

theorem atlas_projection (i : (atlas S s).Chart) (z : Model 4) (hz : z ∈ (atlas S s).domain i) :
    ((atlas S s).projection i z).val =
      uniformizingMap S.completion nu (S.atlas.charts s).chart z := projection_val S s z hz

/-- Literal coefficient production in that exact original chart and colour fibre. -/
def referenceConnection (hS : S.GeometryConditions) :
    LocalConnectionCoefficients (atlas S s) (fun _ => AdjointModel) where
  coefficient _ := referenceCoverCoefficients S hS s
  christoffel _ := originalModelGamma (actualAtlasCoverSmoothMetric S hS s)

theorem original_covariant_eq (hS : S.GeometryConditions) {p : ℕ}
    (i : (atlas S s).Chart) (T : Model 4 → NativeOrdered 4 p AdjointModel) (z : Model 4) :
    NativeNormalCoverCovariantTensor.actualReferenceCoverCovariantTensor S hS s T z =
      orderedCovariantTensor (referenceConnection S s hS) i T z := by
  rw [actualReferenceCoverCovariantTensor_eq_rawJet S hS s,
    nativeCovariantTensor_eq_rawJet]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalAtlas

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalAtlas
#print axioms atlas
#print axioms original_covariant_eq
