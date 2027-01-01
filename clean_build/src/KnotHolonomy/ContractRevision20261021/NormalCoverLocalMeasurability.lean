import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback

/-!
Local measurable pullback to every sheet of the original normal cover.
The physical field may be rough. The original positive volume density
and normal-form metric give the measure-class transfer, and the actual
covering map gives an open covering neighborhood. No global tensor
selector and no smooth-core approximation occur in this construction.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.NormalCoverLocalMeasurability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualCoverPatchSource (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (U : Set (ASDGeometry.Complement S.completion)) : Set (Model 4) :=
  (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source ∩
    (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀) ⁻¹' U

def actualCoverPatch (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (U : Set (ASDGeometry.Complement S.completion)) : Set (Model 4) :=
  ASDGeometry.normalUniformizingCoordinates nu ⁻¹' actualCoverPatchSource S q₀ s U

theorem actualCoverPatchSource_isOpen (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U) :
    IsOpen (actualCoverPatchSource S q₀ s U) := by
  let e := actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
  exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source hU

theorem actualCoverPatch_isOpen (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U) :
    IsOpen (actualCoverPatch S q₀ s U) :=
  (actualCoverPatchSource_isOpen S q₀ s U hU).preimage
    (ASDGeometry.normalUniformizingCoordinates_continuous nu)

theorem actualCoverPatch_subset_offAxis (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (U : Set (ASDGeometry.Complement S.completion)) :
    actualCoverPatch S q₀ s U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
  intro z hz
  rw [← actualNormalCover_source_preimage S.completion nu (S.atlas.charts s).chart q₀]
  exact hz.1

theorem actualCoverPatch_mem_iff (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (U : Set (ASDGeometry.Complement S.completion))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    z.val ∈ actualCoverPatch S q₀ s U ↔ coverPoint nu (S.atlas.charts s).chart z ∈ U := by
  change (ASDGeometry.normalUniformizingCoordinates nu z.val ∈
    (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source ∧
    actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
      (ASDGeometry.normalUniformizingCoordinates nu z.val) ∈ U) ↔ _
  rw [actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ z]
  have hs : ASDGeometry.normalUniformizingCoordinates nu z.val ∈
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source := by
    change z.val ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source
    rw [actualNormalCover_source_preimage]
    exact z.property
  exact ⟨And.right, fun h => ⟨hs, h⟩⟩

/-- The exact old measure-class transfer, localized to an actual open
physical set. The field and the covering map are unchanged pointwise. -/
theorem actualCoverPatch_aestronglyMeasurable (hS : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    {W : Type*} [NormedAddCommGroup W] [SecondCountableTopology W]
    (f : ASDGeometry.Complement S.completion → W)
    (hf : AEStronglyMeasurable f (S.measure.restrict U)) :
    AEStronglyMeasurable (fun z =>
      f (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
        (ASDGeometry.normalUniformizingCoordinates nu z)))
      (volume.restrict (actualCoverPatch S q₀ s U)) := by
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  let Q := actualCoverPatchSource S q₀ s U
  have hQ : MeasurableSet Q := (actualCoverPatchSource_isOpen S q₀ s U hU).measurableSet
  have himage : actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ '' Q ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hfQ : AEMeasurable f
      (S.measure.restrict (actualNormalComplementChart S.completion
        (S.atlas.charts s).chart q₀ '' Q)) :=
    hf.aemeasurable.mono_measure (Measure.restrict_mono himage le_rfl)
  have hchart := hS.atlasReduction.1 s
  have hsub : Q ⊆ (actualNormalComplementChart S.completion
      (S.metricData.normalCharts s) q₀).source := by
    rw [← hchart]
    exact inter_subset_left
  rw [hchart] at hfQ
  have hp := actualNormalCover_aemeasurable_comp S.completion nu hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume q₀ s Q hQ hsub f hfQ
  rw [← hchart] at hp
  exact hp.aestronglyMeasurable

#print axioms actualCoverPatch_isOpen
#print axioms actualCoverPatch_subset_offAxis
#print axioms actualCoverPatch_mem_iff
#print axioms actualCoverPatch_aestronglyMeasurable

end KnotHolonomy.ContractRevision20261021.NormalCoverLocalMeasurability
