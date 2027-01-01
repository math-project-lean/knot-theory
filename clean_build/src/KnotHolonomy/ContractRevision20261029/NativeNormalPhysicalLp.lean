import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLpTransfer
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

/-! Finite-exponent Lp transfer from the ORIGINAL physical measure to
its ORIGINAL uncovered normal coordinates. The already proved exact
all-sheet measure law and compact positive original density are reused.
Full chart compact sets may meet the axis, which is a proved null set. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261029.NativeNormalPhysicalLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLpTransfer
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]

theorem actualNormalChart_compact_memLp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (A : Set (Model 4)) (hA : MeasurableSet A) (hAQ : A ⊆ Q)
    (hsource : A ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (p : ℝ≥0∞) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (f : ASDGeometry.Complement G → W) (hf : MemLp f p μ) :
    MemLp (fun z => f (actualNormalComplementChart G (D.normalCharts s) q₀ z)) p
      (volume.restrict A) := by
  have hm := (actualNormalChart_aemeasurable_comp G nu hnu D hD μ hμ q₀ s A hA hsource
    f hf.aemeasurable.restrict).aestronglyMeasurable
  have hcover := actualNormalCover_compact_memLp G nu hnu D hD μ hμ q₀ s Q hQ A hA hAQ hsource
    p hp0 hptop f (hf.mono_measure Measure.restrict_le_self)
  have hpres := (actualNormalUniformizing_measurePreserving nu hnu).restrict_preimage hA
  change eLpNorm _ p _ < ⊤
  rwa [← eLpNorm_comp_measurePreserving hm hpres]

theorem actualNormalChart_fullCompact_restrict_eq (C : ASDGeometry.AdaptedNormalChart G)
    (q₀ : ASDGeometry.Complement G) (Q : Set (Model 4)) (hsub : Q ⊆ C.chart.source) :
    volume.restrict (Q ∩ (actualNormalComplementChart G C q₀).source) = volume.restrict Q := by
  apply Measure.restrict_congr_set
  filter_upwards [actualNormalProjection_ne_zero_ae] with z hz
  apply propext
  change (z ∈ Q ∧ z ∈ (actualNormalComplementChart G C q₀).source) ↔ z ∈ Q
  constructor
  · exact fun h => h.1
  · intro hq
    refine ⟨hq,(mem_actualNormalComplementChart_source G C q₀ z).mpr ⟨hsub hq,?_⟩⟩
    intro hn
    apply hz
    ext i
    fin_cases i <;> simp [ASDGeometry.normalProjection,EuclideanSpace.inner_single_left,hn.1,hn.2]

theorem actualNormalChart_fullCompact_memLp (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hsub : Q ⊆ (D.normalCharts s).chart.source)
    (p : ℝ≥0∞) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (f : ASDGeometry.Complement G → W) (hf : MemLp f p μ) :
    MemLp (fun z => f (actualNormalComplementChart G (D.normalCharts s) q₀ z)) p
      (volume.restrict Q) := by
  rw [← actualNormalChart_fullCompact_restrict_eq G (D.normalCharts s) q₀ Q hsub]
  exact actualNormalChart_compact_memLp G nu hnu D hD μ hμ q₀ s Q hQ
    (Q ∩ (actualNormalComplementChart G (D.normalCharts s) q₀).source)
    (hQ.measurableSet.inter (actualNormalComplementChart G (D.normalCharts s) q₀).open_source.measurableSet)
    inter_subset_left inter_subset_right p hp0 hptop f hf

#print axioms actualNormalChart_fullCompact_memLp
end KnotHolonomy.ContractRevision20261029.NativeNormalPhysicalLp
