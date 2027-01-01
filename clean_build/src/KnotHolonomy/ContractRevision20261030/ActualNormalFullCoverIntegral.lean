import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
import KnotHolonomy.ContractRevision20261029.NativeScalarThreeTestIntegral

/-! Exact transfer of an integrable full-cover scalar to the original
physical normal chart.  The original angular map preserves Lebesgue
measure; the explicit nu factor from the Green pairings is retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualNormalFullCoverIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEPullback
open KnotHolonomy.ContractRevision20261020.NativeNormalSurfaceDensityBounds
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
open KnotHolonomy.ContractRevision20261029.NativeScalarThreeTestIntegral

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

def actualFullNormalScalarDensity (nu : ℕ) (D : MetricData G)
    (q0 : Complement G) (s : Completion.Surface disk) (f : Complement G → ℝ) : Model 4 → ℝ :=
  let e := actualNormalComplementChart G (D.normalCharts s) q0
  fun z => (nu : ℝ) * (e.source.indicator
    (fun y => actualNormalSurfaceDensity nu (D.surfaceMetrics s) y * f (e y)))
      (normalUniformizingCoordinates nu z)

theorem actualNormalCover_source_iff (nu : ℕ) (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4) :
    z ∈ ASDAdjoint.OffAxisSource (G := G) nu C ↔
      normalUniformizingCoordinates nu z ∈ (actualNormalComplementChart G C q0).source := by
  rw [actualNormalComplementChart_source]
  rfl

theorem actualNormalComplementChart_coverPoint (nu : ℕ) (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : ASDAdjoint.OffAxisSource (G := G) nu C) :
    actualNormalComplementChart G C q0 (normalUniformizingCoordinates nu z.val) =
      ASDAdjoint.coverPoint nu C z := by
  apply Subtype.ext
  exact actualNormalComplementChart_val G C q0 _
    ((actualNormalCover_source_iff G nu C q0 z.val).mp z.property)

theorem actualFullNormalScalarDensity_offAxis (nu : ℕ) (D : MetricData G)
    (q0 : Complement G) (s : Completion.Surface disk) (f : Complement G → ℝ)
    (z : ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s)) :
    actualFullNormalScalarDensity G nu D q0 s f z.val =
      (nu : ℝ) * actualNormalSurfaceDensity nu (D.surfaceMetrics s) z.val *
        f (ASDAdjoint.coverPoint nu (D.normalCharts s) z) := by
  dsimp only [actualFullNormalScalarDensity]
  rw [Set.indicator_of_mem
    ((actualNormalCover_source_iff G nu (D.normalCharts s) q0 z.val).mp z.property),
    actualNormalSurfaceDensity_uniformizing, actualNormalComplementChart_coverPoint]
  ring

theorem actualFullNormalScalarDensity_zero (nu : ℕ) (D : MetricData G)
    (q0 : Complement G) (s : Completion.Surface disk) (f : Complement G → ℝ)
    (z : Model 4) (hz : z ∉ ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s)) :
    actualFullNormalScalarDensity G nu D q0 s f z = 0 := by
  dsimp only [actualFullNormalScalarDensity]
  rw [Set.indicator_of_notMem
    (mt (actualNormalCover_source_iff G nu (D.normalCharts s) q0 z).mpr hz), mul_zero]

theorem actualFullNormalScalarDensity_transport
    (nu : ℕ) (hnu : 0 < nu) (D : MetricData G) (hD : ConeNormalForm G nu D)
    (mu : VolumeMeasure G) (hmu : MetricVolumeCondition G D.metric mu)
    (q0 : Complement G) (s : Completion.Surface disk)
    (f : Complement G → ℝ) (F : Model 4 → ℝ)
    (hf : AEStronglyMeasurable f mu)
    (hzero : ∀ q, q ∉ (actualNormalComplementChart G (D.normalCharts s) q0).target → f q = 0)
    (heq : F =ᵐ[volume] actualFullNormalScalarDensity G nu D q0 s f)
    (hF : Integrable F) :
    Integrable f mu ∧ (nu : ℝ) * (∫ q, f q ∂mu) = ∫ z, F z := by
  classical
  let e := actualNormalComplementChart G (D.normalCharts s) q0
  let H : Model 4 → ℝ := e.source.indicator
    (fun z => actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f (e z))
  have hfm : AEStronglyMeasurable (fun z => f (e z)) (volume.restrict e.source) :=
    (actualNormalChart_aemeasurable_comp G nu hnu D hD mu hmu q0 s e.source
      e.open_source.measurableSet (subset_refl _) f hf.aemeasurable.restrict).aestronglyMeasurable
  have hH : AEStronglyMeasurable H volume :=
    (aestronglyMeasurable_indicator_iff e.open_source.measurableSet).mpr
      ((actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).aestronglyMeasurable.restrict.mul hfm)
  have hnu0 : (nu : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hnu
  have hcomp : Integrable (H ∘ normalUniformizingCoordinates nu) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hnu0) _).mp
    exact hF.congr heq
  have hHi : Integrable H :=
    ((actualNormalUniformizing_measurePreserving nu hnu).integrable_comp hH).mp hcomp
  have htransport := actualNormalChart_compact_pairing_transport G nu hnu D hD mu hmu q0 s f H
    hzero
    (by
      intro z hz
      apply Set.indicator_of_notMem
      intro hz'
      exact hz ((mem_actualNormalComplementChart_source G (D.normalCharts s) q0 z).mp hz').1)
    (by intro z hz; simp only [H, e, Set.indicator_of_mem hz]) hHi
  refine ⟨htransport.1, ?_⟩
  rw [htransport.2, integral_congr_ae heq]
  change (nu : ℝ) * (∫ z, H z) = ∫ z, (nu : ℝ) * H (normalUniformizingCoordinates nu z)
  rw [integral_const_mul, actualNormalUniformizing_integral nu hnu H hH]

#print axioms actualFullNormalScalarDensity_transport
end KnotHolonomy.ContractRevision20261030.ActualNormalFullCoverIntegral
end
