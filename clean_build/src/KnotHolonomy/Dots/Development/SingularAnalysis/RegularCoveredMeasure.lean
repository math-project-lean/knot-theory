import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceMeasureTransport
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredConnection

/-! Genuine covered-parameter pushforward of the actual regular source volume.
Totalizations are measurable and used only modulo the proved null omitted set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration ReferenceConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Measurable extension of the genuine native tube parameter; the fixed
complement point is used only outside its actual open source. -/
def regularSourceParam (K : Representative) (b : Complement K) : Source → Complement K :=
  Function.extend (fun x : nativeTubeSourceOpen K => (x : Source)) (nativeTubeParam K) (fun _ => b)

theorem regularSourceParam_measurable (K : Representative) (b : Complement K) :
    Measurable (regularSourceParam K b) :=
  (MeasurableEmbedding.subtype_coe (nativeTubeSourceOpen K).isOpen.measurableSet).measurable_extend
    (nativeTubeParam_contMDiff K).continuous.measurable measurable_const

theorem regularSourceParam_apply (K : Representative) (b : Complement K) (x : nativeTubeSourceOpen K) :
    regularSourceParam K b (x : Source) = nativeTubeParam K x :=
  Subtype.val_injective.extend_apply _ _ _

theorem regularSourceParam_coordinates (K : Representative) (b p : Complement K)
    (hp : p ∈ puncturedTube K) : regularSourceParam K b (nativeTubeSourceCoordinates K p) = p := by
  rw [nativeTubeSourceCoordinates_eq K hp]
  change regularSourceParam K b (nativeTubeSourceOfPoint K p hp : Source) = p
  rw [regularSourceParam_apply, nativeTubeParam_sourceOfPoint]

/-- Exact native parameter pushforward, retaining the one cone-density factor. -/
theorem regularSourceParam_map (K : Representative) (b : Complement K) {nu : ℝ} (hnu : 0 < nu)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    Measure.map (regularSourceParam K b) (regularTubeSourceMeasure K R) =
      ENNReal.ofReal nu • (patchedConeMeasure K nu).restrict (complementTubeBall K R) := by
  rw [regularSourceMeasure_eq_coordinate_map K hnu hR, Measure.map_smul _ (regularSourceParam_measurable K b).aemeasurable,
    Measure.map_map (regularSourceParam_measurable K b) (nativeTubeSourceCoordinates_measurable K)]
  have hRt : R ≤ tubeRadius K := hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have he : regularSourceParam K b ∘ nativeTubeSourceCoordinates K =ᵐ[
      (patchedConeMeasure K nu).restrict (complementTubeBall K R)] id := by
    filter_upwards [ae_restrict_mem (complementTubeBall_isOpen K hRt).measurableSet] with p hp
    exact regularSourceParam_coordinates K b p (complementTubeBall_subset K hRt hp)
  rw [Measure.map_congr he, Measure.map_id]

/-- The true covered parameter, with the same harmless source totalization. -/
def regularCoveredParam (K : Representative) (n : ℕ) (b : Complement K) : Source → Complement K :=
  regularSourceParam K b ∘ tubeSourceCover n

theorem regularCoveredParam_measurable (K : Representative) (n : ℕ) (b : Complement K) :
    Measurable (regularCoveredParam K n b) :=
  (regularSourceParam_measurable K b).comp (tubeSourceCover_continuous n).measurable

theorem regularCoveredParam_apply (K : Representative) (n : ℕ) (b : Complement K)
    (x : nativeTubeSourceOpen K) :
    regularCoveredParam K n b (x : Source) = nativeTubeCoveredParam K n x := by
  change regularSourceParam K b (nativeTubeSourceCover K n x : Source) = _
  rw [regularSourceParam_apply]
  rfl

/-- Exact degree formula as equality of actual native measures. -/
theorem regularCoveredParam_map (K : Representative) {n : ℕ} (hn : n ≠ 0) (b : Complement K)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    Measure.map (regularCoveredParam K n b) (regularTubeSourceMeasure K R) =
      (n : ENNReal) • (patchedConeMeasure K (n : ℝ)).restrict (complementTubeBall K R) := by
  rw [regularCoveredParam, ← Measure.map_map (regularSourceParam_measurable K b)
    (tubeSourceCover_continuous n).measurable, regularTubeSourceMeasure_map_cover K hn R,
    regularSourceParam_map K b (by exact_mod_cast Nat.pos_of_ne_zero hn : 0 < (n : ℝ)) hR,
    ENNReal.ofReal_natCast]

/-- The genuine punctured native map has the same exact degree, with no
totalized point used in the resulting map or L2 carrier. -/
theorem nativeTubeCoveredParam_map (K : Representative) {n : ℕ} (hn : n ≠ 0) (b : Complement K)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    Measure.map (nativeTubeCoveredParam K n) (regularOpenSourceMeasure K R) =
      (n : ENNReal) • (patchedConeMeasure K (n : ℝ)).restrict (complementTubeBall K R) := by
  have he : regularCoveredParam K n b ∘ (fun x : nativeTubeSourceOpen K => (x : Source)) =
      nativeTubeCoveredParam K n := funext (regularCoveredParam_apply K n b)
  rw [← he, ← Measure.map_map (regularCoveredParam_measurable K n b) measurable_subtype_coe,
    regularOpenSourceMeasure_map_inclusion K hR, regularCoveredParam_map K hn b hR]

/-- The inherited genuine punctured-source measure is finite. -/
theorem regularOpenSourceMeasure_isFinite (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    IsFiniteMeasure (regularOpenSourceMeasure K R) := by
  let := regularTubeSourceMeasure_isFinite K hR
  constructor
  have he := comap_subtype_coe_apply (nativeTubeSourceOpen K).isOpen.measurableSet
    (regularTubeSourceMeasure K R) (Set.univ : Set (nativeTubeSourceOpen K))
  exact he.trans_lt (measure_lt_top _ _)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
