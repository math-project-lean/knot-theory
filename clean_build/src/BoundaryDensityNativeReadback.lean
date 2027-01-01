import BoundaryDensityNormalized
import I06956ActualMetricProjection

/-! The physical measure theorem expressed in the exact original I06 density
and chart order for every actual boundary chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff BigOperators
namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas BoundaryActualChartSelection
local notation "E3" => BoundaryI01Atlas.E3
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side

def originalBoundaryDensity (i : (A).Chart) (x : E3) : ℝ :=
  ((A).order i : ℝ)⁻¹ * I06956.metricDensity g i x

def originalBoundaryChartMeasure (i : (A).Chart) : Measure E3 :=
  (volume.withDensity (fun x => ENNReal.ofReal (originalBoundaryDensity S hS side i x))).restrict ((A).domain i)

theorem nativeMetricDensity_full (s : Circle) (x : E3) :
    I06956.metricDensity g (.inl s) x = fullDensity (ASDGeometry.endKnot (K := K) side) s x := rfl

theorem nativeMetricDensity_regular (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3) :
    I06956.metricDensity g (.inr p) x = regularDensity (ASDGeometry.endKnot (K := K) side) (n : ℝ) p x := rfl

theorem originalBoundaryChartMeasure_eq_smul (i : (A).Chart) :
    originalBoundaryChartMeasure S hS side i =
      (((A).order i : ℝ≥0∞)⁻¹) •
        ((volume.withDensity (fun x => ENNReal.ofReal (I06956.metricDensity g i x))).restrict ((A).domain i)) := by
  have hp : (0 : ℝ) < (A).order i := by exact_mod_cast (A).order_pos i
  have hn : ((A).order i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ((A).order_pos i))
  have hc : ((A).order i : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hn
  have he : (fun x => ENNReal.ofReal (originalBoundaryDensity S hS side i x)) =
      (((A).order i : ℝ≥0∞)⁻¹) • (fun x => ENNReal.ofReal (I06956.metricDensity g i x)) := by
    funext x
    unfold originalBoundaryDensity
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast]
    rfl
  unfold originalBoundaryChartMeasure
  rw [he,withDensity_smul' _ _ hc,Measure.restrict_smul]

theorem originalBoundaryChartMeasure_full (s : Circle) :
    originalBoundaryChartMeasure S hS side (.inl s) =
      originalBoundaryNormalizedCoverMeasure S hS side s := by
  rw [originalBoundaryChartMeasure_eq_smul]
  rfl

theorem originalBoundaryChartMeasure_regular (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    originalBoundaryChartMeasure S hS side (.inr p) =
      (volume.withDensity (fun x => ENNReal.ofReal
        (regularDensity (ASDGeometry.endKnot (K := K) side) (n : ℝ) p x))).restrict
          (regularChart (ASDGeometry.endKnot (K := K) side) p).target := by
  have h := originalBoundaryChartMeasure_eq_smul S hS side (.inr p)
  have hρ : (fun x => ENNReal.ofReal (I06956.metricDensity g (.inr p) x)) =
      (fun x => ENNReal.ofReal (regularDensity (ASDGeometry.endKnot (K := K) side) (n : ℝ) p x)) := by
    funext x
    exact congrArg ENNReal.ofReal (nativeMetricDensity_regular S hS side p x)
  have hD : (A).domain (.inr p) = (regularChart (ASDGeometry.endKnot (K := K) side) p).target := rfl
  rw [show (A).order (.inr p) = 1 from rfl,Nat.cast_one,inv_one,one_smul] at h
  exact h.trans (by rw [hρ,hD])

theorem originalBoundaryChartMeasure_map (i : (A).Chart) (circle0 : Circle) :
    Measure.map ((A).projection i) (originalBoundaryChartMeasure S hS side i) =
      (physicalBoundaryMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)).restrict
        ((A).projection i '' (A).domain i) := by
  cases i with
  | inl s =>
    rw [originalBoundaryChartMeasure_full]
    exact originalBoundaryNormalizedCoverMeasure_map S hS side s circle0
  | inr p =>
    rw [originalBoundaryChartMeasure_regular]
    have hr := regularProjection_physicalMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ) circle0 p
    rw [regularProjectionPartial_source] at hr
    have hi : regularProjection (ASDGeometry.endKnot (K := K) side) p ''
        (regularChart (ASDGeometry.endKnot (K := K) side) p).target =
          (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).target := by
      have hh := (regularProjectionPartial (ASDGeometry.endKnot (K := K) side) p).toOpenPartialHomeomorph.image_source_eq_target
      change regularProjection _ p '' (regularProjectionPartial _ p).source = _ at hh
      rw [regularProjectionPartial_source] at hh
      exact hh
    rw [← hi] at hr
    exact hr

#print axioms originalBoundaryChartMeasure_map
end P038.BoundaryDensity
