import BoundaryDensityNativeReadback

/-! Integral readback for the exact original normalized boundary chart
measure, including all full sheets and the null physical knot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory Filter Manifold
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
local notation "Y" => ASDGeometry.endKnot (K := K) side

theorem originalBoundaryDensity_nonneg (i : (A).Chart) (x : E3) :
    0 ≤ originalBoundaryDensity S hS side i x := by
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Real.sqrt_nonneg _

theorem originalBoundaryDensity_continuousOn (i : (A).Chart) :
    ContinuousOn (originalBoundaryDensity S hS side i) ((A).domain i) := by
  apply ContinuousOn.mul continuousOn_const
  cases i with
  | inl c => exact (fullDensity_continuousOn Y c).mono (fun x hx => (nativeDomain_subset S hS side c hx).1)
  | inr p => exact regularDensity_continuousOn Y (n : ℝ) p

theorem originalBoundaryProjection_aemeasurable (i : (A).Chart) :
    AEMeasurable ((A).projection i) (originalBoundaryChartMeasure S hS side i) :=
  ((A).projection_continuous i).aemeasurable ((A).domain_open i).measurableSet

theorem originalBoundaryChart_ae_complement (i : (A).Chart) (circle0 : Circle) :
    ∀ᵐ x ∂originalBoundaryChartMeasure S hS side i, (A).projection i x ∈ complementOpen Y := by
  have h : ∀ᵐ p ∂physicalBoundaryMeasure Y (n : ℝ), p ∈ complementOpen Y := by
    apply ae_iff.mpr
    exact physicalBoundaryMeasure_knot Y (n : ℝ)
  have hh := ae_restrict_of_ae (s := (A).projection i '' (A).domain i) h
  rw [← originalBoundaryChartMeasure_map S hS side i circle0] at hh
  exact (ae_map_iff (originalBoundaryProjection_aemeasurable S hS side i)
    (complementOpen Y).isOpen.measurableSet).mp hh

theorem originalBoundaryChartIntegral (i : (A).Chart) (f : E3 → ℝ) :
    (∫ x, f x ∂originalBoundaryChartMeasure S hS side i) =
      ∫ x in (A).domain i, originalBoundaryDensity S hS side i x * f x := by
  have hd : AEMeasurable (originalBoundaryDensity S hS side i) (volume.restrict ((A).domain i)) :=
    (originalBoundaryDensity_continuousOn S hS side i).aemeasurable ((A).domain_open i).measurableSet
  have hm := hd.ennreal_ofReal
  have ht : ∀ᵐ x ∂volume.restrict ((A).domain i),
      ENNReal.ofReal (originalBoundaryDensity S hS side i x) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm ht f ((A).domain_open i).measurableSet
  change (∫ x in (A).domain i, f x ∂volume.withDensity (fun x => ENNReal.ofReal (originalBoundaryDensity S hS side i x))) = _
  rw [h]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (originalBoundaryDensity S hS side i x)).toReal * f x =
      originalBoundaryDensity S hS side i x * f x
    rw [ENNReal.toReal_ofReal (originalBoundaryDensity_nonneg S hS side i x)]

theorem originalBoundaryIntegral_map (i : (A).Chart) (circle0 : Circle)
    (f : S3 → ℝ) (hf : Measurable f) :
    (∫ p in (A).projection i '' (A).domain i, f p ∂physicalBoundaryMeasure Y (n : ℝ)) =
      ∫ x in (A).domain i, originalBoundaryDensity S hS side i x * f ((A).projection i x) := by
  rw [← originalBoundaryChartMeasure_map S hS side i circle0]
  rw [integral_map (originalBoundaryProjection_aemeasurable S hS side i) hf.aestronglyMeasurable]
  exact originalBoundaryChartIntegral S hS side i _

#print axioms originalBoundaryIntegral_map
end P038.BoundaryDensity
