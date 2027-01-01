import P015OutgoingProjectionCalibration
import P015OutgoingBoundaryNormalFormula
import P015OutgoingBoundaryPhysicalDerivative
import P015OutgoingBoundarySignAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (physicalFourVolume)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapTubeProjectionOrientation
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open GG41Product GG41ProductMeasure GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The actual original boundary parameter lies on the literal unit sphere. -/
theorem outgoingBoundaryPhysicalParameter_norm
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord) :
    ‖outgoingBoundaryPhysicalParameter x d n hn i u‖=1 := by
  have hb := ((actualBoundaryPartialChart x d n hn i.val).symm u).property
  have he := congrArg (fun T : Set (CapFilledCarrier x d n) =>
    outgoingBoundaryParameter x d n hn i u∈T)
    (GG40OriginalCollar.gc01ActualBoundary_eq_originalProjectedBoundary x d n hn)
  exact he.mp hb

/-- Exact original GC01 boundary calibration versus the actual outward-first
physical sphere frame. The minus sign is forced by the inward native normal. -/
theorem outgoingFixedBoundary_physical_calibration
    (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord)
    (hu : u∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hreg : outgoingBoundaryParameter x d n hn i u∈range (capCoverInclusion x d n)) :
    outgoingBoundaryOrientation x d n hn i.val u *
      physicalFourVolume (Fin.cons (outgoingBoundaryPhysicalParameter x d n hn i u)
        (fun j : Fin 3 => fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i) u
          ((Pi.basisFun ℝ (Fin 3)) j))) < 0 := by
  let c := capFilledChartAt x d n hn i.val.val
  let f := outgoingPhysicalChartInverse x d n hn i.val.val
  let z := actualBoundaryModelInsert u
  let L := mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) f z
  let q := outgoingBoundaryPhysicalParameter x d n hn i u
  have hu' : u∈(actualBoundaryPartialChart x d n hn i.val).target := by
    simpa only [outgoingFixedBoundaryChart,outgoingBoundaryChart_target] using hu
  have hi : (modelWithCornersEuclideanHalfSpace 4).symm (tangentialInsertCLM4 u)=z :=
    (modelWithCornersEuclideanHalfSpace 4).left_inv z
  have ht : z∈c.target := by
    have h := (actualBoundaryPartialChart_target_insert x d n hn i.val u hu').2
    change (modelWithCornersEuclideanHalfSpace 4).symm (tangentialInsertCLM4 u)∈c.target at h
    rwa [hi] at h
  have hr : c.symm z∈range (capCoverInclusion x d n) := by
    rw [←outgoingBoundaryParameter_capChart_inverse x d n hn i u hu]
    exact hreg
  have hval : f z=q := (congrArg (capAmbientProjection x d n)
    (outgoingBoundaryParameter_capChart_inverse x d n hn i u hu)).symm
  have hq := outgoingBoundaryPhysicalParameter_norm x d n hn i u
  have hnorm : ‖f z‖=1 := hval.symm ▸ hq
  have hzero : z.val.ofLp 0=0 := tangentialInsert4_zero u
  have hball : ∀ a, ‖f a‖≤1 := by
    intro a
    change ‖(capBranchedProjection x d n (c.symm a)).val‖≤1
    have h := (capBranchedProjection x d n (c.symm a)).property
    change dist (capBranchedProjection x d n (c.symm a)).val 0≤1 at h
    simpa only [dist_zero_right] using h
  have hf := (outgoingPhysicalChartInverse_smoothAt x d n hn i.val.val z ht hr).mdifferentiableAt (by simp)
  have hcal := outgoingPhysicalChartInverse_calibrated_positive x d n hn i.val.val z ht hr
  change 0 < outgoingBoundaryOrientation x d n hn i.val u * L.toLinearMap.det at hcal
  have hdet : L.toLinearMap.det≠0 := by
    intro he
    rw [he,mul_zero] at hcal
    exact lt_irrefl _ hcal
  have hsur : Surjective L := (LinearMap.equivOfDetNeZero L.toLinearMap hdet).surjective
  have hp := originalBallParameter_normal_positive f z hzero hnorm hball hf hsur
  have hformula := originalBallParameter_normal_formula f z hzero hnorm hball hf
  let ell := (-2 : ℝ)*inner ℝ q (L normalUnit4)
  have hell : 0<ell := by
    change 0<(-2 : ℝ)*inner ℝ (f z) (L normalUnit4) at hp
    rwa [hval] at hp
  have hclock : ∀ v : E4, (-2 : ℝ)*inner ℝ q (L v)=v.ofLp 0*ell := by
    intro v
    have h := hformula v
    change (-2 : ℝ)*inner ℝ (f z) (L v)=v.ofLp 0*((-2 : ℝ)*inner ℝ (f z) (L normalUnit4)) at h
    rwa [hval] at h
  have hsign := outgoingBoundary_calibration_negative L q hq ell
    (outgoingBoundaryOrientation x d n hn i.val u) hell hclock hcal
  have hD := outgoingBoundaryPhysicalParameter_derivative x d n hn i u hu hreg
  change fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i) u = L.comp tangentialInsertCLM4 at hD
  rw [hD]
  exact hsign

#print axioms outgoingFixedBoundary_physical_calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
