import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalLocalCharts
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlanePhysicalOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD05 PD06 GC11
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "P" => PuncturedSource d.disk

private theorem ct08_actual_transition_from_invertible_parameter
    (T A B : E2 → E2) (p : E2)
    (dA : ContDiffAt ℝ ∞ A p) (pA : 0 < (fderiv ℝ A p).det)
    (dB : DifferentiableAt ℝ B p) (pB : 0 < (fderiv ℝ B p).det)
    (germ : T ∘ A =ᶠ[𝓝 p] B) :
    DifferentiableAt ℝ T (A p) ∧ 0 < (fderiv ℝ T (A p)).det := by
  let D := fderiv ℝ A p
  let E := D.toContinuousLinearEquivOfDetNeZero pA.ne'
  have sA : HasStrictFDerivAt A E.toContinuousLinearMap p := dA.hasStrictFDerivAt (by simp)
  let a := sA.toOpenPartialHomeomorph A
  have s : p ∈ a.source := sA.mem_toOpenPartialHomeomorph_source
  have t : A p ∈ a.target := a.map_source s
  have invD : HasStrictFDerivAt a.symm E.symm.toContinuousLinearMap (A p) := by
    have q := sA.to_localInverse
    rw [sA.localInverse_def] at q
    exact q
  have invC := invD.hasFDerivAt.continuousAt
  have toP : Tendsto a.symm (𝓝 (A p)) (𝓝 p) := by
    have eq : a.symm (A p) = p := a.left_inv s
    change Tendsto a.symm (𝓝 (A p)) (𝓝 (a.symm (A p))) at invC
    rwa [eq] at invC
  have invGerm : T =ᶠ[𝓝 (A p)] B ∘ a.symm := by
    filter_upwards [germ.comp_tendsto toP,a.open_target.mem_nhds t] with z h hz
    change T (A (a.symm z)) = B (a.symm z) at h
    change T z = B (a.symm z)
    simpa only [show A (a.symm z) = z from a.right_inv hz] using h
  have invp : a.symm (A p) = p := a.left_inv s
  have dB' : DifferentiableAt ℝ B (a.symm (A p)) := invp.symm ▸ dB
  have dt := (dB'.comp (A p) invD.hasFDerivAt.differentiableAt).congr_of_eventuallyEq invGerm
  refine ⟨dt,?_⟩
  have h := ((dt.hasFDerivAt.comp p (dA.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq germ.symm).fderiv
  have g := congrArg ContinuousLinearMap.det h.symm
  change LinearMap.det ((fderiv ℝ T (A p)).toLinearMap.comp D.toLinearMap) =
    (fderiv ℝ B p).det at g
  rw [LinearMap.det_comp] at g
  exact pos_of_mul_pos_left (g.symm ▸ pB) pA.le

/-- The actual chart overlap at the fixed strict original seed is positive.
The source chart is the literal affine normalized cube reading; the final
chart is the same physical positive Σ chart. Their intermediate ordinary
inverse is an actual germ of the common native polar parametrization. -/
theorem ct08_actual_original_physical_positive_transition
    (P0 : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := originalSigmaIsManifold x d G P0
    letI := originalSigmaHausdorff x d G
    ∀ (O : SmoothOrientation (n:=2) Y),
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G P0 q w) →
      ∀ (r : ℝ), 0 < r →
      ∀ (e : OpenPartialHomeomorph P E2) (c : OpenPartialHomeomorph P Y),
      let p := ct08ParamCorePoint x d
      let U := ct08OriginalPlaneInterior x d
      let f := actual_CT08_whole_original_source_to_Sigma x d G
      let q := f p
      let F := c.trans (surfacePointChart O q)
      U ⊆ e.source → U ⊆ c.source →
      EqOn e (sourceChartScale p r) U → EqOn c f U →
      DifferentiableAt ℝ (actualRelativeChartOverlap e F) (e p) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e F) (e p)).det := by
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G P0
  letI := originalSigmaHausdorff x d G
  intro O orient r hr e c
  let p := ct08ParamCorePoint x d
  let U := ct08OriginalPlaneInterior x d
  let f := actual_CT08_whole_original_source_to_Sigma x d G
  let q := f p
  let φ := surfacePointChart O q
  let F := c.trans φ
  change U ⊆ e.source → U ⊆ c.source →
    EqOn e (sourceChartScale p r) U → EqOn c f U →
    DifferentiableAt ℝ (actualRelativeChartOverlap e F) (e p) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e F) (e p)).det
  intro es cs ea cf
  have pIn : p ∈ U := (ct08_original_plane_interior_iff x d p).mpr
    (ct08_incoming_polar_is_original_interior x d (ct08ActualIncomingPolarSeed x d))
  have Uopen : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  let z := ct08PolarPlaneCenter x d
  let K := ct08ActualOriginalPlaneParam x d
  let A := (sourceChartScale p r) ∘ K
  let B := φ ∘ f ∘ K
  let T := actualRelativeChartOverlap e F
  have kp : K z = p := ct08_actual_original_plane_param_value x d
  have Az : A z = e p := by
    change sourceChartScale p r (K z) = e p
    rw [kp,ea pIn]
  have S := ct08_actual_original_scaled_plane_param_ambient_det x d r hr
  have k := ct08_actual_original_plane_param_sigma_positive x d G P0 O orient
  have H := ct08_param_positive_in_physical_point_chart O (f ∘ K) z k.1 k.2
  change DifferentiableAt ℝ (surfacePointChart O (f (K z)) ∘ (f ∘ K)) z ∧
    0 < (fderiv ℝ (surfacePointChart O (f (K z)) ∘ (f ∘ K)) z).det at H
  rw [kp] at H
  have hb : DifferentiableAt ℝ B z ∧ 0 < (fderiv ℝ B z).det := H
  have Ku : K z ∈ U := kp.symm ▸ pIn
  have Kc : ContinuousAt K z := (ct08_actual_original_plane_param_smooth x d).continuousAt
  have germ : T ∘ A =ᶠ[𝓝 z] B := by
    filter_upwards [Kc.preimage_mem_nhds (Uopen.mem_nhds Ku)] with u hu
    change K u ∈ U at hu
    change φ (c (e.symm (sourceChartScale p r (K u)))) = φ (f (K u))
    rw [←ea hu,e.left_inv (es hu),cf hu]
  have out := ct08_actual_transition_from_invertible_parameter T A B z S.1 S.2 hb.1 hb.2 germ
  rwa [Az] at out

#print axioms ct08_actual_original_physical_positive_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
