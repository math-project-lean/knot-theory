import KnotHolonomy.ProofExecution20261021.Task0304OrdinaryImmersionPhysicalChart
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualOriginalFH1Connector
import KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse
import KnotHolonomy.ProofExecution20261021.Task0304CapOpenEmbeddingApplication
import KnotHolonomy.ProofExecution20261021.Task0304AnnulusPhysicalControlledChart
import KnotHolonomy.ProofExecution20261021.Task0304AnnulusSeamTransition
import KnotHolonomy.ProofExecution20261021.Task0304PositiveScalarNormalRechart
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import KnotHolonomy.Geometry.SurfaceOuterCollar
import KnotHolonomy.ProofExecution20261021.Task0304AnnulusLiteralRealCoordinate
import KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCoverOrdinaryManifold
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalAtlasImmersion
import KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPhysicalPlaneChart
import KnotHolonomy.Geometry.SurfaceLocalGeometry
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedCutLevelRegularity
import KnotHolonomy.ProofExecution20261021.Task0304ControlledSeamFamily
import KnotHolonomy.ProofExecution20261021.Task0304CircleFamilyCoherence
import KnotHolonomy.ProofExecution20261021.Task0304FiveFamilyNonedgeDisjointness
import KnotHolonomy.ProofExecution20261021.Task0304CapFamilyCoherence
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option Elab.async false



set_option maxHeartbeats 200000

/-!
Actual oriented-cover assembly for the same physical ONEJOINT surface.

This source assembles the actual five chart families on ONE physical packet
and retains the original geometric and H1 maps.  No positive-atlas assumption
is added to the original problem.  Completion requires the strict full-type
and current-declaration kernel audit.
-/

noncomputable section

open Set Function Filter _root_.Manifold _root_.IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceRelativeMorse SurfaceOuterCollar SurfaceNativeDiskRecognition SurfaceRegularSublevelAtlas
open KnotHolonomy.ProofExecution20261021.Task0304AnnulusLiteralRealCoordinate
open KnotHolonomy.ProofExecution20261021.Task0304NativeCircleChartClockFactor
open KnotHolonomy.ProofExecution20261021.Task0304CircleFamilyCoherence
open KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential
open scoped Manifold ContDiff _root_.Topology
open KnotHolonomy.Geometry.SurfaceLocalGeometry

universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly



private theorem sign_square {c : ℝ} (hc : c = 1 ∨ c = -1) : c * c = 1 := by
  rcases hc with rfl | rfl <;> norm_num



private theorem sign_product {c d : ℝ}
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    c * d = 1 ∨ c * d = -1 := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num



private theorem slice_common_phase {epsilonF epsilonS : ℝ}
    (hF : epsilonF = 1 ∨ epsilonF = -1)
    (hS : epsilonS = 1 ∨ epsilonS = -1) :
    let b := -epsilonF * epsilonS
    (b = 1 ∨ b = -1) ∧ b * epsilonS = -epsilonF := by
  rcases hF with rfl | rfl <;> rcases hS with rfl | rfl <;> norm_num

/- Reflection of the actual angular coordinate, leaving real time unchanged. -/


private def angleCLM (c : ℝ) : Plane →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (c • normalVector) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight tangentVector



@[simp] private theorem angleCLM_zero (c : ℝ) (x : Plane) :
    angleCLM c x 0 = c * x 0 := by
  simp [angleCLM, normalVector, tangentVector, mul_comm]



@[simp] private theorem angleCLM_one (c : ℝ) (x : Plane) :
    angleCLM c x 1 = x 1 := by
  simp [angleCLM, normalVector, tangentVector]



private theorem angleCLM_involutive (c : ℝ) (hc : c = 1 ∨ c = -1) :
    Function.Involutive (angleCLM c) := by
  intro x
  ext j
  fin_cases j
  · change angleCLM c (angleCLM c x) 0 = x 0
    simp only [angleCLM_zero]
    rw [← mul_assoc, sign_square hc, one_mul]
  · change angleCLM c (angleCLM c x) 1 = x 1
    simp only [angleCLM_one]



private def angleEquiv (c : ℝ) (hc : c = 1 ∨ c = -1) : Plane ≃L[ℝ] Plane where
  toLinearEquiv :=
    { toLinearMap := (angleCLM c).toLinearMap
      invFun := angleCLM c
      left_inv := angleCLM_involutive c hc
      right_inv := angleCLM_involutive c hc }
  continuous_toFun := (angleCLM c).continuous
  continuous_invFun := (angleCLM c).continuous



@[simp] private theorem angleEquiv_apply (c : ℝ) (hc : c = 1 ∨ c = -1)
    (x : Plane) : angleEquiv c hc x = angleCLM c x := rfl



@[simp] private theorem angleEquiv_symm_apply (c : ℝ) (hc : c = 1 ∨ c = -1)
    (x : Plane) : (angleEquiv c hc).symm x = angleCLM c x := rfl



private theorem angleCLM_det (c : ℝ) :
    LinearMap.det (angleCLM c).toLinearMap = c := by
  rw [det_eq_coordinate_formula]
  simp [normalVector, tangentVector]



private theorem angleCLM_contDiff (c : ℝ) :
    ContDiff ℝ ∞ (angleCLM c) :=
  ContinuousLinearMap.contDiff (angleCLM c)



private theorem angleCLM_hasFDerivAt (c : ℝ) (x : Plane) :
    HasFDerivAt (angleCLM c) (angleCLM c) x :=
  (angleCLM c).hasFDerivAt

/- Both capS and GS use this SAME postcomposition, not a new positive native chart. -/


private def angleChart {X : Type u} [TopologicalSpace X]
    (c : ℝ) (hc : c = 1 ∨ c = -1) (e : OpenPartialHomeomorph X Plane) :
    OpenPartialHomeomorph X Plane :=
  e.transHomeomorph (angleEquiv c hc).toHomeomorph



@[simp] private theorem angleChart_apply {X : Type u} [TopologicalSpace X]
    (c : ℝ) (hc : c = 1 ∨ c = -1) (e : OpenPartialHomeomorph X Plane) (p : X) :
    angleChart c hc e p = angleCLM c (e p) := rfl



@[simp] private theorem angleChart_symm_apply {X : Type u} [TopologicalSpace X]
    (c : ℝ) (hc : c = 1 ∨ c = -1) (e : OpenPartialHomeomorph X Plane) (y : Plane) :
    (angleChart c hc e).symm y = e.symm (angleCLM c y) := rfl



@[simp] private theorem angleChart_source {X : Type u} [TopologicalSpace X]
    (c : ℝ) (hc : c = 1 ∨ c = -1) (e : OpenPartialHomeomorph X Plane) :
    (angleChart c hc e).source = e.source := rfl



private theorem angleChart_target {X : Type u} [TopologicalSpace X]
    (c : ℝ) (hc : c = 1 ∨ c = -1) (e : OpenPartialHomeomorph X Plane) :
    (angleChart c hc e).target = (angleCLM c) ⁻¹' e.target := rfl



private theorem angle_conjugation_det (c : ℝ) (L : Plane →L[ℝ] Plane) :
    LinearMap.det ((((angleCLM c).comp L).comp (angleCLM c)).toLinearMap) =
      c * LinearMap.det L.toLinearMap * c := by
  change LinearMap.det
      (((angleCLM c).toLinearMap.comp L.toLinearMap).comp (angleCLM c).toLinearMap) = _
  rw [LinearMap.det_comp, LinearMap.det_comp, angleCLM_det]



private theorem angle_conjugation_positive (c : ℝ) (hc : c = 1 ∨ c = -1)
    (L : Plane →L[ℝ] Plane) (hL : 0 < LinearMap.det L.toLinearMap) :
    0 < LinearMap.det ((((angleCLM c).comp L).comp (angleCLM c)).toLinearMap) := by
  rw [angle_conjugation_det]
  rcases hc with rfl | rfl <;> simpa using hL



private theorem positive_inverse_determinant
    (L M : Plane →L[ℝ] Plane)
    (hML : M.comp L = ContinuousLinearMap.id ℝ Plane)
    (hL : 0 < LinearMap.det L.toLinearMap) :
    0 < LinearMap.det M.toLinearMap := by
  have hprod : LinearMap.det M.toLinearMap * LinearMap.det L.toLinearMap = 1 := by
    have h := congrArg (fun N : Plane →L[ℝ] Plane => LinearMap.det N.toLinearMap) hML
    change LinearMap.det (M.toLinearMap.comp L.toLinearMap) =
      LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane) at h
    simpa only [LinearMap.det_comp, LinearMap.det_id] using h
  apply (mul_pos_iff_of_pos_right hL).mp
  rw [hprod]
  norm_num

/- Reselect a maximal chart while preserving its actual target and total physical inverse.
This uses X=the same Sigma; it does not identify arbitrary forward junk. -/


private theorem maximal_reselect_same_physical_chart
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{u} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hgood : ∀ q ∈ raw.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (raw.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (raw.symm z).down.val) q))
    (p : ULift.{u} ↥K) (hp : p ∈ raw.source) :
    ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      chi.target = raw.target ∧
      (∀ y : Plane, chi.symm y = raw.symm y) ∧
      p ∈ chi.source ∧ chi p = raw p ∧
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) := by
  let g : ULift.{u} ↥K → EuclideanSpace ℝ (Fin 4) := fun x => x.down.val
  have hmem : ∀ x : ULift.{u} ↥K, g x ∈ K := fun x => x.down.property
  have hopen : _root_.Topology.IsOpenEmbedding
      (fun x : ULift.{u} ↥K => (⟨g x, hmem x⟩ : ↥K)) := by
    change _root_.Topology.IsOpenEmbedding (ULift.down : ULift.{u} ↥K → ↥K)
    exact (Homeomorph.ulift : ULift.{u} ↥K ≃ₜ ↥K).isOpenEmbedding
  obtain ⟨chi, htarget, hinv, hpoint, hmax⟩ :=
    Task0304ControlledPhysicalChartSmoothTransport.given_parameter_chart_on_same_physical_sigma_maximal
      (ULift.{u} ↥K) K hAtlas g hmem hopen raw hgood p
  have hpoint_eq (x : ULift.{u} ↥K) :
      (ULift.up (⟨g x, hmem x⟩ : ↥K) : ULift.{u} ↥K) = x := by
    cases x
    rfl
  have hp' : p ∈ chi.source ∧ chi p = raw p := by
    simpa only [hpoint_eq] using hpoint p hp
  refine ⟨chi, htarget, ?_, hp'.1, hp'.2, hmax⟩
  intro y
  apply ULift.down_injective
  apply Subtype.val_injective
  exact hinv y



private theorem maximal_transition_differentiable
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (e f : OpenPartialHomeomorph X Plane)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hpe : p ∈ e.source) (hpf : p ∈ f.source) :
    DifferentiableAt ℝ (fun y : Plane => f (e.symm y)) (e p) := by
  have he' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm (e p) :=
    _root_.contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hpe)
  have hf' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f (e.symm (e p)) := by
    simpa only [e.left_inv hpe] using
      (_root_.contMDiffAt_of_mem_maximalAtlas hf hpf)
  exact (hf'.comp (e p) he').contDiffAt.differentiableAt (by simp)

/- Ordered reverse overlap uses the actual local inverse differential. -/


private theorem positive_ordered_overlap_reverse
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (e f : OpenPartialHomeomorph X Plane)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hpe : p ∈ e.source) (hpf : p ∈ f.source)
    (hpos : 0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => f (e.symm y)) (e p)).toLinearMap) :
    0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => e (f.symm y)) (f p)).toLinearMap := by
  let T := e.symm.trans f
  have hy : e p ∈ T.source := by
    refine ⟨e.map_source hpe, ?_⟩
    change e.symm (e p) ∈ f.source
    simpa only [e.left_inv hpe] using hpf
  have hvalue : T (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hpe]
  have hforward : DifferentiableAt ℝ T (e p) :=
    maximal_transition_differentiable e f he hf p hpe hpf
  have hreverse : DifferentiableAt ℝ T.symm (f p) :=
    maximal_transition_differentiable f e hf he p hpf hpe
  have hreverse' : DifferentiableAt ℝ T.symm (T (e p)) := by
    simpa only [hvalue] using hreverse
  have hcomp := hreverse'.hasFDerivAt.comp (e p) hforward.hasFDerivAt
  have hid : (fun y : Plane => T.symm (T y)) =ᶠ[𝓝 (e p)] (fun y => y) := by
    filter_upwards [T.open_source.mem_nhds hy] with y hy'
    exact T.left_inv hy'
  have hinverse : (fderiv ℝ T.symm (f p)).comp (fderiv ℝ T (e p)) =
      ContinuousLinearMap.id ℝ Plane := by
    rw [← hvalue, ← hcomp.fderiv]
    simpa only [Function.comp_def, fderiv_fun_id] using (hid.fderiv_eq (𝕜 := ℝ))
  exact positive_inverse_determinant
    (fderiv ℝ T (e p)) (fderiv ℝ T.symm (f p)) hinverse hpos

/- Reuse the proved intrinsic cut regularity and discard only its auxiliary
existential strip. The physical ONEJOINT strip D/DF is never replaced. -/


private theorem actual_retained_cut_regular
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (a : ℝ) (ha : 0 < a)
    (haw : a < collarWidth
      (initialRelativeFunction (S := S.core.carrier)) (core_boundary_conditions S.core)) :
    ∀ p : S.core.carrier,
      initialRelativeFunction (S := S.core.carrier) p = 1 - a →
        ¬IsCritical (initialRelativeFunction (S := S.core.carrier)) p := by
  obtain ⟨eta, heta, hetaa, hetaeps, D, hDcurve, hDvalue, hDcut, hregular⟩ :=
    Task0304OriginalSurfaceRetainedCutLevelRegularity.original_surface_retained_cut_level_regularity
      S e a ha haw
  exact hregular



private theorem angleChart_maximal
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (c : ℝ) (hc : c = 1 ∨ c = -1) (e : OpenPartialHomeomorph X Plane)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X) :
    angleChart c hc e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X := by
  have hforward : ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (angleChart c hc e) (angleChart c hc e).source := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun p => angleCLM c (e p)) e.source
    exact (angleCLM_contDiff c).contMDiff.comp_contMDiffOn
      (_root_.contMDiffOn_of_mem_maximalAtlas he)
  have hinverse : ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (angleChart c hc e).symm (angleChart c hc e).target := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (fun y => e.symm (angleCLM c y)) ((angleCLM c) ⁻¹' e.target)
    exact (_root_.contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (angleCLM_contDiff c).contMDiff.contMDiffOn (fun _ hy => hy)
  exact (angleChart c hc e).mem_maximalAtlas_of_contMDiffOn hforward hinverse



private theorem angleCLM_comp (a b : ℝ) :
    (angleCLM a).comp (angleCLM b) = angleCLM (a * b) := by
  ext x j
  fin_cases j <;> simp [mul_assoc]



private theorem angleCLM_eq_familyReflection (c : ℝ) (x : Plane) :
    angleCLM c x = familyReflection c x := by
  ext j
  fin_cases j <;> simp [familyReflection, normalVector, tangentVector]



private theorem same_angle_ordered_overlap_positive
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (c : ℝ) (hc : c = 1 ∨ c = -1)
    (e f : OpenPartialHomeomorph X Plane)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hpe : p ∈ e.source) (hpf : p ∈ f.source)
    (hpos : 0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => f (e.symm y)) (e p)).toLinearMap) :
    0 < LinearMap.det
      (fderiv ℝ (fun y : Plane =>
        angleChart c hc f ((angleChart c hc e).symm y)) (angleChart c hc e p)).toLinearMap := by
  let T : Plane → Plane := fun y => f (e.symm y)
  let L : Plane →L[ℝ] Plane := fderiv ℝ T (e p)
  let y0 : Plane := angleCLM c (e p)
  have hT : DifferentiableAt ℝ T (e p) :=
    maximal_transition_differentiable e f he hf p hpe hpf
  have hinner : HasFDerivAt (fun y : Plane => T (angleCLM c y))
      (L.comp (angleCLM c)) y0 := by
    have hbase : angleCLM c y0 = e p := angleCLM_involutive c hc (e p)
    have hTbase : HasFDerivAt T L (angleCLM c y0) := by
      rw [hbase]
      exact hT.hasFDerivAt
    exact hTbase.comp y0 (angleCLM_hasFDerivAt c y0)
  have houter := (angleCLM_hasFDerivAt c (T (angleCLM c y0))).comp y0 hinner
  have hderiv : fderiv ℝ (fun y : Plane => angleCLM c (T (angleCLM c y))) y0 =
      ((angleCLM c).comp L).comp (angleCLM c) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_assoc] using houter.fderiv
  change 0 < LinearMap.det
    (fderiv ℝ (fun y : Plane => angleCLM c (T (angleCLM c y))) y0).toLinearMap
  rw [hderiv]
  exact angle_conjugation_positive c hc L hpos

/- Exact selected-circle certificate, including its actual restricted target. -/


private def CircleMember
    (T : TopologicalSpace.Opens ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, J p ∈ K)
    (c : ℝ) (chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane) : Prop :=
  ∃ (base : Circle × ↥T) (delta phase : ℝ)
    (raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane),
    0 < delta ∧ (phase = 1 ∨ phase = -1) ∧
    (∀ theta : ℝ, |theta| < delta →
      base.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) base.1).source ∧
        0 < phase * deriv (nativeCircleChartClock base.1) theta) ∧
    raw.target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).target ∧
    (∀ x : Plane, x ∈ raw.target →
      (raw.symm x).down.val = J (familyNativeParameter T base x)) ∧
    raw ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) ∧
    let U : Set (ULift.{u} ↥K) :=
      (fun p : Circle × ↥T => (ULift.up (⟨J p, hmem p⟩ : ↥K) : ULift.{u} ↥K)) ''
        (((fun theta : ℝ => base.1 * Circle.exp theta) '' Ioo (-delta) delta) ×ˢ univ)
    chi.source = raw.source ∩ U ∧
    chi.target = familyReflection (c * phase) ⁻¹' (raw.target ∩ raw.symm ⁻¹' U) ∧
    (∀ x : Plane, x ∈ chi.target →
      chi.symm x = raw.symm (familyReflection (c * phase) x)) ∧
    chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K)



private theorem circleMember_maximal
    (T : TopologicalSpace.Opens ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, J p ∈ K) (c : ℝ)
    (chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hchi : CircleMember T K J hmem c chi) :
    chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) := by
  rcases hchi with ⟨base, delta, phase, raw, hd, hp, hclock, ht, hi, _hrm, hs, hct, hci, hm⟩
  exact hm



private theorem circleMember_ordered_positive
    (T : TopologicalSpace.Opens ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4)) (hJ : Injective J)
    (hmem : ∀ p : Circle × ↥T, J p ∈ K) (c : ℝ) (hc : c = 1 ∨ c = -1)
    (chi0 chi1 : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hchi0 : CircleMember T K J hmem c chi0)
    (hchi1 : CircleMember T K J hmem c chi1)
    (p : ULift.{u} ↥K) (hp0 : p ∈ chi0.source) (hp1 : p ∈ chi1.source) :
    0 < LinearMap.det
      (fderiv ℝ (fun x : Plane => chi1 (chi0.symm x)) (chi0 p)).toLinearMap := by
  rcases hchi0 with ⟨base0, delta0, phase0, raw0, hd0, hph0, hclock0,
    hrt0, hri0, _hrm0, hs0, ht0, hi0, hm0⟩
  rcases hchi1 with ⟨base1, delta1, phase1, raw1, hd1, hph1, hclock1,
    hrt1, hri1, _hrm1, hs1, ht1, hi1, hm1⟩
  let base : Fin 2 → Circle × ↥T := ![base0, base1]
  let delta : Fin 2 → ℝ := ![delta0, delta1]
  let phase : Fin 2 → ℝ := ![phase0, phase1]
  let raw : Fin 2 → OpenPartialHomeomorph (ULift.{u} ↥K) Plane := ![raw0, raw1]
  let chosen : Fin 2 → OpenPartialHomeomorph (ULift.{u} ↥K) Plane := ![chi0, chi1]
  have h := Task0304CircleFamilyCoherence.actual_same_circle_family_ordered_transition_positive
    T K J hJ hmem base delta phase
    (by intro i; fin_cases i; exact hd0; exact hd1)
    (by intro i; fin_cases i; exact hph0; exact hph1) c hc
    (by intro i; fin_cases i; exact hclock0; exact hclock1)
    raw chosen
    (by intro i; fin_cases i; exact hrt0; exact hrt1)
    (by intro i; fin_cases i; exact hri0; exact hri1)
    (by intro i; fin_cases i; exact hs0; exact hs1)
    (by
      intro i x hx
      fin_cases i
      · change x ∈ chi0.target at hx
        change familyReflection (c * phase0) x ∈ raw0.target
        rw [ht0] at hx
        exact hx.1
      · change x ∈ chi1.target at hx
        change familyReflection (c * phase1) x ∈ raw1.target
        rw [ht1] at hx
        exact hx.1)
    (by intro i; fin_cases i; exact hi0; exact hi1)
    (by intro i; fin_cases i; exact hm0; exact hm1)
    p hp0 hp1
  simpa [chosen] using h



private theorem circleMember_source_in_range
    (T : TopologicalSpace.Opens ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, J p ∈ K) (c : ℝ)
    (chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hchi : CircleMember T K J hmem c chi) :
    ∀ p ∈ chi.source, p.down.val ∈ range J := by
  rcases hchi with ⟨base, delta, phase, raw, hd, hph, hclock, hrt, hri, _hrm, hs, ht, hi, hm⟩
  intro p hp
  have hpraw : p ∈ raw.source := by
    rw [hs] at hp
    exact hp.1
  refine ⟨familyNativeParameter T base (raw p), ?_⟩
  have hval := hri (raw p) (raw.map_source hpraw)
  simpa only [raw.left_inv hpraw] using hval.symm

/- Raw original-positive cap data; reflected capS is kept separate. -/


private def CapMember (S : CompactOrientedSurface.{v})
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (cap : OpenPartialHomeomorph (ULift.{u} ↥K) Plane) : Prop :=
  ∃ (param : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane),
    E ∈ S.core.orientation.charts ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ param.symm param.target ∧
    (∀ p ∈ param.source, p.val ∈ E.source) ∧
    (∀ y ∈ param.target, 0 < LinearMap.det (fderiv ℝ
      (fun z : Plane => E.extend boundaryModel (param.symm z).val) y).toLinearMap) ∧
    (∀ p ∈ param.source, initialRelativeFunction (S := S.core.carrier) p.val < 1 - a) ∧
    cap.target = param.target ∧
    (∀ y ∈ cap.target, (cap.symm y).down.val = i (param.symm y).val) ∧
    (∀ y ∈ cap.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (cap.symm z).down.val) y ∧
        Injective (fderiv ℝ (fun z : Plane => (cap.symm z).down.val) y)) ∧
    cap ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K)



private theorem capMember_ordered_positive
    (S : CompactOrientedSurface.{v}) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{u} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4)) (hi : Injective i) (a : ℝ)
    (cap0 cap1 : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hc0 : CapMember S K i a cap0) (hc1 : CapMember S K i a cap1)
    (p : ULift.{u} ↥K) (hp0 : p ∈ cap0.source) (hp1 : p ∈ cap1.source) :
    0 < LinearMap.det
      (fderiv ℝ (fun x : Plane => cap1 (cap0.symm x)) (cap0 p)).toLinearMap := by
  rcases hc0 with ⟨param0, E0, hE0, hs0, hcontain0, hC0, hstrict0,
    ht0, hi0, hg0, hm0⟩
  rcases hc1 with ⟨param1, E1, hE1, hs1, hcontain1, hC1, hstrict1,
    ht1, hi1, hg1, hm1⟩
  have h := Task0304CapFamilyCoherence.actual_positive_cap_chart_family_coherence
    S K hAtlas i hi param0 param1 E0 E1 hE0 hE1 hcontain0 hcontain1 hC0 hC1
    cap0 cap1 ht0 ht1 hi0 hi1 hg0 hg1
  have hpT : cap0 p ∈ (cap0.symm.trans cap1).source := by
    refine ⟨cap0.map_source hp0, ?_⟩
    change cap0.symm (cap0 p) ∈ cap1.source
    simpa only [cap0.left_inv hp0] using hp1
  exact (h.2.2 (cap0 p) hpT).2.1



private theorem capMember_source_in_strict_cap
    (S : CompactOrientedSurface.{v}) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (cap : OpenPartialHomeomorph (ULift.{u} ↥K) Plane) (hc : CapMember S K i a cap) :
    ∀ p ∈ cap.source, p.down.val ∈ i ''
      {x : S.core.carrier | initialRelativeFunction (S := S.core.carrier) x < 1 - a} := by
  rcases hc with ⟨param, E, hE, hs, hcontain, hC, hstrict, ht, hinv, hg, hm⟩
  intro p hp
  have hy : cap p ∈ cap.target := cap.map_source hp
  have hyparam : cap p ∈ param.target := by rwa [← ht]
  refine ⟨(param.symm (cap p)).val, hstrict _ (param.map_target hyparam), ?_⟩
  have hval := hinv (cap p) hy
  simpa only [cap.left_inv hp] using hval.symm



private theorem familyReflection_comp (a b : ℝ) (x : Plane) :
    familyReflection a (familyReflection b x) = familyReflection (a * b) x := by
  ext j
  fin_cases j <;> simp [familyReflection, normalVector, tangentVector, mul_assoc]



private theorem circleMember_angleChart
    (T : TopologicalSpace.Opens ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, J p ∈ K) (c : ℝ)
    (chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hchi : CircleMember T K J hmem c chi)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    CircleMember T K J hmem (b * c) (angleChart b hb chi) := by
  rcases hchi with ⟨base, delta, phase, raw, hd, hph, hclock,
    hrt, hri, hrm, hs, ht, hi, hm⟩
  have hcoeff : (c * phase) * b = (b * c) * phase := by ring
  refine ⟨base, delta, phase, raw, hd, hph, hclock, hrt, hri, hrm, ?_, ?_, ?_, ?_⟩
  · simpa only [angleChart_source] using hs
  · rw [angleChart_target, ht]
    ext y
    simp only [Set.mem_preimage]
    rw [angleCLM_eq_familyReflection, familyReflection_comp, hcoeff]
  · intro y hy
    have hy' : angleCLM b y ∈ chi.target := by
      rwa [angleChart_target] at hy
    rw [angleChart_symm_apply, hi _ hy', angleCLM_eq_familyReflection,
      familyReflection_comp, hcoeff]
  · exact angleChart_maximal b hb chi hm



private theorem existing_native_clock_certificate (z0 : Circle) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ phase : ℝ, (phase = 1 ∨ phase = -1) ∧
      ∀ theta : ℝ, |theta| < delta →
        z0 * Circle.exp theta ∈ (extChartAt (𝓡 1) z0).source ∧
          0 < phase * deriv (nativeCircleChartClock z0) theta := by
  obtain ⟨delta, hdelta, phase, hphase, hclock⟩ :=
    Task0304NativeCircleChartClockFactor.actual_native_circle_chart_clock_local_phase z0
  refine ⟨delta, hdelta, phase, hphase, ?_⟩
  intro theta htheta
  refine ⟨(hclock theta htheta).1, ?_⟩
  change 0 < phase * deriv
    (fun t : ℝ => ((extChartAt (𝓡 1) z0) (z0 * Circle.exp t)) 0) theta
  exact (hclock theta htheta).2



private theorem actual_raw_seam_good
    (eta : ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    (G : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) →
      EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p, G p ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun p => (⟨G p, hmem p⟩ : ↥K)))
    (hGsmooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ G)
    (hGimm : ∀ p, Injective
      (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G p))
    (base : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    ∃ raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      raw.target = seam_plane_to_native_model ⁻¹'
        (extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).target ∧
      (∀ y : Plane, (raw.symm y).down.val = G
        ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).symm (seam_plane_to_native_model y))) ∧
      (ULift.up (⟨G base, hmem base⟩ : ↥K) : ULift.{u} ↥K) ∈ raw.source ∧
      (∀ q ∈ raw.target,
        ContDiffAt ℝ ∞ (fun y : Plane => (raw.symm y).down.val) q ∧
          Injective (fderiv ℝ (fun y : Plane => (raw.symm y).down.val) q)) := by
  obtain ⟨raw, ht, hi, hp, hcenter⟩ :=
    Task0304NativeSeamPhysicalPlaneChart.native_seam_physical_plane_chart
      eta K G hmem hopen base
  refine ⟨raw, ht, hi, hp, ?_⟩
  have hfun : (fun y : Plane => (raw.symm y).down.val) =
      (fun y : Plane => G
        ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).symm (seam_plane_to_native_model y))) :=
    funext hi
  intro q hq
  have hq' : seam_plane_to_native_model q ∈
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).target := by
    rwa [ht] at hq
  simpa only [hfun] using
    Task0304NativeSeamPlaneDifferential.native_seam_plane_differential
      eta G hGsmooth hGimm base q hq'



private theorem actual_raw_seam_maximal
    (eta : ℝ) (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)] [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{u} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (G : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) →
      EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p, G p ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding (fun p => (⟨G p, hmem p⟩ : ↥K)))
    (hGsmooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ G)
    (hGimm : ∀ p, Injective
      (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G p))
    (base : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    ∃ raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      raw.target = seam_plane_to_native_model ⁻¹'
        (extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).target ∧
      (∀ y : Plane, (raw.symm y).down.val = G
        ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).symm (seam_plane_to_native_model y))) ∧
      (ULift.up (⟨G base, hmem base⟩ : ↥K) : ULift.{u} ↥K) ∈ raw.source ∧
      raw ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) := by
  obtain ⟨old, htarget, hinverse, hcenter, hgood⟩ :=
    actual_raw_seam_good eta K G hmem hopen hGsmooth hGimm base
  obtain ⟨raw, ht, hi, hp, hforward, hm⟩ :=
    maximal_reselect_same_physical_chart K hAtlas old hgood
      (ULift.up (⟨G base, hmem base⟩ : ↥K)) hcenter
  refine ⟨raw, ht.trans htarget, ?_, hp, hm⟩
  intro y
  rw [hi y]
  exact hinverse y



private theorem strict_cap_point_original_positive_chart
    (S : CompactOrientedSurface.{u})
    (_e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (a : ℝ) (ha : 0 < a)
    (_haw : a < collarWidth
      (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core))
    (hRegular : ∀ x : S.core.carrier,
      initialRelativeFunction (S := S.core.carrier) x = 1 - a →
      ¬IsCritical (initialRelativeFunction (S := S.core.carrier)) x)
    (p : S.core.carrier)
    (hp : initialRelativeFunction (S := S.core.carrier) p < 1 - a) :
    ∃ (chi : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
      (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
      (pI : SurfaceInterior S.core.carrier),
      E ∈ S.core.orientation.charts ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ chi.symm chi.target ∧
      (∀ x ∈ chi.source, x.val ∈ E.source) ∧
      (∀ y ∈ chi.target,
        0 < LinearMap.det (fderiv ℝ
          (fun z : Plane => E.extend boundaryModel (chi.symm z).val) y).toLinearMap) ∧
      (∀ x ∈ chi.source,
        initialRelativeFunction (S := S.core.carrier) x.val < 1 - a) ∧
      pI.val = p ∧ pI ∈ chi.source := by
  let f := initialRelativeFunction (S := S.core.carrier)
  have hBoundary : ∀ x : S.core.carrier,
      boundaryModel.IsBoundaryPoint x → f x = 1 :=
    (core_boundary_conditions S.core).1
  let d : ℝ := 1 - a
  have hd : d < 1 := by dsimp [d]; linarith
  have hreg : ∀ x : S.core.carrier, f x = d → ¬IsCritical f x := hRegular
  let q : Sublevel f d := ⟨p, hp.le⟩
  let pI : SurfaceInterior S.core.carrier := sublevelToInterior f hBoundary d hd q
  obtain ⟨E, hE, hpE⟩ := S.core.orientation.covers p
  have hU : E.source ∈ 𝓝 q.val := E.open_source.mem_nhds hpE
  letI : ChartedSpace HalfPlane (Sublevel f d) :=
    nativeSublevelChartedSpace f hBoundary d hd hreg
  obtain ⟨chi0, eta0, hpacket0⟩ :=
    Task0304NativeSublevelMaximalRechart.exists_native_sublevel_maximal_rechart_within
      f hBoundary d hd hreg q E.source hU
  have hsub0 :
      ((Subtype.val : SurfaceInterior S.core.carrier → S.core.carrier) '' chi0.source)
        ⊆ E.source := hpacket0.2.2.2.1
  have hcontain0 : ∀ x ∈ chi0.source, x.val ∈ E.source := by
    intro x hx
    exact hsub0 ⟨x, hx, rfl⟩
  have hpnr :=
    Task0304PositiveScalarNormalRechart.positive_scalar_normal_rechart_of_given_packet
      S f hBoundary d hd hreg q E.source hU E hE chi0 eta0 hpacket0 hcontain0
  rcases hpnr with ⟨sigma, hsigma, hpnrRest⟩
  dsimp only at hpnrRest
  rcases hpnrRest with
    ⟨O, chi1, eta1, hcenterO, hOsub, hrho0, hrhoNormal, hrhoFirst,
      hsource1, htarget1, hetaSource1, hchiVal1, hchiInverse1,
      hetaVal1, hetaInverse1, hpacket1, hetaContain1, hpositive1, hrelativePositive1⟩
  rcases hpacket1 with
    ⟨hcenter1, hetaCenter1, himageOpen1, himageSub1,
      hsmooth1, hinverseSmooth1, hsublevelSide1,
      hetaSourcePacket1, hetaTargetPacket1, hetaForwardPacket1,
      hetaInversePacket1, hetaSmoothPacket1, hbranch1, hetaMaximal1⟩
  have hcontain1 : ∀ x ∈ chi1.source, x.val ∈ E.source := by
    intro x hx
    rw [hsource1] at hx
    exact hcontain0 x hx.1
  have hstrict1 : ∀ x ∈ chi1.source, f x.val < d := by
    rcases hbranch1 with hlevel | hstrict
    · exfalso
      exact (ne_of_lt hp) hlevel.1
    · intro x hx
      exact (hstrict.2.2 x hx).1
  refine ⟨chi1, E, pI, hE, hinverseSmooth1, hcontain1, hpositive1, ?_, rfl, ?_⟩
  · exact hstrict1
  · exact hcenter1



private abbrev annulusControlTime : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩



private def annulusOpenToInterior
    (p : Circle × ↥annulusControlTime) : ↥ActualAnnulusInterior :=
  ⟨(p.1, ⟨p.2.val, ⟨p.2.property.1.le, p.2.property.2.le⟩⟩), p.2.property⟩



private def annulusInteriorToOpen
    (p : ↥ActualAnnulusInterior) : Circle × ↥annulusControlTime :=
  (p.val.1, ⟨p.val.2.val, p.property⟩)



private def annulusOpenHomeomorph :
    (Circle × ↥annulusControlTime) ≃ₜ ↥ActualAnnulusInterior where
  toFun := annulusOpenToInterior
  invFun := annulusInteriorToOpen
  left_inv := by
    rintro ⟨z, r⟩
    rfl
  right_inv := by
    rintro ⟨⟨z, r⟩, hr⟩
    rfl
  continuous_toFun := by
    change Continuous (fun p : Circle × ↥annulusControlTime =>
      (⟨(p.1, ⟨p.2.val, ⟨p.2.property.1.le, p.2.property.2.le⟩⟩),
        p.2.property⟩ : ↥ActualAnnulusInterior))
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : ↥ActualAnnulusInterior =>
      (p.val.1, (⟨p.val.2.val, p.property⟩ : ↥annulusControlTime)))
    fun_prop



private theorem annulus_normalized_open_embedding
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (F : ActualAnnulus → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ a : ↥ActualAnnulusInterior, F a.val ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun a : ↥ActualAnnulusInterior => (⟨F a.val, hmem a⟩ : ↥K))) :
    _root_.Topology.IsOpenEmbedding
      (fun p : Circle × ↥annulusControlTime =>
        (⟨F (annulusOpenToInterior p).val,
          hmem (annulusOpenToInterior p)⟩ : ↥K)) := by
  exact hopen.comp annulusOpenHomeomorph.isOpenEmbedding



private theorem annulus_normalized_injective
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (F : ActualAnnulus → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ a : ↥ActualAnnulusInterior, F a.val ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun a : ↥ActualAnnulusInterior => (⟨F a.val, hmem a⟩ : ↥K))) :
    Injective (fun p : Circle × ↥annulusControlTime =>
      F (annulusOpenToInterior p).val) := by
  intro p q hpq
  apply annulusOpenHomeomorph.injective
  apply hopen.injective
  exact Subtype.ext hpq



private theorem annulus_native_scalar_apply
    (p r : ↥annulusControlTime) :
    (extChartAt 𝓘(ℝ) p) r = r.val := by
  rfl



private theorem annulus_native_scalar_target (p : ↥annulusControlTime) :
    (extChartAt 𝓘(ℝ) p).target = Ioo (-1 : ℝ) 1 := by
  rw [extChartAt, OpenPartialHomeomorph.extend_target']
  change (id : ℝ → ℝ) '' (chartAt ℝ p).target = Ioo (-1 : ℝ) 1
  rw [image_id, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
    OpenPartialHomeomorph.subtypeRestr_def]
  simp [OpenPartialHomeomorph.trans_target, annulusControlTime]



private theorem annulus_native_product_target
    (p : Circle × ↥annulusControlTime) :
    (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p).target =
      (extChartAt (𝓡 1) p.1).target ×ˢ Ioo (-1 : ℝ) 1 := by
  rw [extChartAt_prod, PartialEquiv.prod_target, annulus_native_scalar_target]

/- AP02's actual literal annulus chart yields the two raw conditions required by
circle coherence. The inverse conclusion is deliberately restricted to raw.target.
The all-coordinate AP02 inverse premise is retained because AS03 also uses it. -/


private theorem annulus_AP02_raw_circle_conditions
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (F : ActualAnnulus → EuclideanSpace ℝ (Fin 4))
    (p0 : Circle × ↥annulusControlTime)
    (chiAI : OpenPartialHomeomorph ↥ActualAnnulusInterior Plane)
    (raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hAIsource : chiAI.source =
      {a | a.val.1 ∈ (extChartAt (𝓡 1) p0.1).source})
    (hAItarget : chiAI.target = seam_plane_to_native_model ⁻¹'
      ((extChartAt (𝓡 1) p0.1).target ×ˢ Ioo (-1 : ℝ) 1))
    (hAIapply : ∀ a : ↥ActualAnnulusInterior,
      chiAI a = seam_plane_to_native_model.symm
        ((extChartAt (𝓡 1) p0.1) a.val.1, a.val.2.val))
    (hrawtarget : raw.target = chiAI.target)
    (hrawinverse : ∀ x : Plane,
      (raw.symm x).down.val = F (chiAI.symm x).val) :
    raw.target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).target ∧
    (∀ x : Plane, x ∈ raw.target →
      (raw.symm x).down.val =
        F (annulusOpenToInterior
          ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).symm
            (seam_plane_to_native_model x))).val) := by
  have htarget : raw.target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).target := by
    rw [annulus_native_product_target, hrawtarget, hAItarget]
  refine ⟨htarget, ?_⟩
  intro x hx
  have hxnative : seam_plane_to_native_model x ∈
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).target := by
    rw [htarget] at hx
    exact hx
  let q : Circle × ↥annulusControlTime :=
    (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).symm (seam_plane_to_native_model x)
  have hqsource : q.1 ∈ (extChartAt (𝓡 1) p0.1).source := by
    have hq := (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).map_target hxnative
    rw [extChartAt_prod, PartialEquiv.prod_source] at hq
    exact hq.1
  have hqcoordinates :
      ((extChartAt (𝓡 1) p0.1) q.1, q.2.val) =
        seam_plane_to_native_model x := by
    have hq := (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0).right_inv hxnative
    change (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p0) q =
      seam_plane_to_native_model x at hq
    rw [extChartAt_prod] at hq
    change ((extChartAt (𝓡 1) p0.1) q.1, q.2.val) =
      seam_plane_to_native_model x at hq
    exact hq
  have hasource : annulusOpenToInterior q ∈ chiAI.source := by
    rw [hAIsource]
    exact hqsource
  have haforward : chiAI (annulusOpenToInterior q) = x := by
    rw [hAIapply (annulusOpenToInterior q)]
    change seam_plane_to_native_model.symm
      ((extChartAt (𝓡 1) p0.1) q.1, q.2.val) = x
    rw [hqcoordinates]
    exact seam_plane_to_native_model.symm_apply_apply x
  have hainverse : chiAI.symm x = annulusOpenToInterior q := by
    calc
      chiAI.symm x = chiAI.symm (chiAI (annulusOpenToInterior q)) :=
        congrArg chiAI.symm haforward.symm
      _ = annulusOpenToInterior q := chiAI.left_inv hasource
  rw [hrawinverse x]
  exact congrArg (fun a : ↥ActualAnnulusInterior => F a.val) hainverse

/- The raw-center input of the universal control builder is supplied by AP02's
actual forward membership at the annulus native angular center. -/


private theorem annulus_AP02_normalized_center
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (F : ActualAnnulus → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ a : ↥ActualAnnulusInterior, F a.val ∈ K)
    (p0 : Circle × ↥annulusControlTime)
    (chiAI : OpenPartialHomeomorph ↥ActualAnnulusInterior Plane)
    (raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hAIsource : chiAI.source =
      {a | a.val.1 ∈ (extChartAt (𝓡 1) p0.1).source})
    (hforward : ∀ a : ↥ActualAnnulusInterior, a ∈ chiAI.source →
      (ULift.up (⟨F a.val, hmem a⟩ : ↥K) : ULift.{u} ↥K) ∈ raw.source) :
    (ULift.up
      (⟨F (annulusOpenToInterior p0).val,
        hmem (annulusOpenToInterior p0)⟩ : ↥K) : ULift.{u} ↥K) ∈ raw.source := by
  apply hforward
  rw [hAIsource]
  exact mem_extChartAt_source (I := 𝓡 1) p0.1



private def annulusClockArc (z0 : Circle) (delta : ℝ) : Set Circle :=
  (fun theta : ℝ => z0 * Circle.exp theta) '' Ioo (-delta) delta



private theorem annulusClockArc_isOpen (z0 : Circle) (delta : ℝ) :
    IsOpen (annulusClockArc z0 delta) := by
  have hinterval : {theta : ℝ | |theta| < delta} = Ioo (-delta) delta := by
    ext theta
    simp [abs_lt]
  have harc : annulusClockArc z0 delta =
      (fun z : Circle => z0 * z) '' Circle.centeredArc delta := by
    rw [Circle.centeredArc, hinterval, image_image]
    rfl
  rw [harc]
  exact isOpenMap_mul_left z0 _ (Circle.isOpen_centeredArc delta)



private def annulusPhysicalLift
    (T : TopologicalSpace.Opens ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, J p ∈ K)
    (p : Circle × ↥T) : ULift.{u} ↥K :=
  ULift.up (⟨J p, hmem p⟩ : ↥K)



private def annulusAngle (a : ℝ) (x : Plane) : Plane :=
  (a * x 0) • normalVector + x 1 • tangentVector

/- Generic all-certificate annulus control. The caller supplies its existing
angle continuous linear equivalence R. No existential clock theorem is invoked.
The clock certificate is returned unchanged, permitting reuse of a seam's exact
(delta, phase) at its angular center without any uniform phase equality. -/


private theorem annulus_control_for_any_clock
    (T : TopologicalSpace.Opens ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (J : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, J p ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun p : Circle × ↥T => (⟨J p, hmem p⟩ : ↥K)))
    (p0 : Circle × ↥T)
    (raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hrawmax : raw ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
    (hrawcenter : annulusPhysicalLift T K J hmem p0 ∈ raw.source)
    (delta phase c : ℝ) (hdelta : 0 < delta)
    (hclock : ∀ theta : ℝ, |theta| < delta →
      p0.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) p0.1).source ∧
        0 < phase * deriv (nativeCircleChartClock p0.1) theta)
    (R : Plane ≃L[ℝ] Plane)
    (hR : ∀ x : Plane, R x = annulusAngle (c * phase) x)
    (hRinverse : ∀ x : Plane, R.symm x = annulusAngle (c * phase) x) :
    ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      chi.source = raw.source ∩
        annulusPhysicalLift T K J hmem '' (annulusClockArc p0.1 delta ×ˢ univ) ∧
      chi.target = annulusAngle (c * phase) ⁻¹'
        (raw.target ∩ raw.symm ⁻¹'
          (annulusPhysicalLift T K J hmem '' (annulusClockArc p0.1 delta ×ˢ univ))) ∧
      (∀ x : Plane, x ∈ chi.target → annulusAngle (c * phase) x ∈ raw.target) ∧
      (∀ x : Plane, x ∈ chi.target →
        chi.symm x = raw.symm (annulusAngle (c * phase) x)) ∧
      (∀ q : ULift.{u} ↥K, chi q = annulusAngle (c * phase) (raw q)) ∧
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) ∧
      annulusPhysicalLift T K J hmem p0 ∈ chi.source ∧
      (∀ theta : ℝ, |theta| < delta →
        p0.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) p0.1).source ∧
          0 < phase * deriv (nativeCircleChartClock p0.1) theta) := by
  let g : Circle × ↥T → ULift.{u} ↥K := annulusPhysicalLift T K J hmem
  let U : Set (ULift.{u} ↥K) := g '' (annulusClockArc p0.1 delta ×ˢ univ)
  have hgopen : _root_.Topology.IsOpenEmbedding g := by
    exact Homeomorph.ulift.symm.isOpenEmbedding.comp hopen
  have hU : IsOpen U :=
    hgopen.isOpenMap _ ((annulusClockArc_isOpen p0.1 delta).prod isOpen_univ)
  let chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane :=
    (raw.restrOpen U hU).transHomeomorph R.toHomeomorph
  have hsource : chi.source = raw.source ∩ U := by
    rfl
  have htarget : chi.target = R.symm ⁻¹' (raw.target ∩ raw.symm ⁻¹' U) := by
    rfl
  have htargetAngle : chi.target =
      annulusAngle (c * phase) ⁻¹' (raw.target ∩ raw.symm ⁻¹' U) := by
    rw [htarget]
    congr 1
    funext x
    exact hRinverse x
  have hsmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chi chi.source := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (fun q => R (raw q)) (raw.source ∩ U)
    exact R.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hrawmax).mono inter_subset_left)
  have hinverseSmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chi.symm chi.target := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞
      (fun x => raw.symm (R.symm x))
      (R.symm ⁻¹' (raw.target ∩ raw.symm ⁻¹' U))
    exact (contMDiffOn_symm_of_mem_maximalAtlas hrawmax).comp
      R.symm.toContinuousLinearMap.contMDiff.contMDiffOn (fun x hx => hx.1)
  have hmax : chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
    chi.mem_maximalAtlas_of_contMDiffOn hsmooth hinverseSmooth
  have hp0arc : p0.1 ∈ annulusClockArc p0.1 delta := by
    refine ⟨0, ⟨by linarith, hdelta⟩, ?_⟩
    simp
  have hp0U : g p0 ∈ U := by
    exact ⟨p0, ⟨hp0arc, mem_univ _⟩, rfl⟩
  refine ⟨chi, hsource, htargetAngle, ?_, ?_, ?_, hmax, ?_, hclock⟩
  · intro x hx
    rw [htargetAngle] at hx
    exact hx.1
  · intro x hx
    change raw.symm (R.symm x) = raw.symm (annulusAngle (c * phase) x)
    rw [hRinverse x]
  · intro q
    change R (raw q) = annulusAngle (c * phase) (raw q)
    exact hR (raw q)
  · rw [hsource]
    exact ⟨hrawcenter, hp0U⟩



private theorem different_reflection_germ_fderiv_det_pos
    {Plane : Type*} [NormedAddCommGroup Plane] [NormedSpace ℝ Plane]
    (F : Plane → Plane) (x y : Plane)
    (Ra Rg : Plane ≃L[ℝ] Plane)
    (hvalue : Rg x = y)
    (hDiff : DifferentiableAt ℝ F y)
    (a g sigma : ℝ)
    (hdetRa : LinearMap.det Ra.toContinuousLinearMap.toLinearMap = a)
    (hdetRg : LinearMap.det Rg.toContinuousLinearMap.toLinearMap = g)
    (hprod : a * g = sigma)
    (hPos : 0 < sigma * LinearMap.det (fderiv ℝ F y).toLinearMap)
    (selected : Plane → Plane)
    (hEq : selected =ᶠ[𝓝 x] (fun z => Ra (F (Rg z)))) :
    0 < LinearMap.det (fderiv ℝ selected x).toLinearMap := by
  -- Rewrite the whole differentiability predicate before applying the chain rule.
  have hDiffAtRg := hDiff
  rw [← hvalue] at hDiffAtRg
  have hInner :
      HasFDerivAt (fun z => F (Rg z))
        ((fderiv ℝ F y).comp Rg.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, hvalue] using
      (hDiffAtRg.hasFDerivAt.comp x Rg.toContinuousLinearMap.hasFDerivAt)
  have hOuter :
      HasFDerivAt (fun z => Ra (F (Rg z)))
        (Ra.toContinuousLinearMap.comp
          ((fderiv ℝ F y).comp Rg.toContinuousLinearMap)) x := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      (Ra.toContinuousLinearMap.hasFDerivAt.comp x hInner)
  have hDeriv :
      fderiv ℝ selected x =
        Ra.toContinuousLinearMap.comp
          ((fderiv ℝ F y).comp Rg.toContinuousLinearMap) := by
    calc
      fderiv ℝ selected x =
          fderiv ℝ (fun z => Ra (F (Rg z))) x := hEq.fderiv_eq
      _ = _ := hOuter.fderiv
  rw [hDeriv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdetRa, hdetRg]
  calc
    0 < sigma * LinearMap.det (fderiv ℝ F y).toLinearMap := hPos
    _ = a * (LinearMap.det (fderiv ℝ F y).toLinearMap * g) := by
      rw [← hprod]
      ring

universe uCapSupply vCapSupply



private theorem cap_family_raw_point_supply
    (S : CompactOrientedSurface.{vCapSupply})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (a : ℝ) (ha : 0 < a)
    (haw : a < collarWidth
      (initialRelativeFunction (S := S.core.carrier))
      (core_boundary_conditions S.core))
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4))
    (hCapPhysical :
      ∀ (param : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
        (E : OpenPartialHomeomorph S.core.carrier HalfPlane),
        E ∈ S.core.orientation.charts →
        ContMDiffOn ordinaryModel ordinaryModel ∞ param.symm param.target →
        (∀ x ∈ param.source, x.val ∈ E.source) →
        (∀ y ∈ param.target,
          0 < LinearMap.det (fderiv ℝ
            (fun z : Plane => E.extend boundaryModel (param.symm z).val) y).toLinearMap) →
        (∀ x ∈ param.source,
          initialRelativeFunction (S := S.core.carrier) x.val < 1 - a) →
        ∀ pI : SurfaceInterior S.core.carrier, pI ∈ param.source →
        ∃ raw : OpenPartialHomeomorph (ULift.{uCapSupply} ↥K) Plane,
          raw.target = param.target ∧
          (∀ y ∈ param.target,
            (raw.symm y).down.val = i (param.symm y).val) ∧
          (∀ x ∈ param.source, ∃ hx : i x.val ∈ K,
            (ULift.up (⟨i x.val, hx⟩ : ↥K) : ULift.{uCapSupply} ↥K) ∈ raw.source ∧
            raw (ULift.up (⟨i x.val, hx⟩ : ↥K) : ULift.{uCapSupply} ↥K) = param x) ∧
          (∀ y ∈ raw.target,
            ContDiffAt ℝ ∞ (fun z : Plane => (raw.symm z).down.val) y ∧
            Injective (fderiv ℝ (fun z : Plane => (raw.symm z).down.val) y)))
    (p : S.core.carrier)
    (hp : initialRelativeFunction (S := S.core.carrier) p < 1 - a) :
    ∃ (param : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
      (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
      (pI : SurfaceInterior S.core.carrier)
      (raw : OpenPartialHomeomorph (ULift.{uCapSupply} ↥K) Plane),
      E ∈ S.core.orientation.charts ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ param.symm param.target ∧
      (∀ x ∈ param.source, x.val ∈ E.source) ∧
      (∀ y ∈ param.target,
        0 < LinearMap.det (fderiv ℝ
          (fun z : Plane => E.extend boundaryModel (param.symm z).val) y).toLinearMap) ∧
      (∀ x ∈ param.source,
        initialRelativeFunction (S := S.core.carrier) x.val < 1 - a) ∧
      pI.val = p ∧ pI ∈ param.source ∧
      raw.target = param.target ∧
      (∀ y ∈ param.target,
        (raw.symm y).down.val = i (param.symm y).val) ∧
      (∀ x ∈ param.source, ∃ hx : i x.val ∈ K,
        (ULift.up (⟨i x.val, hx⟩ : ↥K) : ULift.{uCapSupply} ↥K) ∈ raw.source ∧
        raw (ULift.up (⟨i x.val, hx⟩ : ↥K) : ULift.{uCapSupply} ↥K) = param x) ∧
      (∀ y ∈ raw.target,
        ContDiffAt ℝ ∞ (fun z : Plane => (raw.symm z).down.val) y ∧
        Injective (fderiv ℝ (fun z : Plane => (raw.symm z).down.val) y)) ∧
      ∃ hmem : i p ∈ K,
        (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) ∈ raw.source ∧
        raw (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) = param pI := by
  obtain ⟨param, E, pI, hE, hsmooth, hcontain, hpositive, hstrict, hpI, hcenterI⟩ :=
    strict_cap_point_original_positive_chart S e a ha haw
      (actual_retained_cut_regular S e a ha haw) p hp
  obtain ⟨raw, htarget, hinverse, hsource, hgood⟩ :=
    hCapPhysical param E hE hsmooth hcontain hpositive hstrict pI hcenterI
  obtain ⟨hmemI, hcenterRaw, hvalueRaw⟩ := hsource pI hcenterI
  have hmem : i p ∈ K := by
    simpa only [hpI] using hmemI
  refine ⟨param, E, pI, raw, hE, hsmooth, hcontain, hpositive, hstrict,
    hpI, hcenterI, htarget, hinverse, hsource, hgood, hmem, ?_, ?_⟩
  · simpa only [hpI] using hcenterRaw
  · simpa only [hpI] using hvalueRaw

/- Reselect the very same raw chart in the chosen same-physical-Sigma maximal
atlas. The original positive parameter chart and every strict-source statement
are retained; ALL inverse values and the physical center are preserved. -/


private theorem cap_family_same_raw_maximal_supply
    (S : CompactOrientedSurface.{vCapSupply})
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{uCapSupply} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{uCapSupply} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{uCapSupply} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
      Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4)) (a : ℝ)
    (param : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (E : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hE : E ∈ S.core.orientation.charts)
    (hsmooth : ContMDiffOn ordinaryModel ordinaryModel ∞ param.symm param.target)
    (hcontain : ∀ x ∈ param.source, x.val ∈ E.source)
    (hpositive : ∀ y ∈ param.target,
      0 < LinearMap.det (fderiv ℝ
        (fun z : Plane => E.extend boundaryModel (param.symm z).val) y).toLinearMap)
    (hstrict : ∀ x ∈ param.source,
      initialRelativeFunction (S := S.core.carrier) x.val < 1 - a)
    (raw : OpenPartialHomeomorph (ULift.{uCapSupply} ↥K) Plane)
    (htarget : raw.target = param.target)
    (hinverse : ∀ y ∈ param.target,
      (raw.symm y).down.val = i (param.symm y).val)
    (hgood : ∀ y ∈ raw.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (raw.symm z).down.val) y ∧
      Injective (fderiv ℝ (fun z : Plane => (raw.symm z).down.val) y))
    (p : S.core.carrier) (hmem : i p ∈ K)
    (hcenter : (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) ∈ raw.source) :
    ∃ chi : OpenPartialHomeomorph (ULift.{uCapSupply} ↥K) Plane,
      CapMember S K i a chi ∧
      (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) ∈ chi.source ∧
      chi.target = raw.target ∧
      (∀ y : Plane, chi.symm y = raw.symm y) ∧
      chi (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) =
        raw (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) := by
  obtain ⟨chi, hchiTarget, hchiInverse, hchiCenter, hchiValue, hchiMaximal⟩ :=
    maximal_reselect_same_physical_chart K hAtlas raw hgood
      (ULift.up (⟨i p, hmem⟩ : ↥K) : ULift.{uCapSupply} ↥K) hcenter
  have hparamTarget : chi.target = param.target := hchiTarget.trans htarget
  have hphysicalInverse : ∀ y ∈ chi.target,
      (chi.symm y).down.val = i (param.symm y).val := by
    intro y hy
    rw [hchiInverse y]
    exact hinverse y (by simpa only [hparamTarget] using hy)
  have hphysicalFunction : (fun z : Plane => (chi.symm z).down.val) =
      (fun z : Plane => (raw.symm z).down.val) := by
    funext z
    rw [hchiInverse z]
  have hchiGood : ∀ y ∈ chi.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (chi.symm z).down.val) y ∧
      Injective (fderiv ℝ (fun z : Plane => (chi.symm z).down.val) y) := by
    intro y hy
    have hyraw : y ∈ raw.target := by simpa only [hchiTarget] using hy
    simpa only [hphysicalFunction] using hgood y hyraw
  have hmember : CapMember S K i a chi := by
    exact ⟨param, E, hE, hsmooth, hcontain, hpositive, hstrict,
      hparamTarget, hphysicalInverse, hchiGood, hchiMaximal⟩
  exact ⟨chi, hmember, hchiCenter, hchiTarget, hchiInverse, hchiValue⟩



private theorem actual_annulus_raw_good
    [Fact ((-1 : ℝ) < 1)]
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (F : ActualAnnulus → EuclideanSpace ℝ (Fin 4))
    (hF : ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F)
    (hFImm : ∀ p : ActualAnnulus, Injective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F p))
    (hmem : ∀ p : ↥ActualAnnulusInterior, F p.val ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun p : ↥ActualAnnulusInterior => (⟨F p.val, hmem p⟩ : ↥K)))
    (p : ↥ActualAnnulusInterior) :
    ∃ raw : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      (ULift.up (⟨F p.val, hmem p⟩ : ↥K) : ULift.{u} ↥K) ∈ raw.source ∧
      (∀ q ∈ raw.target,
        ContDiffAt ℝ ∞ (fun z : Plane => (raw.symm z).down.val) q ∧
          Injective (fderiv ℝ (fun z : Plane => (raw.symm z).down.val) q)) := by
  obtain ⟨hAIOpen, cAI, hNative, hInterior, hOrdinary, hOrdToNative,
      hNativeToOrd, hChart, hSmooth, hImm⟩ :=
    Task0304AnnulusInteriorOrdinaryImmersion.annulus_interior_ordinary_immersion
      F hF hFImm
  letI : ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      ↥ActualAnnulusInterior :=
    (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
  letI : ChartedSpace Plane ↥ActualAnnulusInterior := cAI
  letI : IsManifold (𝓡 2) ∞ ↥ActualAnnulusInterior := hOrdinary
  obtain ⟨raw, htarget, hinverse, hcenter, hvalue, hgood⟩ :=
    Task0304OrdinaryImmersionPhysicalChart.ordinary_immersion_physical_chart
      ↥ActualAnnulusInterior K (fun p => F p.val) hmem hopen hSmooth hImm p
  exact ⟨raw, hcenter, hgood⟩

/- Only valid-target inverse equations are used. In particular this lemma never
compares the arbitrary off-target values of a selected chart with a raw chart. -/


private theorem seam_annulus_selected_raw_source_coordinate
    {X : Type*} [TopologicalSpace X]
    (raw selected : OpenPartialHomeomorph X Plane)
    (R : Plane → Plane)
    (htarget : ∀ x : Plane, x ∈ selected.target → R x ∈ raw.target)
    (hinverse : ∀ x : Plane, x ∈ selected.target →
      selected.symm x = raw.symm (R x))
    (q : X) (hq : q ∈ selected.source) :
    q ∈ raw.source ∧ raw q = R (selected q) := by
  have hselectedTarget : selected q ∈ selected.target := selected.map_source hq
  have hrawTarget : R (selected q) ∈ raw.target := htarget _ hselectedTarget
  have hpoint : q = raw.symm (R (selected q)) := by
    calc
      q = selected.symm (selected q) := (selected.left_inv hq).symm
      _ = raw.symm (R (selected q)) := hinverse _ hselectedTarget
  have hrawSource : q ∈ raw.source := by
    have h := raw.map_target hrawTarget
    simpa only [← hpoint] using h
  refine ⟨hrawSource, ?_⟩
  calc
    raw q = raw (raw.symm (R (selected q))) := congrArg raw hpoint
    _ = R (selected q) := raw.right_inv hrawTarget



private theorem seam_annulus_selected_forward_on_source
    {X : Type*} [TopologicalSpace X]
    (raw selected : OpenPartialHomeomorph X Plane)
    (R : Plane → Plane) (hinvol : ∀ x : Plane, R (R x) = x)
    (htarget : ∀ x : Plane, x ∈ selected.target → R x ∈ raw.target)
    (hinverse : ∀ x : Plane, x ∈ selected.target →
      selected.symm x = raw.symm (R x))
    (q : X) (hq : q ∈ selected.source) :
    selected q = R (raw q) := by
  have hcoord :=
    (seam_annulus_selected_raw_source_coordinate raw selected R htarget hinverse q hq).2
  calc
    selected q = R (R (selected q)) := (hinvol (selected q)).symm
    _ = R (raw q) := congrArg R hcoord.symm

/- Actual neighborhood equality of the selected seam-to-annulus transition.
Both selected inverses are used only on their own valid targets, and the selected
annulus forward equation is used only on its source. -/


private theorem seam_annulus_selected_transition_eventuallyEq
    {X : Type*} [TopologicalSpace X]
    (rawA rawG chiA chiG : OpenPartialHomeomorph X Plane)
    (Ra Rg : Plane → Plane) (hRaInvol : ∀ x : Plane, Ra (Ra x) = x)
    (hAtarget : ∀ x : Plane, x ∈ chiA.target → Ra x ∈ rawA.target)
    (hAinverse : ∀ x : Plane, x ∈ chiA.target →
      chiA.symm x = rawA.symm (Ra x))
    (hGinverse : ∀ x : Plane, x ∈ chiG.target →
      chiG.symm x = rawG.symm (Rg x))
    (q : X) (hqA : q ∈ chiA.source) (hqG : q ∈ chiG.source) :
    (fun z : Plane => chiA (chiG.symm z)) =ᶠ[𝓝 (chiG q)]
      (fun z : Plane => Ra (rawA (rawG.symm (Rg z)))) := by
  have hnearG : ∀ᶠ z in 𝓝 (chiG q), z ∈ chiG.target :=
    chiG.open_target.mem_nhds (chiG.map_source hqG)
  have hnearA : ∀ᶠ z in 𝓝 (chiG q), chiG.symm z ∈ chiA.source :=
    (chiG.tendsto_symm hqG).eventually (chiA.open_source.mem_nhds hqA)
  filter_upwards [hnearG, hnearA] with z hzG hzA
  calc
    chiA (chiG.symm z) = Ra (rawA (chiG.symm z)) :=
      seam_annulus_selected_forward_on_source rawA chiA Ra hRaInvol
        hAtarget hAinverse (chiG.symm z) hzA
    _ = Ra (rawA (rawG.symm (Rg z))) :=
      congrArg (fun p : X => Ra (rawA p)) (hGinverse z hzG)

/- The shared clock phase cancels. The sign requirement is exactly
sigma * cA * cG = 1; no uniform phase equality between different centers appears. -/


private theorem seam_annulus_shared_phase_reflection_product
    (sigma cA cG phase : ℝ)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hphase : phase = 1 ∨ phase = -1)
    (hcompatible : sigma * cA * cG = 1) :
    (cA * phase) * (cG * phase) = sigma := by
  have hsigmaSq : sigma * sigma = 1 := by
    rcases hsigma with rfl | rfl <;> norm_num
  have hphaseSq : phase * phase = 1 := by
    rcases hphase with rfl | rfl <;> norm_num
  have hcoeff : cA * cG = sigma := by
    calc
      cA * cG = (sigma * sigma) * (cA * cG) := by rw [hsigmaSq, one_mul]
      _ = sigma * (sigma * cA * cG) := by ring
      _ = sigma := by rw [hcompatible, mul_one]
  calc
    (cA * phase) * (cG * phase) = (cA * cG) * (phase * phase) := by ring
    _ = sigma := by rw [hphaseSq, mul_one, hcoeff]

/- Local positivity transport from an actual raw seam-to-annulus transition.
The sole merge prerequisite is the existing private derivative/determinant helper
from DIFFERENT_REFLECTION_PRIVATE_CANDIDATE.lean. -/


private theorem seam_annulus_selected_transition_positive_from_raw
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (rawA rawG chiA chiG : OpenPartialHomeomorph X Plane)
    (hrawAmax : rawA ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hrawGmax : rawG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (UA UG : Set X) (Ra Rg : Plane ≃L[ℝ] Plane)
    (hRaInvol : ∀ x : Plane, Ra (Ra x) = x)
    (hchiAtarget : chiA.target = Ra ⁻¹' (rawA.target ∩ rawA.symm ⁻¹' UA))
    (hchiGtarget : chiG.target = Rg ⁻¹' (rawG.target ∩ rawG.symm ⁻¹' UG))
    (hchiAinverse : ∀ x : Plane, x ∈ chiA.target →
      chiA.symm x = rawA.symm (Ra x))
    (hchiGinverse : ∀ x : Plane, x ∈ chiG.target →
      chiG.symm x = rawG.symm (Rg x))
    (aA aG sigma : ℝ)
    (hdetRa : LinearMap.det Ra.toContinuousLinearMap.toLinearMap = aA)
    (hdetRg : LinearMap.det Rg.toContinuousLinearMap.toLinearMap = aG)
    (hprod : aA * aG = sigma)
    (hrawPositive : ∀ y : Plane, y ∈ rawG.target → rawG.symm y ∈ rawA.source →
      0 < sigma * LinearMap.det
        (fderiv ℝ (fun z : Plane => rawA (rawG.symm z)) y).toLinearMap)
    (q : X) (hqA : q ∈ chiA.source) (hqG : q ∈ chiG.source) :
    0 < LinearMap.det
      (fderiv ℝ (fun z : Plane => chiA (chiG.symm z)) (chiG q)).toLinearMap := by
  have hAtarget : ∀ x : Plane, x ∈ chiA.target → Ra x ∈ rawA.target := by
    intro x hx
    rw [hchiAtarget] at hx
    exact hx.1
  have hGtarget : ∀ x : Plane, x ∈ chiG.target → Rg x ∈ rawG.target := by
    intro x hx
    rw [hchiGtarget] at hx
    exact hx.1
  obtain ⟨hqrawA, _⟩ := seam_annulus_selected_raw_source_coordinate
    rawA chiA Ra hAtarget hchiAinverse q hqA
  obtain ⟨hqrawG, hcoordG⟩ := seam_annulus_selected_raw_source_coordinate
    rawG chiG Rg hGtarget hchiGinverse q hqG
  have hvalue : Rg (chiG q) = rawG q := hcoordG.symm
  have hrawDiff : DifferentiableAt ℝ
      (fun z : Plane => rawA (rawG.symm z)) (rawG q) := by
    have hG : ContMDiffAt (𝓡 2) (𝓡 2) ∞ rawG.symm (rawG q) :=
      contMDiffAt_symm_of_mem_maximalAtlas hrawGmax (rawG.map_source hqrawG)
    have hA : ContMDiffAt (𝓡 2) (𝓡 2) ∞ rawA (rawG.symm (rawG q)) := by
      simpa only [rawG.left_inv hqrawG] using
        (contMDiffAt_of_mem_maximalAtlas hrawAmax hqrawA)
    exact (hA.comp (rawG q) hG).contDiffAt.differentiableAt (by simp)
  have hrawPos : 0 < sigma * LinearMap.det
      (fderiv ℝ (fun z : Plane => rawA (rawG.symm z)) (rawG q)).toLinearMap := by
    apply hrawPositive (rawG q) (rawG.map_source hqrawG)
    simpa only [rawG.left_inv hqrawG] using hqrawA
  have hEq := seam_annulus_selected_transition_eventuallyEq
    rawA rawG chiA chiG Ra Rg hRaInvol hAtarget hchiAinverse hchiGinverse q hqA hqG
  exact different_reflection_germ_fderiv_det_pos
    (fun z : Plane => rawA (rawG.symm z)) (chiG q) (rawG q)
    Ra Rg hvalue hrawDiff aA aG sigma hdetRa hdetRg hprod hrawPos
    (fun z : Plane => chiA (chiG.symm z)) hEq

/- Actual AS03 consumption. The raw A inverse is the AP02 all-coordinate subtype
inverse rewritten by the ORIGINAL equation F(z,r)=H(z,r.val). The raw G inverse is
the full all-coordinate physical seam inverse from actual_raw_seam_maximal.
Neither is reconstructed by extending CircleMember's guarded native inverse.
The raw annulus angular center is literally the seam base p.1 in hAI. -/


private theorem seam_annulus_selected_AS03_positive
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (H : Circle × ℝ → EuclideanSpace ℝ (Fin 4)) (hH : Injective H)
    (eta : ℝ) (heta : 0 < eta) (V : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ)
      ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ↥V ∞)
    (r0 sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (hzero : (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = r0)
    (hnonpos : ∀ s, s.val ≤ 0 ↔ sigma * ((rho s : ℝ) - r0) ≤ 0)
    (hnonneg : ∀ s, 0 ≤ s.val ↔ 0 ≤ sigma * ((rho s : ℝ) - r0))
    (p : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    (chiAI : OpenPartialHomeomorph ↥ActualAnnulusInterior Plane)
    (hAI : ∀ a : ↥ActualAnnulusInterior,
      chiAI a = seam_plane_to_native_model.symm
        ((extChartAt (𝓡 1) p.1) a.val.1, a.val.2.val))
    (rawA rawG chiA chiG : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (hAtarget : rawA.target = chiAI.target)
    (hAinv : ∀ x : Plane, (rawA.symm x).down.val =
      H ((chiAI.symm x).val.1, (chiAI.symm x).val.2.val))
    (hGtarget : rawG.target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p).target)
    (hGinv : ∀ y : Plane,
      let q : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
        (extChartAt ((𝓡 1).prod 𝓘(ℝ)) p).symm (seam_plane_to_native_model y)
      (rawG.symm y).down.val = H (q.1, (rho q.2 : ℝ)))
    (hrawAmax : rawA ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
    (hrawGmax : rawG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
    (UA UG : Set (ULift.{u} ↥K)) (Ra Rg : Plane ≃L[ℝ] Plane)
    (hRaInvol : ∀ x : Plane, Ra (Ra x) = x)
    (hchiAtarget : chiA.target = Ra ⁻¹' (rawA.target ∩ rawA.symm ⁻¹' UA))
    (hchiGtarget : chiG.target = Rg ⁻¹' (rawG.target ∩ rawG.symm ⁻¹' UG))
    (hchiAinverse : ∀ x : Plane, x ∈ chiA.target →
      chiA.symm x = rawA.symm (Ra x))
    (hchiGinverse : ∀ x : Plane, x ∈ chiG.target →
      chiG.symm x = rawG.symm (Rg x))
    (cA cG phase : ℝ) (hphase : phase = 1 ∨ phase = -1)
    (hcompatible : sigma * cA * cG = 1)
    (hdetRa : LinearMap.det Ra.toContinuousLinearMap.toLinearMap = cA * phase)
    (hdetRg : LinearMap.det Rg.toContinuousLinearMap.toLinearMap = cG * phase)
    (q : ULift.{u} ↥K) (hqA : q ∈ chiA.source) (hqG : q ∈ chiG.source) :
    0 < LinearMap.det
      (fderiv ℝ (fun z : Plane => chiA (chiG.symm z)) (chiG q)).toLinearMap := by
  have hrawPositive : ∀ y : Plane,
      y ∈ rawG.target → rawG.symm y ∈ rawA.source →
      0 < sigma * LinearMap.det
        (fderiv ℝ (fun z : Plane => rawA (rawG.symm z)) y).toLinearMap := by
    intro y hy hsource
    exact (Task0304AnnulusSeamTransition.actual_annulus_seam_transition_from_same_physical_inverses
      K H hH eta heta V rho r0 sigma hsigma hzero hnonpos hnonneg p chiAI hAI
      rawA rawG hAtarget hAinv hGtarget hGinv y hy hsource).2
  exact seam_annulus_selected_transition_positive_from_raw
    rawA rawG chiA chiG hrawAmax hrawGmax UA UG Ra Rg hRaInvol
    hchiAtarget hchiGtarget hchiAinverse hchiGinverse
    (cA * phase) (cG * phase) sigma hdetRa hdetRg
    (seam_annulus_shared_phase_reflection_product sigma cA cG phase
      hsigma hphase hcompatible)
    hrawPositive q hqA hqG



private theorem positive_ordered_overlap_comp
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (a b c : OpenPartialHomeomorph X Plane)
    (ha : a ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hb : b ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hpa : p ∈ a.source) (hpb : p ∈ b.source)
    (hpc : p ∈ c.source)
    (hab : 0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => b (a.symm y)) (a p)).toLinearMap)
    (hbc : 0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => c (b.symm y)) (b p)).toLinearMap) :
    0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => c (a.symm y)) (a p)).toLinearMap := by
  let F : Plane → Plane := fun y => b (a.symm y)
  let G : Plane → Plane := fun y => c (b.symm y)
  let H : Plane → Plane := fun y => c (a.symm y)
  let T := a.symm.trans b
  have hFa : F (a p) = b p := by
    change b (a.symm (a p)) = b p
    rw [a.left_inv hpa]
  have hF : DifferentiableAt ℝ F (a p) :=
    maximal_transition_differentiable a b ha hb p hpa hpb
  have hG : DifferentiableAt ℝ G (b p) :=
    maximal_transition_differentiable b c hb hc p hpb hpc
  have hG' : HasFDerivAt G (fderiv ℝ G (b p)) (F (a p)) := by
    rw [hFa]
    exact hG.hasFDerivAt
  have hcomp := hG'.comp (a p) hF.hasFDerivAt
  have haT : a p ∈ T.source := by
    refine ⟨a.map_source hpa, ?_⟩
    change a.symm (a p) ∈ b.source
    simpa only [a.left_inv hpa] using hpb
  have hlocal : (G ∘ F) =ᶠ[𝓝 (a p)] H := by
    filter_upwards [T.open_source.mem_nhds haT] with y hy
    have hyb : a.symm y ∈ b.source := by
      change y ∈ a.target ∧ a.symm y ∈ b.source at hy
      exact hy.2
    change c (b.symm (b (a.symm y))) = c (a.symm y)
    rw [b.left_inv hyb]
  have hderiv : fderiv ℝ H (a p) =
      (fderiv ℝ G (b p)).comp (fderiv ℝ F (a p)) := by
    rw [← hlocal.fderiv_eq]
    exact hcomp.fderiv
  change 0 < LinearMap.det (fderiv ℝ H (a p)).toLinearMap
  rw [hderiv]
  change 0 < LinearMap.det
    ((fderiv ℝ G (b p)).toLinearMap.comp (fderiv ℝ F (a p)).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hbc hab



private abbrev union_family_positive
    {X : Type u} [TopologicalSpace X]
    (e f : OpenPartialHomeomorph X Plane) : Prop :=
  ∀ p : X, p ∈ e.source → p ∈ f.source →
    0 < LinearMap.det
      (fderiv ℝ (fun y : Plane => f (e.symm y)) (e p)).toLinearMap



private theorem five_family_union_oriented
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (C0 C1 C2 C3 C4 : Set (OpenPartialHomeomorph X Plane))
    (hM0 : ∀ e ∈ C0, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hM1 : ∀ e ∈ C1, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hM2 : ∀ e ∈ C2, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hM3 : ∀ e ∈ C3, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hM4 : ∀ e ∈ C4, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (hP0 : ∀ e ∈ C0, ∀ f ∈ C0, union_family_positive e f)
    (hP1 : ∀ e ∈ C1, ∀ f ∈ C1, union_family_positive e f)
    (hP2 : ∀ e ∈ C2, ∀ f ∈ C2, union_family_positive e f)
    (hP3 : ∀ e ∈ C3, ∀ f ∈ C3, union_family_positive e f)
    (hP4 : ∀ e ∈ C4, ∀ f ∈ C4, union_family_positive e f)
    (h01 : ∀ e ∈ C0, ∀ f ∈ C1, union_family_positive e f)
    (h12 : ∀ e ∈ C1, ∀ f ∈ C2, union_family_positive e f)
    (h23 : ∀ e ∈ C2, ∀ f ∈ C3, union_family_positive e f)
    (h34 : ∀ e ∈ C3, ∀ f ∈ C4, union_family_positive e f)
    (h02 : ∀ e ∈ C0, ∀ f ∈ C2, Disjoint e.source f.source)
    (h03 : ∀ e ∈ C0, ∀ f ∈ C3, Disjoint e.source f.source)
    (h04 : ∀ e ∈ C0, ∀ f ∈ C4, Disjoint e.source f.source)
    (h13 : ∀ e ∈ C1, ∀ f ∈ C3, Disjoint e.source f.source)
    (h14 : ∀ e ∈ C1, ∀ f ∈ C4, Disjoint e.source f.source)
    (h24 : ∀ e ∈ C2, ∀ f ∈ C4, Disjoint e.source f.source)
    (hcover : ∀ p : X,
      (∃ e ∈ C0, p ∈ e.source) ∨
      (∃ e ∈ C1, p ∈ e.source) ∨
      (∃ e ∈ C2, p ∈ e.source) ∨
      (∃ e ∈ C3, p ∈ e.source) ∨
      (∃ e ∈ C4, p ∈ e.source)) :
    let C := C0 ∪ C1 ∪ C2 ∪ C3 ∪ C4
    (∀ p : X, ∃ e ∈ C, p ∈ e.source) ∧
    (∀ e ∈ C, e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X) ∧
    (∀ e ∈ C, ∀ f ∈ C, ∀ p : X,
      p ∈ e.source → p ∈ f.source →
      0 < LinearMap.det
        (fderiv ℝ (fun y : Plane => f (e.symm y)) (e p)).toLinearMap) := by
  let C := C0 ∪ C1 ∪ C2 ∪ C3 ∪ C4
  have hmem (e : OpenPartialHomeomorph X Plane) :
      e ∈ C ↔ e ∈ C0 ∨ e ∈ C1 ∨ e ∈ C2 ∨ e ∈ C3 ∨ e ∈ C4 := by
    simp only [C, Set.mem_union, or_assoc]
  have hdisjoint (e f : OpenPartialHomeomorph X Plane)
      (hd : Disjoint e.source f.source) : union_family_positive e f := by
    intro p hpe hpf
    exact (Set.disjoint_left.1 hd hpe hpf).elim
  have hreverse (e f : OpenPartialHomeomorph X Plane)
      (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
      (hf : f ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
      (hp : union_family_positive e f) : union_family_positive f e := by
    intro p hpf hpe
    exact positive_ordered_overlap_reverse e f he hf p hpe hpf (hp p hpe hpf)
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rcases hcover p with h | h | h | h | h
    · rcases h with ⟨e, he, hp⟩
      exact ⟨e, (hmem e).2 (Or.inl he), hp⟩
    · rcases h with ⟨e, he, hp⟩
      exact ⟨e, (hmem e).2 (Or.inr (Or.inl he)), hp⟩
    · rcases h with ⟨e, he, hp⟩
      exact ⟨e, (hmem e).2 (Or.inr (Or.inr (Or.inl he))), hp⟩
    · rcases h with ⟨e, he, hp⟩
      exact ⟨e, (hmem e).2 (Or.inr (Or.inr (Or.inr (Or.inl he)))), hp⟩
    · rcases h with ⟨e, he, hp⟩
      exact ⟨e, (hmem e).2 (Or.inr (Or.inr (Or.inr (Or.inr he)))), hp⟩
  · intro e he
    rcases (hmem e).1 he with he | he | he | he | he
    · exact hM0 e he
    · exact hM1 e he
    · exact hM2 e he
    · exact hM3 e he
    · exact hM4 e he
  · intro e he f hf
    rcases (hmem e).1 he with he | he | he | he | he <;>
      rcases (hmem f).1 hf with hf | hf | hf | hf | hf
    -- C0 -> C0,C1,C2,C3,C4
    · exact hP0 e he f hf
    · exact h01 e he f hf
    · exact hdisjoint e f (h02 e he f hf)
    · exact hdisjoint e f (h03 e he f hf)
    · exact hdisjoint e f (h04 e he f hf)
    -- C1 -> C0,C1,C2,C3,C4
    · exact hreverse f e (hM0 f hf) (hM1 e he) (h01 f hf e he)
    · exact hP1 e he f hf
    · exact h12 e he f hf
    · exact hdisjoint e f (h13 e he f hf)
    · exact hdisjoint e f (h14 e he f hf)
    -- C2 -> C0,C1,C2,C3,C4
    · exact hdisjoint e f (h02 f hf e he).symm
    · exact hreverse f e (hM1 f hf) (hM2 e he) (h12 f hf e he)
    · exact hP2 e he f hf
    · exact h23 e he f hf
    · exact hdisjoint e f (h24 e he f hf)
    -- C3 -> C0,C1,C2,C3,C4
    · exact hdisjoint e f (h03 f hf e he).symm
    · exact hdisjoint e f (h13 f hf e he).symm
    · exact hreverse f e (hM2 f hf) (hM3 e he) (h23 f hf e he)
    · exact hP3 e he f hf
    · exact h34 e he f hf
    -- C4 -> C0,C1,C2,C3,C4
    · exact hdisjoint e f (h04 f hf e he).symm
    · exact hdisjoint e f (h14 f hf e he).symm
    · exact hdisjoint e f (h24 f hf e he).symm
    · exact hreverse f e (hM3 f hf) (hM4 e he) (h34 f hf e he)
    · exact hP4 e he f hf

universe uControlledSeam vControlledSeam

private def ControlledSeamMember
    (S : CompactOrientedSurface.{vControlledSeam})
    (T : TopologicalSpace.Opens ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{uControlledSeam} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{uControlledSeam} ↥K)]
    (G : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, G p ∈ K)
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4))
    (a epsilon : ℝ)
    (chi : OpenPartialHomeomorph (ULift.{uControlledSeam} ↥K) Plane) : Prop :=
  ∃ (base : Circle × ↥T) (delta phase : ℝ)
    (raw : OpenPartialHomeomorph (ULift.{uControlledSeam} ↥K) Plane),
    0 < delta ∧ (phase = 1 ∨ phase = -1) ∧
    (∀ theta : ℝ, |theta| < delta →
      base.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) base.1).source ∧
        0 < phase * deriv (nativeCircleChartClock base.1) theta) ∧
    raw.target = seam_plane_to_native_model ⁻¹'
      (extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).target ∧
    (∀ x : Plane, (raw.symm x).down.val = G
      ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) base).symm (seam_plane_to_native_model x))) ∧
    raw ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{uControlledSeam} ↥K) ∧
    let U : Set (ULift.{uControlledSeam} ↥K) :=
      (fun p : Circle × ↥T =>
        (ULift.up (⟨G p, hmem p⟩ : ↥K) : ULift.{uControlledSeam} ↥K)) ''
        (((fun theta : ℝ => base.1 * Circle.exp theta) '' Ioo (-delta) delta) ×ˢ univ)
    chi.source = raw.source ∩ U ∧
    chi.target = familyReflection (epsilon * phase) ⁻¹'
      (raw.target ∩ raw.symm ⁻¹' U) ∧
    (∀ x : Plane, chi.symm x = raw.symm (familyReflection (epsilon * phase) x)) ∧
    chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{uControlledSeam} ↥K) ∧
    ∀ cap : OpenPartialHomeomorph (ULift.{uControlledSeam} ↥K) Plane,
      CapMember S K i a cap →
      ∀ y ∈ (chi.symm.trans cap).source,
        0 < LinearMap.det (fderiv ℝ (chi.symm.trans cap) y).toLinearMap

/-- Forget only the extra retained information. All CircleMember witnesses here
are the SAME witnesses unpacked from the strong certificate. -/
private theorem controlled_seam_member_to_circle_member
    (S : CompactOrientedSurface.{vControlledSeam})
    (T : TopologicalSpace.Opens ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    [ChartedSpace Plane (ULift.{uControlledSeam} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{uControlledSeam} ↥K)]
    (G : Circle × ↥T → EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ p : Circle × ↥T, G p ∈ K)
    (i : S.core.carrier → EuclideanSpace ℝ (Fin 4))
    (a epsilon : ℝ)
    (chi : OpenPartialHomeomorph (ULift.{uControlledSeam} ↥K) Plane)
    (hstrong : ControlledSeamMember S T K G hmem i a epsilon chi) :
    CircleMember T K G hmem epsilon chi := by
  rcases hstrong with
    ⟨base, delta, phase, raw, hdelta, hphase, hclock,
      hrawTarget, hrawInverse, hrawMax, hrest⟩
  dsimp only at hrest
  rcases hrest with ⟨hsource, htarget, hinverse, hmax, hcapEdge⟩
  refine ⟨base, delta, phase, raw, hdelta, hphase, hclock,
    hrawTarget, ?_, hrawMax, hsource, htarget, ?_, hmax⟩
  · intro x hx
    simpa only [familyNativeParameter] using hrawInverse x
  · intro x hx
    exact hinverse x


end KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly


open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly
set_option autoImplicit false



set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem original_slice_actual_oriented_cover
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let bcS := core_boundary_conditions w.surface.core
  let epsF := collarWidth fF bcF
  let epsS := collarWidth fS bcS
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
      (OrientedSphereChart.embedding (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z) : E4)) ∧
    ∃ (aF aS : ℝ), 0 < aF ∧ aF < epsF ∧ 0 < aS ∧ aS < epsS ∧
    ∃ H : Circle × ℝ → E4,
      ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E4) ∞ H ∧
      Injective H ∧
      (∀ p : Circle × ℝ,
        Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E4) H p)) ∧
      let A := Circle × ↥(Icc (-1 : ℝ) 1)
      let F : A → E4 := fun p => H (p.1, p.2.val)
      let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
      let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
      let qF : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := SF.core.carrier) := fun z =>
        ⟨SF.boundary.map z, by rw [← SF.boundary.wholeBoundary]; exact ⟨z, rfl⟩⟩
      let qS : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := w.surface.core.carrier) := fun z =>
        ⟨w.surface.boundary.map (e z), by
          rw [← w.surface.boundary.wholeBoundary]; exact ⟨e z, rfl⟩⟩
      IsCompact (univ : Set A) ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F ∧
      _root_.Topology.IsEmbedding F ∧
      (∀ p : A, Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p)) ∧
      (∀ z : Circle, F (z, ⟨-1, le_rfl, by norm_num⟩) =
        iS (curve fS bcS (qS z, aS))) ∧
      (∀ z : Circle, F (z, ⟨1, by norm_num, le_rfl⟩) =
        iF (curve fF bcF (qF z, aF))) ∧
      (∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : SF.core.carrier),
        F (z, r) = iF p ↔ r.val = 1 ∧ p = curve fF bcF (qF z, aF)) ∧
      (∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : w.surface.core.carrier),
        F (z, r) = iS p ↔ r.val = -1 ∧ p = curve fS bcS (qS z, aS)) ∧
      let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
      let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
      let K : Set E4 := (iF '' RF ∪ range F) ∪ iS '' RS
      let Kminus := iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1/2 : ℝ)}
      let Kplus := iF '' RF ∪ F '' {p : A | (1/2 : ℝ) ≤ p.2.val}
      let Sigma : Type u := ULift.{u} ↥K
      let iSigma : Sigma → E4 := fun p => p.down.val
      let jF : ULift.{u} ↥RF → Sigma := fun p =>
        ULift.up (⟨iF p.down.val,
          Or.inl (Or.inl ⟨p.down.val, p.down.property, rfl⟩)⟩ : ↥K)
      let jS : ↥RS → Sigma := fun p =>
        ULift.up (⟨iS p.val, Or.inr ⟨p.val, p.property, rfl⟩⟩ : ↥K)
      let jA : ULift.{u} A → Sigma := fun p =>
        ULift.up (⟨F p.down, Or.inl (Or.inr ⟨p.down, rfl⟩)⟩ : ↥K)
      let Vphys : Set Sigma := {p | iSigma p ∉ Kplus}
      IsCompact K ∧ IsCompact Kminus ∧ IsCompact Kplus ∧ Disjoint Kminus Kplus ∧
      CompactSpace Sigma ∧ _root_.Topology.IsEmbedding iSigma ∧
      _root_.Topology.IsEmbedding jF ∧ _root_.Topology.IsEmbedding jS ∧
      _root_.Topology.IsEmbedding jA ∧
      (∀ p : ULift.{u} ↥RF, iSigma (jF p) = iF p.down.val) ∧
      (∀ p : ↥RS, iSigma (jS p) = iS p.val) ∧
      (∀ p : ULift.{u} A, iSigma (jA p) = F p.down) ∧
      ∃ cSigma : ChartedSpace Plane Sigma,
        letI : ChartedSpace Plane Sigma := cSigma
        ∃ hM : IsManifold (𝓡 2) ∞ Sigma,
          letI : IsManifold (𝓡 2) ∞ Sigma := hM
          (∀ d ∈ atlas Plane Sigma, ∀ y ∈ d.target,
            ContDiffAt ℝ ∞ (fun z : Plane => iSigma (d.symm z)) y ∧
              Injective (fderiv ℝ (fun z : Plane => iSigma (d.symm z)) y)) ∧
          ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ iSigma ∧
          (∀ p : Sigma, Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) iSigma p)) ∧
          ∃ jFcont : C(ULift.{u} ↥RF, Sigma),
            (∀ p : ULift.{u} ↥RF, jFcont p = jF p) ∧
            (HasClassicalGenus w.surface.core 0 →
              Subsingleton (SurfaceHomology.H1Q.{u} ↥Vphys) ∧
              Function.Surjective
                (SurfaceHomology.H1Functor.{u}.map (TopCat.ofHom jFcont)).hom) ∧
            let i0 : C(↥RF, SF.core.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
            ∃ EF : SurfaceHomology.H1Q.{u} (ULift.{u} ↥RF) ≃ₗ[ℚ]
                SurfaceHomology.H1Q.{0} SF.core.carrier,
              EF.toLinearMap =
                (SurfaceHomology.H1Functor.{0}.map (TopCat.ofHom i0)).hom.comp
                  (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥RF).toLinearMap ∧
              let TF : SurfaceHomology.H1Q.{0} SF.core.carrier →ₗ[ℚ]
                  SurfaceHomology.H1Q.{u} Sigma :=
                (SurfaceHomology.H1Functor.{u}.map
                  (TopCat.ofHom jFcont)).hom.comp EF.symm.toLinearMap
              (∀ c : SurfaceHomology.H1Q.{u} (ULift.{u} ↥RF),
                TF (EF c) = (SurfaceHomology.H1Functor.{u}.map
                  (TopCat.ofHom jFcont)).hom c) ∧
              (HasClassicalGenus w.surface.core 0 →
                Function.Surjective TF ∧
                FiniteDimensional ℚ (SurfaceHomology.H1Q.{u} Sigma) ∧
                Module.finrank ℚ (SurfaceHomology.H1Q.{u} Sigma) ≤ 2) ∧
              ∃ C : Set (OpenPartialHomeomorph Sigma Plane),
                (∀ p : Sigma, ∃ chi ∈ C, p ∈ chi.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma ∧
                (∀ chi ∈ C, ∀ psi ∈ C,
                  ∀ y ∈ (chi.symm.trans psi).source,
                    0 < LinearMap.det (fderiv ℝ (chi.symm.trans psi) y).toLinearMap) := by
  classical
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let bcS := core_boundary_conditions w.surface.core
  have hPacket := @Task0304OriginalSliceActualOriginalFH1Connector.original_slice_actual_original_f_h1_connector.{u} m hm h2 w
  rcases hPacket with ⟨Kprime,v,e,hBoundary,B,_,_,hNeckPacket⟩
  rcases hNeckPacket with
    ⟨_, _, _, _, _,
     U, _, _, _,
     delta, _, _, _,
     _, _, _,
     _, _, _, _,
     V0, _, _, _, _,
     Vg, _, _, _, _, _,
     _,
     tau, _, _, _, _,
     c, _, _, _, _,
     _, _, _,
     _, _, _, _,
     cF, cS, _, _, _,
     hH_smooth, hH_injective, hH_deriv_inj,
     hA_compact, hF_smooth, hF_embed, hF_deriv_inj,
     hF_minus, hF_plus, haS_pos, haF_pos, hF_intersectS, hF_intersectF, hSPacket,hFPacket,hPacketTail⟩
  rcases hSPacket with
    ⟨eta0S, heta0S_pos, heta0S_lt_aS, heta0S_lt_epsS_sub_aS,
      D, hD_value, hD_fS, _, etaS, hetaS, hetaS_lt_eta0S,
      VS, _, hVS_sub, rhoS, hrhoS_zero, _, hrhoS_sign,
      hGS_smooth, hGS_injective, hGS_deriv_inj,
      hGS_equals_iS_nonneg, hGS_equals_F_nonpos,
      hmemS, hGS_openEmbedding, _, _, _⟩
  rcases hFPacket with ⟨eta0F, hFStripEta0Properties⟩
  have heta0F_pos := hFStripEta0Properties.1
  have hFStripAfterEta0Pos := hFStripEta0Properties.2
  have heta0F_lt_aF := hFStripAfterEta0Pos.1
  have hFStripAfterEta0A := hFStripAfterEta0Pos.2
  have heta0F_lt_epsF_sub_aF := hFStripAfterEta0A.1
  rcases hFStripAfterEta0A.2 with ⟨DF, hFStripDFProperties⟩
  have hDF_value := hFStripDFProperties.1
  have hFStripAfterDFValue := hFStripDFProperties.2
  have hDF_fF := hFStripAfterDFValue.1
  have hFStripAfterDFF := hFStripAfterDFValue.2
  rcases hFStripAfterDFF.2 with ⟨etaF, hFStripEtaProofWitness⟩
  rcases hFStripEtaProofWitness with ⟨hetaF, hFStripEtaLtWitness⟩
  rcases hFStripEtaLtWitness with ⟨hetaF_lt_eta0F, hFStripVFWitness⟩
  rcases hFStripVFWitness with ⟨VF, hFStripVFProperties⟩
  have hFStripAfterVFEndpoint := hFStripVFProperties.2
  have hVF_sub := hFStripAfterVFEndpoint.1
  rcases hFStripAfterVFEndpoint.2 with ⟨rhoF, hFStripRhoProperties⟩
  have hrhoF_zero := hFStripRhoProperties.1
  have hFStripAfterRhoZero := hFStripRhoProperties.2
  have hFStripAfterRhoValue := hFStripAfterRhoZero.2
  have hrhoF_sign := hFStripAfterRhoValue.1
  have hFStripGFProperties := hFStripAfterRhoValue.2
  have hGF_smooth := hFStripGFProperties.1
  have hFStripAfterGFSmooth := hFStripGFProperties.2
  have hGF_injective := hFStripAfterGFSmooth.1
  have hFStripAfterGFInjective := hFStripAfterGFSmooth.2
  have hGF_deriv_inj := hFStripAfterGFInjective.1
  have hFStripAfterGFDeriv := hFStripAfterGFInjective.2
  have hGF_equals_iF_nonneg := hFStripAfterGFDeriv.1
  have hFStripAfterGFNonneg := hFStripAfterGFDeriv.2
  have hGF_equals_F_nonpos := hFStripAfterGFNonneg.1
  rcases hFStripAfterGFNonneg.2 with ⟨hmemF, hFStripAfterMem⟩
  have hGF_openEmbedding := hFStripAfterMem.1
  rcases hPacketTail with
    ⟨hK_compact, hKminus_compact, hKplus_compact, hKminus_Kplus_disjoint,
     hSigma_compact, hActualiSigma_embed, hActualjF_embed, hActualjS_embed,
     hActualjA_embed, hActualiSigma_jF, hActualiSigma_jS, hActualiSigma_jA,
     _, _, _, _,
     _, _, _,
     _, _, _, _,
     incF, retF, _, _,
     incS, retS, _, _,
     actualjFcont, hactualjFcont_val, hGenus0H1Cover,
     EF, hEF_eq, hTF_EF, hGenus0TF⟩

  let epsF := collarWidth fF bcF
  let epsS := collarWidth fS bcS
  letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
  letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  -- The exact retained types are definitionally:
  --   cF : ℝ → IF
  --   cS : ℝ → IS
  -- and hcF_val / hcS_val relate these SAME maps to (c r).1 / (c r).2.
  let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
  let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
  let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
    ⟨SF.boundary.map z, by
      rw [← SF.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
    ⟨w.surface.boundary.map (e z), by
      rw [← w.surface.boundary.wholeBoundary]
      exact ⟨e z, rfl⟩⟩
  let CF : Circle → ℝ → E4 := fun z t =>
    (FF.embedding (curve fF bcF (qF z, t)) : E4)
  let CS : Circle → ℝ → E4 := fun z t =>
    v.embedding (curve fS bcS (qS z, t))
  let q : Circle → E4 := fun z =>
    OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
  let N : Circle → E4 := fun z =>
    fderiv ℝ OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
      (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveUnitNormal m hm (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
  let AF : Circle → E4 := fun z =>
    let pF := SF.boundary.map z
    mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
      pF (KnotHolonomy.Geometry.SurfaceOuterCollarField.normalizedInwardField fF bcF pF)
  let AS : Circle → E4 := fun z =>
    let pS := w.surface.boundary.map (e z)
    mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
      pS (KnotHolonomy.Geometry.SurfaceOuterCollarField.normalizedInwardField fS bcS pS)
  let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
    CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1

  let H : Circle × ℝ → E4 := fun p =>
    J (p.1, (0, (cF p.2, cS p.2)))
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
  let F : A → E4 := fun p => H (p.1, p.2.val)
  let minusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
    ⟨-1, le_rfl, by norm_num⟩
  let plusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
    ⟨1, by norm_num, le_rfl⟩
  let aF : ℝ := (cF 1).val
  let aS : ℝ := (cS (-1)).val
  let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
  let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
  let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
  let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
  let K : Set E4 := (iF '' RF ∪ Set.range F) ∪ iS '' RS

  -- S-side chart: D and rhoS are retained witnesses, not new choices.
  -- T0S/U0S/TS/liftS/GS are renamed versions of original T0/U0/T/lift/G.
  let T0S : TopologicalSpace.Opens ℝ :=
    ⟨Set.Ioo (-eta0S) eta0S, isOpen_Ioo⟩
  let U0S : TopologicalSpace.Opens w.surface.core.carrier :=
    ⟨{p | |(1 - fS p) - aS| < eta0S},
      isOpen_lt
        (((continuous_const.sub fS.contMDiff.continuous).sub continuous_const).abs)
        continuous_const⟩
  let TS : TopologicalSpace.Opens ℝ :=
    ⟨Set.Ioo (-etaS) etaS, isOpen_Ioo⟩
  let liftS : ↥TS → ↥T0S := fun s => ⟨s.val, by
    obtain ⟨hslo, hshi⟩ := s.property
    constructor <;> linarith⟩
  let GS : Circle × ↥TS → E4 := fun p =>
    H (p.1, (rhoS p.2 : ℝ))

  -- F-side chart: DF and rhoF are retained witnesses, not new choices.
  -- TchartF avoids shadowing the final H1 linear map named TF.
  let T0F : TopologicalSpace.Opens ℝ :=
    ⟨Set.Ioo (-eta0F) eta0F, isOpen_Ioo⟩
  let U0F : TopologicalSpace.Opens SF.core.carrier :=
    ⟨{p | |(1 - fF p) - aF| < eta0F},
      isOpen_lt
        (((continuous_const.sub fF.contMDiff.continuous).sub continuous_const).abs)
        continuous_const⟩
  let TchartF : TopologicalSpace.Opens ℝ :=
    ⟨Set.Ioo (-etaF) etaF, isOpen_Ioo⟩
  let liftF : ↥TchartF → ↥T0F := fun s => ⟨s.val, by
    obtain ⟨hslo, hshi⟩ := s.property
    constructor <;> linarith⟩
  let GF : Circle × ↥TchartF → E4 := fun p =>
    H (p.1, (rhoF p.2 : ℝ))

  change ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E4) ∞ GF at hGF_smooth
  change (∀ p : Circle × ↥TchartF,
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E4) GF p)) at hGF_deriv_inj
  change ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E4) ∞ GS at hGS_smooth
  change (∀ p : Circle × ↥TS,
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E4) GS p)) at hGS_deriv_inj

  -- These are the original actual geometric carrier and maps.
  -- Safe public target calls them Sigma/iSigma/jF/jS/jA (Σ/iΣ in prose).
  let Kminus : Set E4 :=
    iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1 / 2 : ℝ)}
  let Kplus : Set E4 :=
    iF '' RF ∪ F '' {p : A | (1 / 2 : ℝ) ≤ p.2.val}
  let Sigma : Type u := ULift.{u} ↥K
  let iSigma : Sigma → E4 := fun p => p.down.val
  let jF : ULift.{u} ↥RF → Sigma := fun p =>
    ULift.up (⟨iF p.down.val,
      Or.inl (Or.inl ⟨p.down.val, p.down.property, rfl⟩)⟩ : ↥K)
  let jS : ↥RS → Sigma := fun p =>
    ULift.up (⟨iS p.val, Or.inr ⟨p.val, p.property, rfl⟩⟩ : ↥K)
  let jA : ULift.{u} A → Sigma := fun p =>
    ULift.up (⟨F p.down, Or.inl (Or.inr ⟨p.down, rfl⟩)⟩ : ↥K)
  let Uphys : Set Sigma := {p | iSigma p ∉ Kminus}
  let Vphys : Set Sigma := {p | iSigma p ∉ Kplus}

  have hiF : _root_.Topology.IsEmbedding iF := by
    exact (_root_.Topology.IsEmbedding.subtypeVal).comp FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding iS := by
    exact v.embedding.isEmbedding

  have hRF_closed : IsClosed RF :=
    isClosed_le fF.contMDiff.continuous continuous_const
  have hRS_closed : IsClosed RS :=
    isClosed_le fS.contMDiff.continuous continuous_const
  have hRF_compact : IsCompact RF := hRF_closed.isCompact
  have hRS_compact : IsCompact RS := hRS_closed.isCompact
  have hCapF_compact : IsCompact (iF '' RF) :=
    hRF_compact.image hiF.continuous
  have hCapS_compact : IsCompact (iS '' RS) :=
    hRS_compact.image hiS.continuous
  have hCapF_closed : IsClosed (iF '' RF) := hCapF_compact.isClosed
  have hCapS_closed : IsClosed (iS '' RS) := hCapS_compact.isClosed
  have hRangeF_compact : IsCompact (Set.range F) := by
    simpa only [Set.image_univ] using hA_compact.image hF_smooth.continuous
  have hRangeF_closed : IsClosed (Set.range F) := hRangeF_compact.isClosed
  have hCaps_disjoint : Disjoint (iF '' RF) (iS '' RS) := by
    exact hKminus_Kplus_disjoint.symm.mono
      (by
        intro z hz
        exact Or.inl hz)
      (by
        intro z hz
        exact Or.inl hz)

  -- These are existing coordinate-zero points, not newly selected charts.
  let zero0F : ↥T0F := ⟨0, by
    constructor <;> linarith only [heta0F_pos]⟩
  let zero0S : ↥T0S := ⟨0, by
    constructor <;> linarith only [heta0S_pos]⟩
  -- Obtain the cut levels from the SAME DF/D value fields at zero.
  -- No separate curve_value theorem or reconstructed collar is used.
  have hcurveF_level (z : Circle) :
      fF (curve fF bcF (qF z, aF)) = 1 - aF := by
    have hlevel := hDF_fF (z, zero0F)
    rw [hDF_value] at hlevel
    simpa only [zero0F, add_zero] using hlevel
  have hcurveS_level (z : Circle) :
      fS (curve fS bcS (qS z, aS)) = 1 - aS := by
    have hlevel := hD_fS (z, zero0S)
    rw [hD_value] at hlevel
    simpa only [zero0S, add_zero] using hlevel

  have hF_intersectF_level :
      ∀ (p : A) (x : SF.core.carrier), F p = iF x →
        p.2.val = 1 ∧ fF x = 1 - aF := by
    intro p x hpx
    obtain ⟨hr, hx⟩ := (hF_intersectF p.1 p.2 x).mp hpx
    refine ⟨hr, ?_⟩
    rw [hx]
    exact hcurveF_level p.1
  have hF_intersectS_level :
      ∀ (p : A) (y : w.surface.core.carrier), F p = iS y →
        p.2.val = -1 ∧ fS y = 1 - aS := by
    intro p y hpy
    obtain ⟨hr, hy⟩ := (hF_intersectS p.1 p.2 y).mp hpy
    refine ⟨hr, ?_⟩
    rw [hy]
    exact hcurveS_level p.1

  have hCutF :
      ∀ x : SF.core.carrier, fF x = 1 - aF →
        iF x ∈ Set.range GF ∧ iF x ∈ Set.range F := by
    exact
      KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse.same_packet_same_cut_inverse_capture
        fF aF eta0F etaF heta0F_pos hetaF
        DF.toEquiv hDF_fF liftF (by intro s; rfl) iF GF F
        hGF_equals_iF_nonneg
        (by
          intro p hp
          obtain ⟨r, hr, heq⟩ := hGF_equals_F_nonpos p hp
          exact ⟨r, heq⟩)
  have hCutS :
      ∀ y : w.surface.core.carrier, fS y = 1 - aS →
        iS y ∈ Set.range GS ∧ iS y ∈ Set.range F := by
    exact
      KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse.same_packet_same_cut_inverse_capture
        fS aS eta0S etaS heta0S_pos hetaS
        D.toEquiv hD_fS liftS (by intro s; rfl) iS GS F
        hGS_equals_iS_nonneg
        (by
          intro p hp
          obtain ⟨r, hr, heq⟩ := hGS_equals_F_nonpos p hp
          exact ⟨r, heq⟩)

  have hEndF :
      ∀ p : A, p.2.val = 1 →
        F p ∈ Set.range GF ∧ F p ∈ iF '' RF := by
    rintro ⟨z, r⟩ hr
    have hr' : r = plusEndpoint := Subtype.ext hr
    subst r
    have hend :
        F (z, plusEndpoint) = iF (curve fF bcF (qF z, aF)) := hF_plus z
    constructor
    · rw [hend]
      exact (hCutF _ (hcurveF_level z)).1
    · exact ⟨curve fF bcF (qF z, aF), (hcurveF_level z).le, hend.symm⟩
  have hEndS :
      ∀ p : A, p.2.val = -1 →
        F p ∈ Set.range GS ∧ F p ∈ iS '' RS := by
    rintro ⟨z, r⟩ hr
    have hr' : r = minusEndpoint := Subtype.ext hr
    subst r
    have hend :
        F (z, minusEndpoint) = iS (curve fS bcS (qS z, aS)) := hF_minus z
    constructor
    · rw [hend]
      exact (hCutS _ (hcurveS_level z)).1
    · exact ⟨curve fS bcS (qS z, aS), (hcurveS_level z).le, hend.symm⟩

  let FI : Set SF.core.carrier := {x | fF x < 1 - aF}
  let SI : Set w.surface.core.carrier := {y | fS y < 1 - aS}
  let AI : Set A := {p | -1 < p.2.val ∧ p.2.val < 1}

  -- Exactly one literal-cover application.
  -- Important: this result is on the unlifted subtype ↥K.
  rcases
      KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse.same_packet_literal_interior_cover
        fF fS (1 - aF) (1 - aS) iF iS F GS GF
        hiF hiS hF_embed hCapF_closed hCapS_closed hRangeF_closed
        hCaps_disjoint hF_intersectF_level hF_intersectS_level hCutF hCutS hEndF hEndS hmemS hmemF with
    ⟨hmemFI, hmemSI, hmemAI, hFI_openEmbedding, hSI_openEmbedding, hAI_openEmbedding, hPhysicalFiveCover⟩

  -- Definitional aliases for those exact result maps; no further theorem call.
  let jGS0 : Circle × ↥TS → ↥K := fun p => ⟨GS p, hmemS p⟩
  let jGF0 : Circle × ↥TchartF → ↥K := fun p => ⟨GF p, hmemF p⟩
  let jFI0 : ↥FI → ↥K := fun p => ⟨iF p.val, hmemFI p⟩
  let jSI0 : ↥SI → ↥K := fun p => ⟨iS p.val, hmemSI p⟩
  let jAI0 : ↥AI → ↥K := fun p => ⟨F p.val, hmemAI p⟩

-- The retained output types are definitionally:
-- hmemFI : ∀ p : ↥FI, iF p.val ∈ K
-- hmemSI : ∀ p : ↥SI, iS p.val ∈ K
-- hmemAI : ∀ p : ↥AI, F p.val ∈ K
-- hFI_openEmbedding : Topology.IsOpenEmbedding jFI0
-- hSI_openEmbedding : Topology.IsOpenEmbedding jSI0
-- hAI_openEmbedding : Topology.IsOpenEmbedding jAI0
-- hPhysicalFiveCover :
--   ((Set.range jGS0 ∪ Set.range jGF0) ∪
--     ((Set.range jFI0 ∪ Set.range jSI0) ∪ Set.range jAI0)) = Set.univ
-- Sigma remains the SAME ULift.{u} ↥K from the prefix. Transport of these
-- maps/cover to Sigma has not been claimed or silently substituted here.
--
-- Type evidence only; no original proof body was re-read:
-- * OriginalSliceLiteralUnionInteriorCover:58–70
--   same_cut_inverse_capture public alias source TYPE:
--   f,a,eta0,eta, positivity,D.toEquiv,hvalue,lift/hlift,i,G,F,hret,hann.
-- * SamePacketExistingGeometryReuse preserves that exact existing type.
-- * OriginalSliceLiteralUnionInteriorCover:101–135 literal_interior_cover TYPE.
-- * OriginalFH1Connector public header 191–205 endpoints/intersection iff fields;
--   218–221 and 254–259 D/DF value + f-value + cut fields;
--   307–309 actual compactness/disjointness; 243/284 actual hmemS/hmemF.
-- * SurfaceGenus:28–45 CompactSurfaceCore compact instance;
--   71–81 actual embedding field TYPES.
-- * TauCeti SmoothEmbedding.Basic:134 isEmbedding API; Diffeomorph:82 toEquiv.
-- * Primary Mathlib APIs used: isClosed_le, IsClosed.isCompact, IsCompact.image,
--   IsCompact.isClosed, IsEmbedding.comp/continuous, Set.image_univ.
--
-- Remaining validation boundary: this is an uncompiled append-only candidate.
-- Alias definitional alignment, coercions of D.toEquiv, and rcases output
-- normalization require the parent's actual Lean check. There is no unresolved
-- This fragment does not add any mathematical input hypothesis.

  have haF_width : aF < epsF := by linarith
  have haS_width : aS < epsS := by linarith
  obtain ⟨hCapFPhysical, hCapSPhysical⟩ :=
    Task0304CapOpenEmbeddingApplication.given_one_packet_strict_cap_recharts_on_same_sigma
      m hm h2 w Kprime v e aF aS haF_pos haS_pos TchartF TS F GF GS
      hF_embed hKminus_Kplus_disjoint hF_intersectF_level hF_intersectS_level
      hCutF hCutS hEndF hEndS hmemS hmemF
  have hGoodPhysicalCover : ∀ s : Sigma,
      ∃ raw : OpenPartialHomeomorph Sigma Plane,
        s ∈ raw.source ∧ ∀ q ∈ raw.target,
          ContDiffAt ℝ ∞ (fun z : Plane => iSigma (raw.symm z)) q ∧
            Injective (fderiv ℝ (fun z : Plane => iSigma (raw.symm z)) q) := by
    intro s
    have hscover : s.down ∈
        ((range jGS0 ∪ range jGF0) ∪
          ((range jFI0 ∪ range jSI0) ∪ range jAI0)) := by
      rw [hPhysicalFiveCover]
      trivial
    rcases hscover with (⟨p,hp⟩ | ⟨p,hp⟩) | ((⟨p,hp⟩ | ⟨p,hp⟩) | ⟨p,hp⟩)
    · obtain ⟨raw, ht, hi, hc, hg⟩ := actual_raw_seam_good
        etaS K GS hmemS hGS_openEmbedding hGS_smooth hGS_deriv_inj p
      have hs : (ULift.up (⟨GS p,hmemS p⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        exact hp
      exact ⟨raw, hs ▸ hc, hg⟩
    · obtain ⟨raw, ht, hi, hc, hg⟩ := actual_raw_seam_good
        etaF K GF hmemF hGF_openEmbedding hGF_smooth hGF_deriv_inj p
      have hs : (ULift.up (⟨GF p,hmemF p⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        exact hp
      exact ⟨raw, hs ▸ hc, hg⟩
    · obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
          ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
        cap_family_raw_point_supply SF (Diffeomorph.refl (𝓡 1) Circle ∞)
          aF haF_pos haF_width K iF hCapFPhysical p.val p.property
      have hs : (ULift.up (⟨iF p.val,hmem⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        apply Subtype.val_injective
        exact congrArg Subtype.val hp
      exact ⟨raw, hs ▸ hcenter, hgood⟩
    · obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
          ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
        cap_family_raw_point_supply w.surface e
          aS haS_pos haS_width K iS hCapSPhysical p.val p.property
      have hs : (ULift.up (⟨iS p.val,hmem⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        apply Subtype.val_injective
        exact congrArg Subtype.val hp
      exact ⟨raw, hs ▸ hcenter, hgood⟩
    · obtain ⟨raw,hcenter,hgood⟩ := actual_annulus_raw_good K F
        hF_smooth hF_deriv_inj hmemAI hAI_openEmbedding p
      have hs : (ULift.up (⟨F p.val,hmemAI p⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        exact hp
      exact ⟨raw, hs ▸ hcenter, hgood⟩
  obtain ⟨cSigma, hM, hAtlas⟩ :=
    Task0304PhysicalCoverOrdinaryManifold.physical_cover_ordinary_manifold
      iSigma hActualiSigma_embed hGoodPhysicalCover
  letI : ChartedSpace Plane Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ Sigma := hM
  obtain ⟨hiSigma_smooth, hiSigma_immersion⟩ :=
    Task0304PhysicalAtlasImmersion.physical_atlas_smooth_immersion
      iSigma hActualiSigma_embed (fun p q hq => hAtlas _ (chart_mem_atlas Plane p) q hq)
  -- Next: choose each ORIGINAL global seam sign once and construct the five families.
  let eF_seam : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    Diffeomorph.refl (𝓡 1) Circle ∞
  let qF_seam : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := SF.core.carrier) := fun z =>
    ⟨SF.boundary.map z, by
      rw [← SF.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  let qS_seam : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := w.surface.core.carrier) := fun z =>
    ⟨w.surface.boundary.map (e z), by
      rw [← w.surface.boundary.wholeBoundary]
      exact ⟨e z, rfl⟩⟩

  have hetaF_lt_aF : etaF < aF :=
    lt_trans hetaF_lt_eta0F heta0F_lt_aF
  have hetaF_lt_width_sub_aF : etaF < epsF - aF :=
    lt_trans hetaF_lt_eta0F heta0F_lt_epsF_sub_aF
  have hetaS_lt_aS : etaS < aS :=
    lt_trans hetaS_lt_eta0S heta0S_lt_aS
  have hetaS_lt_width_sub_aS : etaS < epsS - aS :=
    lt_trans hetaS_lt_eta0S heta0S_lt_epsS_sub_aS

  have hEndpointF_seam :
      ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : SF.core.carrier),
        F (z, r) = iF p → p = curve fF bcF (qF_seam z, aF) := by
    intro z r p h
    simpa only [qF_seam] using ((hF_intersectF z r p).mp h).2
  have hEndpointS_seam :
      ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : w.surface.core.carrier),
        F (z, r) = iS p → p = curve fS bcS (qS_seam z, aS) := by
    intro z r p h
    simpa only [qS_seam] using ((hF_intersectS z r p).mp h).2

  have hGF_positive :
      ∀ p : Circle × ↥TchartF, 0 ≤ p.2.val →
        GF p = iF (curve fF bcF (qF_seam p.1, aF + p.2.val)) := by
    intro p hp
    have h := hGF_equals_iF_nonneg p hp
    rw [hDF_value] at h
    simpa only [qF_seam] using h
  have hGS_positive :
      ∀ p : Circle × ↥TS, 0 ≤ p.2.val →
        GS p = iS (curve fS bcS (qS_seam p.1, aS + p.2.val)) := by
    intro p hp
    have h := hGS_equals_iS_nonneg p hp
    rw [hD_value] at h
    simpa only [qS_seam] using h
  have hNegativeF_seam :
      ∀ p : Circle × ↥TchartF, p.2.val ≤ 0 →
        ∃ r : ↥(Icc (-1 : ℝ) 1), GF p = F (p.1, r) := by
    intro p hp
    obtain ⟨r, hrho, hvalue⟩ := hGF_equals_F_nonpos p hp
    exact ⟨r, hvalue⟩
  have hNegativeS_seam :
      ∀ p : Circle × ↥TS, p.2.val ≤ 0 →
        ∃ r : ↥(Icc (-1 : ℝ) 1), GS p = F (p.1, r) := by
    intro p hp
    obtain ⟨r, hrho, hvalue⟩ := hGS_equals_F_nonpos p hp
    exact ⟨r, hvalue⟩

  obtain ⟨epsilonF, hepsilonF, hSelectedF⟩ :=
    Task0304ControlledSeamFamily.controlled_seam_family.{u, 0} SF eF_seam
  obtain ⟨epsilonS, hepsilonS, hSelectedS⟩ :=
    Task0304ControlledSeamFamily.controlled_seam_family.{u, u} w.surface e

  let C_GF : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | ControlledSeamMember SF TchartF K GF hmemF iF aF epsilonF chi}
  let C_GS0 : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | ControlledSeamMember w.surface TS K GS hmemS iS aS epsilonS chi}

  have hC_GF_point_cover :
      ∀ p0 : Circle × ↥TchartF,
        ∃ chi ∈ C_GF,
          (ULift.up (⟨GF p0, hmemF p0⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p0
    obtain ⟨raw, hrawTarget, hrawInverse, hrawCenter, hrawMax⟩ :=
      actual_raw_seam_maximal etaF K hAtlas GF hmemF hGF_openEmbedding
        hGF_smooth hGF_deriv_inj p0
    obtain ⟨deltaChi, hdeltaChi, phaseChi, hphaseChi, hclockChi, hSelectedRest⟩ :=
      hSelectedF K iF hiF.injective etaF aF hetaF hetaF_lt_aF hetaF_lt_width_sub_aF
        F hEndpointF_seam GF hmemF hGF_openEmbedding hGF_positive hNegativeF_seam p0 raw hrawTarget hrawInverse hrawCenter hrawMax
    obtain ⟨chi, hsourceChi, hcenterChi, hinverseChi, htargetChi, hmaxChi, hcapEdge⟩ :=
      hSelectedRest
    have hcapEdges :
        ∀ cap : OpenPartialHomeomorph Sigma Plane,
          CapMember SF K iF aF cap →
          ∀ y ∈ (chi.symm.trans cap).source,
            0 < LinearMap.det (fderiv ℝ (chi.symm.trans cap) y).toLinearMap := by
      intro cap hcap y hy
      rcases hcap with
        ⟨param, E, hE, hsmooth, hcontain, hpositiveParam, hstrict,
          hcapTarget, hcapInverse, hcapGood, hcapMax⟩
      have htargetSubset : cap.target ⊆ param.target := by
        intro x hx
        simpa only [hcapTarget] using hx
      change y ∈ chi.target ∧ chi.symm y ∈ cap.source at hy
      exact hcapEdge param hsmooth E hE hcontain hpositiveParam hstrict
        cap htargetSubset hcapInverse hcapMax y hy.1 hy.2
    have hstrong : ControlledSeamMember SF TchartF K GF hmemF iF aF epsilonF chi := by
      refine ⟨p0, deltaChi, phaseChi, raw, hdeltaChi, hphaseChi, ?_, hrawTarget,
        ?_, hrawMax, hsourceChi, ?_, ?_, hmaxChi, hcapEdges⟩
      · exact hclockChi
      · intro x
        exact hrawInverse x
      · exact htargetChi
      · intro x
        exact hinverseChi x
    exact ⟨chi, hstrong, hcenterChi⟩
  have hC_GS0_point_cover :
      ∀ p0 : Circle × ↥TS,
        ∃ chi ∈ C_GS0,
          (ULift.up (⟨GS p0, hmemS p0⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p0
    obtain ⟨raw, hrawTarget, hrawInverse, hrawCenter, hrawMax⟩ :=
      actual_raw_seam_maximal etaS K hAtlas GS hmemS hGS_openEmbedding
        hGS_smooth hGS_deriv_inj p0
    obtain ⟨deltaChi, hdeltaChi, phaseChi, hphaseChi, hclockChi, hSelectedRest⟩ :=
      hSelectedS K iS hiS.injective etaS aS hetaS hetaS_lt_aS hetaS_lt_width_sub_aS
        F hEndpointS_seam GS hmemS hGS_openEmbedding hGS_positive hNegativeS_seam p0 raw hrawTarget hrawInverse hrawCenter hrawMax
    obtain ⟨chi, hsourceChi, hcenterChi, hinverseChi, htargetChi, hmaxChi, hcapEdge⟩ :=
      hSelectedRest
    have hcapEdges :
        ∀ cap : OpenPartialHomeomorph Sigma Plane,
          CapMember w.surface K iS aS cap →
          ∀ y ∈ (chi.symm.trans cap).source,
            0 < LinearMap.det (fderiv ℝ (chi.symm.trans cap) y).toLinearMap := by
      intro cap hcap y hy
      rcases hcap with
        ⟨param, E, hE, hsmooth, hcontain, hpositiveParam, hstrict,
          hcapTarget, hcapInverse, hcapGood, hcapMax⟩
      have htargetSubset : cap.target ⊆ param.target := by
        intro x hx
        simpa only [hcapTarget] using hx
      change y ∈ chi.target ∧ chi.symm y ∈ cap.source at hy
      exact hcapEdge param hsmooth E hE hcontain hpositiveParam hstrict
        cap htargetSubset hcapInverse hcapMax y hy.1 hy.2
    have hstrong : ControlledSeamMember w.surface TS K GS hmemS iS aS epsilonS chi := by
      refine ⟨p0, deltaChi, phaseChi, raw, hdeltaChi, hphaseChi, ?_, hrawTarget,
        ?_, hrawMax, hsourceChi, ?_, ?_, hmaxChi, hcapEdges⟩
      · exact hclockChi
      · intro x
        exact hrawInverse x
      · exact htargetChi
      · intro x
        exact hinverseChi x
    exact ⟨chi, hstrong, hcenterChi⟩

  have hC_GF_range_cover :
      ∀ x : Sigma, x.down.val ∈ range GF → ∃ chi ∈ C_GF, x ∈ chi.source := by
    intro x hx
    obtain ⟨p0, hp0⟩ := hx
    obtain ⟨chi, hchi, hcenter⟩ := hC_GF_point_cover p0
    have hx : (ULift.up (⟨GF p0, hmemF p0⟩ : ↥K) : Sigma) = x := by
      apply ULift.ext
      apply Subtype.ext
      exact hp0
    exact ⟨chi, hchi, by simpa only [hx] using hcenter⟩
  have hC_GS0_range_cover :
      ∀ x : Sigma, x.down.val ∈ range GS → ∃ chi ∈ C_GS0, x ∈ chi.source := by
    intro x hx
    obtain ⟨p0, hp0⟩ := hx
    obtain ⟨chi, hchi, hcenter⟩ := hC_GS0_point_cover p0
    have hx : (ULift.up (⟨GS p0, hmemS p0⟩ : ↥K) : Sigma) = x := by
      apply ULift.ext
      apply Subtype.ext
      exact hp0
    exact ⟨chi, hchi, by simpa only [hx] using hcenter⟩

  have hC_GF_circle : ∀ chi ∈ C_GF, CircleMember TchartF K GF hmemF epsilonF chi := by
    intro chi hchi
    exact controlled_seam_member_to_circle_member SF TchartF K GF hmemF iF aF epsilonF chi hchi
  have hC_GS0_circle : ∀ chi ∈ C_GS0, CircleMember TS K GS hmemS epsilonS chi := by
    intro chi hchi
    exact controlled_seam_member_to_circle_member w.surface TS K GS hmemS iS aS epsilonS chi hchi
  have hC_GF_maximal :
      ∀ chi ∈ C_GF, chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    exact circleMember_maximal TchartF K GF hmemF epsilonF chi (hC_GF_circle chi hchi)
  have hC_GS0_maximal :
      ∀ chi ∈ C_GS0, chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    exact circleMember_maximal TS K GS hmemS epsilonS chi (hC_GS0_circle chi hchi)

  let b : ℝ := -epsilonF * epsilonS
  have hb : b = 1 ∨ b = -1 := by
    rcases hepsilonF with hF | hF <;> rcases hepsilonS with hS | hS <;>
      norm_num [b, hF, hS]
  have hb_epsilonS : b * epsilonS = -epsilonF := by
    have hSS : epsilonS * epsilonS = 1 := sign_square hepsilonS
    dsimp only [b]
    calc
      (-epsilonF * epsilonS) * epsilonS = -epsilonF * (epsilonS * epsilonS) := by ring
      _ = -epsilonF := by rw [hSS]; ring

  let C_GS : Set (OpenPartialHomeomorph Sigma Plane) := angleChart b hb '' C_GS0

  have hC_GS_circle :
      ∀ chi ∈ C_GS, CircleMember TS K GS hmemS (b * epsilonS) chi := by
    intro chi hchi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    exact circleMember_angleChart TS K GS hmemS epsilonS chi0
      (hC_GS0_circle chi0 hchi0) b hb

  have hC_GS_maximal :
      ∀ chi ∈ C_GS, chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    exact angleChart_maximal b hb chi0 (hC_GS0_maximal chi0 hchi0)

  have hC_GF_actual_cover :
      ∀ x : Sigma, x.down.val ∈ range GF → ∃ chi ∈ C_GF, x ∈ chi.source :=
    hC_GF_range_cover
  have hC_GS_actual_cover :
      ∀ x : Sigma, x.down.val ∈ range GS → ∃ chi ∈ C_GS, x ∈ chi.source := by
    intro x hx
    obtain ⟨chi0, hchi0, hcenter0⟩ := hC_GS0_range_cover x hx
    refine ⟨angleChart b hb chi0, ⟨chi0, hchi0, rfl⟩, ?_⟩
    simpa only [angleChart_source] using hcenter0

  have hC_GF_source :
      ∀ chi ∈ C_GF, ∀ x ∈ chi.source, x.down.val ∈ range GF := by
    intro chi hchi
    exact circleMember_source_in_range TchartF K GF hmemF epsilonF chi
      (hC_GF_circle chi hchi)
  have hC_GS_source :
      ∀ chi ∈ C_GS, ∀ x ∈ chi.source, x.down.val ∈ range GS := by
    intro chi hchi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    intro x hx
    have hx0 : x ∈ chi0.source := by
      simpa only [angleChart_source] using hx
    exact circleMember_source_in_range TS K GS hmemS epsilonS chi0
      (hC_GS0_circle chi0 hchi0) x hx0

  have hC_GF_positive :
      ∀ chi ∈ C_GF, ∀ psi ∈ C_GF, union_family_positive chi psi := by
    intro chi hchi psi hpsi p hpChi hpPsi
    exact circleMember_ordered_positive TchartF K GF hGF_injective hmemF
      epsilonF hepsilonF chi psi (hC_GF_circle chi hchi) (hC_GF_circle psi hpsi)
      p hpChi hpPsi
  have hC_GS_positive :
      ∀ chi ∈ C_GS, ∀ psi ∈ C_GS, union_family_positive chi psi := by
    intro chi hchi psi hpsi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    rcases hpsi with ⟨psi0, hpsi0, rfl⟩
    intro p hpChi hpPsi
    have hpChi0 : p ∈ chi0.source := by
      simpa only [angleChart_source] using hpChi
    have hpPsi0 : p ∈ psi0.source := by
      simpa only [angleChart_source] using hpPsi
    have hrawPositive : 0 < LinearMap.det
        (fderiv ℝ (fun y : Plane => psi0 (chi0.symm y)) (chi0 p)).toLinearMap :=
      circleMember_ordered_positive TS K GS hGS_injective hmemS
        epsilonS hepsilonS chi0 psi0 (hC_GS0_circle chi0 hchi0)
        (hC_GS0_circle psi0 hpsi0) p hpChi0 hpPsi0
    exact same_angle_ordered_overlap_positive b hb chi0 psi0
      (hC_GS0_maximal chi0 hchi0) (hC_GS0_maximal psi0 hpsi0)
      p hpChi0 hpPsi0 hrawPositive

  let C_F : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | CapMember SF K iF aF chi}
  let C_S0 : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | CapMember w.surface K iS aS chi}
  let C_S : Set (OpenPartialHomeomorph Sigma Plane) := angleChart b hb '' C_S0
  have hCapFAt : ∀ p : SF.core.carrier, fF p < 1-aF →
      ∃ chi ∈ C_F, ∃ hmem : iF p ∈ K,
        (ULift.up (⟨iF p,hmem⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p hp
    obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
        ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
      cap_family_raw_point_supply SF (Diffeomorph.refl (𝓡 1) Circle ∞)
        aF haF_pos haF_width K iF hCapFPhysical p hp
    obtain ⟨chi,hmember,hcenter',ht',hi',hv'⟩ :=
      cap_family_same_raw_maximal_supply SF K hAtlas iF aF
        param E hE hsm hsrc hpos hstrict raw ht hi hgood p hmem hcenter
    exact ⟨chi,hmember,hmem,hcenter'⟩
  have hCapSAt : ∀ p : w.surface.core.carrier, fS p < 1-aS →
      ∃ chi ∈ C_S0, ∃ hmem : iS p ∈ K,
        (ULift.up (⟨iS p,hmem⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p hp
    obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
        ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
      cap_family_raw_point_supply w.surface e
        aS haS_pos haS_width K iS hCapSPhysical p hp
    obtain ⟨chi,hmember,hcenter',ht',hi',hv'⟩ :=
      cap_family_same_raw_maximal_supply w.surface K hAtlas iS aS
        param E hE hsm hsrc hpos hstrict raw ht hi hgood p hmem hcenter
    exact ⟨chi,hmember,hmem,hcenter'⟩
  have hCapFMax : ∀ chi ∈ C_F,
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    rcases hchi with ⟨param,E,hE,hsm,hsrc,hpos,hstrict,ht,hi,hgood,hmax⟩
    exact hmax
  have hCapS0Max : ∀ chi ∈ C_S0,
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    rcases hchi with ⟨param,E,hE,hsm,hsrc,hpos,hstrict,ht,hi,hgood,hmax⟩
    exact hmax
  have hCapSMax : ∀ chi ∈ C_S,
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    rintro chi ⟨raw,hraw,rfl⟩
    exact angleChart_maximal b hb raw (hCapS0Max raw hraw)
  have hCapFPositive : ∀ chi ∈ C_F, ∀ psi ∈ C_F,
      union_family_positive chi psi := by
    intro chi hchi psi hpsi p hpchi hppsi
    exact capMember_ordered_positive SF K hAtlas iF hiF.injective aF chi psi hchi hpsi
      p hpchi hppsi
  have hCapSPositive : ∀ chi ∈ C_S, ∀ psi ∈ C_S,
      union_family_positive chi psi := by
    rintro chi ⟨raw,hraw,rfl⟩ psi ⟨raw',hraw',rfl⟩ p hp hp'
    exact same_angle_ordered_overlap_positive b hb raw raw'
      (hCapS0Max raw hraw) (hCapS0Max raw' hraw') p hp hp'
      (capMember_ordered_positive w.surface K hAtlas iS hiS.injective aS raw raw'
        hraw hraw' p hp hp')
  have hCapFSource : ∀ chi ∈ C_F, ∀ p ∈ chi.source,
      iSigma p ∈ iF '' {x | fF x < 1-aF} := by
    intro chi hchi p hp
    exact capMember_source_in_strict_cap SF K iF aF chi hchi p hp
  have hCapSSource : ∀ chi ∈ C_S, ∀ p ∈ chi.source,
      iSigma p ∈ iS '' {x | fS x < 1-aS} := by
    rintro chi ⟨raw,hraw,rfl⟩ p hp
    exact capMember_source_in_strict_cap w.surface K iS aS raw hraw p hp
  have hCapFCover : ∀ p : Sigma, iSigma p ∈ iF '' {x | fF x < 1-aF} →
      ∃ chi ∈ C_F, p ∈ chi.source := by
    rintro p ⟨x,hx,hxp⟩
    obtain ⟨chi,hchi,hmem,hcenter⟩ := hCapFAt x hx
    have heq : (ULift.up (⟨iF x,hmem⟩ : ↥K) : Sigma) = p := by
      apply ULift.down_injective
      exact Subtype.val_injective hxp
    exact ⟨chi,hchi,heq ▸ hcenter⟩
  have hCapSCover : ∀ p : Sigma, iSigma p ∈ iS '' {x | fS x < 1-aS} →
      ∃ chi ∈ C_S, p ∈ chi.source := by
    rintro p ⟨x,hx,hxp⟩
    obtain ⟨raw,hraw,hmem,hcenter⟩ := hCapSAt x hx
    have heq : (ULift.up (⟨iS x,hmem⟩ : ↥K) : Sigma) = p := by
      apply ULift.down_injective
      exact Subtype.val_injective hxp
    exact ⟨angleChart b hb raw,⟨raw,hraw,rfl⟩,heq ▸ hcenter⟩

  let T_A : TopologicalSpace.Opens ℝ := annulusControlTime
  let J_A : Circle × ↥T_A → E4 := fun p => F (annulusOpenToInterior p).val
  have hJ_A_original (p : Circle × ↥T_A) : J_A p = H (p.1, p.2.val) := by
    rfl
  have hmemJ_A : ∀ p : Circle × ↥T_A, J_A p ∈ K := by
    intro p
    exact hmemAI (annulusOpenToInterior p)
  have hJ_A_openEmbedding : _root_.Topology.IsOpenEmbedding
      (fun p : Circle × ↥T_A => (⟨J_A p, hmemJ_A p⟩ : ↥K)) := by
    exact annulus_normalized_open_embedding K F hmemAI hAI_openEmbedding
  have hJ_A_injective : Injective J_A := by
    exact annulus_normalized_injective K F hmemAI hAI_openEmbedding

  obtain ⟨hAIOpen_AP02, cAI_AP02, hAIManifold_AP02, hAnnulusAt⟩ :=
    Task0304AnnulusPhysicalControlledChart.actual_annulus_literal_chart_on_same_physical_sigma
      K hAtlas F hF_smooth hF_deriv_inj hmemAI hAI_openEmbedding
  /- Explicit two-layer global choice is the function/proof-preserving equivalent
     of choose chiAIAt ... rawAAt ... using hAnnulusAt. Every later construction
     uses the literal SAME rawAAt base.1, whose total physical inverse stays in scope. -/
  let chiAIAt : Circle → OpenPartialHomeomorph ↥ActualAnnulusInterior Plane :=
    fun z0 => Classical.choose (hAnnulusAt z0)
  have hParamAt (z0 : Circle) := Classical.choose_spec (hAnnulusAt z0)
  have hSrcAt (z0 : Circle) := (hParamAt z0).1
  have hTargetAt (z0 : Circle) := (hParamAt z0).2.1
  have hForwardAt (z0 : Circle) := (hParamAt z0).2.2.1
  have hGoodAt (z0 : Circle) := (hParamAt z0).2.2.2.1
  have hChartAt (z0 : Circle) := (hParamAt z0).2.2.2.2.1
  let rawAAt : Circle → OpenPartialHomeomorph (ULift.{u} ↥K) Plane :=
    fun z0 => Classical.choose ((hParamAt z0).2.2.2.2.2)
  have hRawAt (z0 : Circle) := Classical.choose_spec ((hParamAt z0).2.2.2.2.2)
  have hRawTargetAt (z0 : Circle) := (hRawAt z0).1
  have hRawInverseAt (z0 : Circle) := (hRawAt z0).2.1
  have hRawSourceAt (z0 : Circle) := (hRawAt z0).2.2.1
  have hRawMaxAt (z0 : Circle) := (hRawAt z0).2.2.2
  let U_A : (Circle × ↥T_A) → ℝ → Set (ULift.{u} ↥K) := fun base delta =>
    annulusPhysicalLift T_A K J_A hmemJ_A '' (annulusClockArc base.1 delta ×ˢ univ)

  have hAnnulusAnyClock :
      ∀ (base : Circle × ↥T_A) (delta phase : ℝ),
        0 < delta → (phase = 1 ∨ phase = -1) →
        (∀ theta : ℝ, |theta| < delta →
          base.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) base.1).source ∧
            0 < phase * deriv (nativeCircleChartClock base.1) theta) →
        ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
          CircleMember T_A K J_A hmemJ_A epsilonF chi ∧
          annulusPhysicalLift T_A K J_A hmemJ_A base ∈ chi.source ∧
          (∀ p : Circle × ↥T_A, p.1 ∈ annulusClockArc base.1 delta →
            annulusPhysicalLift T_A K J_A hmemJ_A p ∈ chi.source) ∧
          chi.source = (rawAAt base.1).source ∩ U_A base delta ∧
          chi.target = familyReflection (epsilonF * phase) ⁻¹'
            ((rawAAt base.1).target ∩ (rawAAt base.1).symm ⁻¹' U_A base delta) ∧
          (∀ x : Plane, chi.symm x =
            (rawAAt base.1).symm (familyReflection (epsilonF * phase) x)) := by
    intro base delta phase hdelta hphase hclock
    let chiAI := chiAIAt base.1
    let rawA := rawAAt base.1
    have hAIsource := hSrcAt base.1
    have hAItarget := hTargetAt base.1
    have hAIapply := hForwardAt base.1
    have hrawAtarget := hRawTargetAt base.1
    have hrawAinverse := hRawInverseAt base.1
    have hrawAforward := hRawSourceAt base.1
    have hrawAmax := hRawMaxAt base.1
    obtain ⟨hrawNativeTarget, hrawNativeInverse⟩ :=
      annulus_AP02_raw_circle_conditions K F base chiAI rawA
        hAIsource hAItarget hAIapply hrawAtarget hrawAinverse
    have hrawCenter : annulusPhysicalLift T_A K J_A hmemJ_A base ∈ rawA.source := by
      change (ULift.up
        (⟨F (annulusOpenToInterior base).val,
          hmemAI (annulusOpenToInterior base)⟩ : ↥K) : ULift.{u} ↥K) ∈ rawA.source
      exact annulus_AP02_normalized_center K F hmemAI base chiAI rawA
        hAIsource (fun a ha => (hrawAforward a ha).1)
    have hcoefficient : epsilonF * phase = 1 ∨ epsilonF * phase = -1 :=
      sign_product hepsilonF hphase
    let R : Plane ≃L[ℝ] Plane := angleEquiv (epsilonF * phase) hcoefficient
    have hRinverse : ∀ x : Plane,
        R.symm x = familyReflection (epsilonF * phase) x := by
      intro x
      simpa only [R, angleEquiv_symm_apply] using
        (angleCLM_eq_familyReflection (epsilonF * phase) x)
    have hRinverseFun : (R.symm : Plane → Plane) = familyReflection (epsilonF * phase) :=
      funext hRinverse
    have hLiftOpen : _root_.Topology.IsOpenEmbedding
        (annulusPhysicalLift T_A K J_A hmemJ_A) := by
      exact Homeomorph.ulift.symm.isOpenEmbedding.comp hJ_A_openEmbedding
    have hUOpen : IsOpen (U_A base delta) :=
      hLiftOpen.isOpenMap _ ((annulusClockArc_isOpen base.1 delta).prod isOpen_univ)
    let chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane :=
      (rawA.restrOpen (U_A base delta) hUOpen).transHomeomorph R.toHomeomorph
    have hsource : chi.source = rawA.source ∩ U_A base delta := by
      rfl
    have htargetR : chi.target =
        R.symm ⁻¹' (rawA.target ∩ rawA.symm ⁻¹' U_A base delta) := by
      rfl
    have htarget : chi.target = familyReflection (epsilonF * phase) ⁻¹'
        (rawA.target ∩ rawA.symm ⁻¹' U_A base delta) := by
      simpa only [hRinverseFun] using htargetR
    have hinverse : ∀ x : Plane,
        chi.symm x = rawA.symm (familyReflection (epsilonF * phase) x) := by
      intro x
      change rawA.symm (R.symm x) = rawA.symm (familyReflection (epsilonF * phase) x)
      rw [hRinverse x]
    have hsmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chi chi.source := by
      change ContMDiffOn (𝓡 2) (𝓡 2) ∞
        (fun q => R (rawA q)) (rawA.source ∩ U_A base delta)
      exact R.toContinuousLinearMap.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hrawAmax).mono inter_subset_left)
    have hinverseSmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chi.symm chi.target := by
      change ContMDiffOn (𝓡 2) (𝓡 2) ∞
        (fun x => rawA.symm (R.symm x))
        (R.symm ⁻¹' (rawA.target ∩ rawA.symm ⁻¹' U_A base delta))
      exact (contMDiffOn_symm_of_mem_maximalAtlas hrawAmax).comp
        R.symm.toContinuousLinearMap.contMDiff.contMDiffOn (fun x hx => hx.1)
    have hmaximal : chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
      chi.mem_maximalAtlas_of_contMDiffOn hsmooth hinverseSmooth
    have hAllArc : ∀ p : Circle × ↥T_A,
        p.1 ∈ annulusClockArc base.1 delta →
          annulusPhysicalLift T_A K J_A hmemJ_A p ∈ chi.source := by
      intro p hpArc
      have hpCircleSource : p.1 ∈ (extChartAt (𝓡 1) base.1).source := by
        rcases hpArc with ⟨theta, hthetaInterval, hangle⟩
        have hthetaAbs : |theta| < delta := abs_lt.mpr hthetaInterval
        have hthetaSource := (hclock theta hthetaAbs).1
        change base.1 * Circle.exp theta = p.1 at hangle
        rw [hangle] at hthetaSource
        exact hthetaSource
      have hpAISource : annulusOpenToInterior p ∈ chiAI.source := by
        rw [hAIsource]
        exact hpCircleSource
      have hpRawSource : annulusPhysicalLift T_A K J_A hmemJ_A p ∈ rawA.source := by
        change (ULift.up
          (⟨F (annulusOpenToInterior p).val,
            hmemAI (annulusOpenToInterior p)⟩ : ↥K) : ULift.{u} ↥K) ∈ rawA.source
        exact (hrawAforward (annulusOpenToInterior p) hpAISource).1
      rw [hsource]
      exact ⟨hpRawSource, ⟨p, ⟨hpArc, mem_univ _⟩, rfl⟩⟩
    have hbaseArc : base.1 ∈ annulusClockArc base.1 delta := by
      exact ⟨0, ⟨by linarith, hdelta⟩, by simp⟩
    have hcenter : annulusPhysicalLift T_A K J_A hmemJ_A base ∈ chi.source := by
      rw [hsource]
      exact ⟨hrawCenter, ⟨base, ⟨hbaseArc, mem_univ _⟩, rfl⟩⟩
    refine ⟨chi, ?_, hcenter, hAllArc, hsource, htarget, hinverse⟩
    refine ⟨base, delta, phase, rawA, hdelta, hphase, hclock,
      hrawNativeTarget, ?_, hrawAmax, ?_, ?_, ?_, hmaximal⟩
    · intro x hx
      simpa only [familyNativeParameter, J_A] using hrawNativeInverse x hx
    · change chi.source = rawA.source ∩ U_A base delta
      exact hsource
    · change chi.target = familyReflection (epsilonF * phase) ⁻¹'
        (rawA.target ∩ rawA.symm ⁻¹' U_A base delta)
      exact htarget
    · intro x hx
      exact hinverse x

  /- All admissible CircleMember charts; clock selection occurs ONLY in coverage.
     Mixed-edge matching can instead provide its existing seam delta/phase and use
     hAllArc together with the globally retained SAME rawAAt/chiAIAt witnesses. -/
  let C_A : Set (OpenPartialHomeomorph (ULift.{u} ↥K) Plane) :=
    {chi | CircleMember T_A K J_A hmemJ_A epsilonF chi}
  have hC_A_parameter_cover : ∀ base : Circle × ↥T_A,
      ∃ chi ∈ C_A, annulusPhysicalLift T_A K J_A hmemJ_A base ∈ chi.source := by
    intro base
    obtain ⟨delta, hdelta, phase, hphase, hclock⟩ :=
      existing_native_clock_certificate base.1
    obtain ⟨chi, hmember, hcenter, _hAllArc, _hsource, _htarget, _hinverse⟩ :=
      hAnnulusAnyClock base delta phase hdelta hphase hclock
    exact ⟨chi, hmember, hcenter⟩
  have hC_A_actual_cover : ∀ q : ULift.{u} ↥K, q.down.val ∈ range J_A →
      ∃ chi ∈ C_A, q ∈ chi.source := by
    intro q hq
    obtain ⟨base, hbase⟩ := hq
    obtain ⟨chi, hmember, hcenter⟩ := hC_A_parameter_cover base
    have hphysicalPoint : annulusPhysicalLift T_A K J_A hmemJ_A base = q := by
      apply ULift.ext
      apply Subtype.ext
      exact hbase
    exact ⟨chi, hmember, hphysicalPoint ▸ hcenter⟩
  have hC_A_maximal : C_A ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) := by
    intro chi hchi
    exact circleMember_maximal T_A K J_A hmemJ_A epsilonF chi hchi

  have hSeamToAnnulus :
      ∀ (eta : ℝ) (heta : 0 < eta) (V : TopologicalSpace.Opens ℝ)
        (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ)
          ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ↥V ∞)
        (r0 sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
        (hzero : (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = r0)
        (hnonpos : ∀ s, s.val ≤ 0 ↔ sigma * ((rho s : ℝ) - r0) ≤ 0)
        (hnonneg : ∀ s, 0 ≤ s.val ↔ 0 ≤ sigma * ((rho s : ℝ) - r0))
        (G : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) → E4)
        (hG_original : ∀ p, G p = H (p.1, (rho p.2 : ℝ)))
        (hmemG : ∀ p, G p ∈ K)
        (cG : ℝ) (hcG : cG = 1 ∨ cG = -1)
        (hcompatible : sigma * epsilonF * cG = 1)
        (baseG : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
        (delta phase : ℝ) (hdelta : 0 < delta)
        (hphase : phase = 1 ∨ phase = -1)
        (hclock : ∀ theta : ℝ, |theta| < delta →
          baseG.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) baseG.1).source ∧
            0 < phase * deriv (nativeCircleChartClock baseG.1) theta)
        (rawG chiG : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
        (hrawGtarget : rawG.target = seam_plane_to_native_model ⁻¹'
          (extChartAt ((𝓡 1).prod 𝓘(ℝ)) baseG).target)
        (hrawGinverse : ∀ y : Plane, (rawG.symm y).down.val = G
          ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) baseG).symm (seam_plane_to_native_model y)))
        (hrawGmax : rawG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
        (UG : Set (ULift.{u} ↥K))
        (hUG : UG = annulusPhysicalLift
          (⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) K G hmemG ''
            (annulusClockArc baseG.1 delta ×ˢ univ))
        (hchiGsource : chiG.source = rawG.source ∩ UG)
        (hchiGtarget : chiG.target = familyReflection (cG * phase) ⁻¹'
          (rawG.target ∩ rawG.symm ⁻¹' UG))
        (hchiGinverse : ∀ y : Plane,
          chiG.symm y = rawG.symm (familyReflection (cG * phase) y))
        (hchiGmax : chiG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
        (chiA : OpenPartialHomeomorph (ULift.{u} ↥K) Plane) (hchiA : chiA ∈ C_A)
        (q : ULift.{u} ↥K) (hqG : q ∈ chiG.source) (hqA : q ∈ chiA.source),
        0 < LinearMap.det
          (fderiv ℝ (fun z : Plane => chiA (chiG.symm z)) (chiG q)).toLinearMap := by
    intro eta heta V rho r0 sigma hsigma hzero hnonpos hnonneg
      G hG_original hmemG cG hcG hcompatible baseG delta phase hdelta hphase hclock
      rawG chiG hrawGtarget hrawGinverse hrawGmax
      UG hUG hchiGsource hchiGtarget hchiGinverse hchiGmax chiA hchiA q hqG hqA
    let T_G : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
    have hchiAMember : CircleMember T_A K J_A hmemJ_A epsilonF chiA := hchiA
    have hqUG : q ∈ annulusPhysicalLift T_G K G hmemG ''
        (annulusClockArc baseG.1 delta ×ˢ univ) := by
      have hq := hqG
      rw [hchiGsource] at hq
      rw [hUG] at hq
      exact hq.2
    obtain ⟨pG, hpGArc, hpGPhysical⟩ := hqUG
    have hqJA : q.down.val ∈ range J_A :=
      circleMember_source_in_range T_A K J_A hmemJ_A epsilonF chiA hchiAMember q hqA
    obtain ⟨pA, hpAValue⟩ := hqJA
    have hpAPhysical : annulusPhysicalLift T_A K J_A hmemJ_A pA = q := by
      apply ULift.ext
      apply Subtype.ext
      exact hpAValue
    have hGValue : G pG = q.down.val := by
      exact congrArg (fun s : ULift.{u} ↥K => s.down.val) hpGPhysical
    have hHValue : H (pG.1, (rho pG.2 : ℝ)) = H (pA.1, pA.2.val) := by
      calc
        H (pG.1, (rho pG.2 : ℝ)) = G pG := (hG_original pG).symm
        _ = q.down.val := hGValue
        _ = J_A pA := hpAValue.symm
        _ = H (pA.1, pA.2.val) := hJ_A_original pA
    have hSameCircle : pG.1 = pA.1 :=
      congrArg Prod.fst (hH_injective hHValue)
    have hpAArc : pA.1 ∈ annulusClockArc baseG.1 delta := by
      rw [← hSameCircle]
      exact hpGArc.1
    let baseA : Circle × ↥T_A := (baseG.1, pA.2)
    /- Reuse the SAME supplied seam delta/phase/clock, with the literal SAME
       angular center. The annulus time component is pA.2 and is never identified
       with the seam's time subtype. -/
    obtain ⟨chiM, hchiMMember, _hchiMCenter, hchiMAllArc,
        hchiMsource, hchiMtarget, hchiMinverse⟩ :=
      hAnnulusAnyClock baseA delta phase hdelta hphase hclock
    have hqM : q ∈ chiM.source := by
      have hpAM := hchiMAllArc pA hpAArc
      rw [hpAPhysical] at hpAM
      exact hpAM
    have hcoefA : epsilonF * phase = 1 ∨ epsilonF * phase = -1 :=
      sign_product hepsilonF hphase
    have hcoefG : cG * phase = 1 ∨ cG * phase = -1 :=
      sign_product hcG hphase
    let Ra : Plane ≃L[ℝ] Plane := angleEquiv (epsilonF * phase) hcoefA
    let Rg : Plane ≃L[ℝ] Plane := angleEquiv (cG * phase) hcoefG
    have hRaInvol : ∀ x : Plane, Ra (Ra x) = x := by
      intro x
      simpa only [Ra, angleEquiv_apply] using
        (angleCLM_involutive (epsilonF * phase) hcoefA x)
    have hRaFunction : (Ra : Plane → Plane) = familyReflection (epsilonF * phase) := by
      funext x
      simpa only [Ra, angleEquiv_apply] using
        (angleCLM_eq_familyReflection (epsilonF * phase) x)
    have hRgFunction : (Rg : Plane → Plane) = familyReflection (cG * phase) := by
      funext x
      simpa only [Rg, angleEquiv_apply] using
        (angleCLM_eq_familyReflection (cG * phase) x)
    have hMtargetR : chiM.target = Ra ⁻¹'
        ((rawAAt baseG.1).target ∩ (rawAAt baseG.1).symm ⁻¹' U_A baseA delta) := by
      rw [hRaFunction]
      exact hchiMtarget
    have hGtargetR : chiG.target = Rg ⁻¹'
        (rawG.target ∩ rawG.symm ⁻¹' UG) := by
      rw [hRgFunction]
      exact hchiGtarget
    have hMinverseR : ∀ x : Plane, x ∈ chiM.target →
        chiM.symm x = (rawAAt baseG.1).symm (Ra x) := by
      intro x hx
      rw [hRaFunction]
      exact hchiMinverse x
    have hGinverseR : ∀ x : Plane, x ∈ chiG.target →
        chiG.symm x = rawG.symm (Rg x) := by
      intro x hx
      rw [hRgFunction]
      exact hchiGinverse x
    have hdetRa : LinearMap.det Ra.toContinuousLinearMap.toLinearMap = epsilonF * phase := by
      change LinearMap.det (angleCLM (epsilonF * phase)).toLinearMap = epsilonF * phase
      exact angleCLM_det (epsilonF * phase)
    have hdetRg : LinearMap.det Rg.toContinuousLinearMap.toLinearMap = cG * phase := by
      change LinearMap.det (angleCLM (cG * phase)).toLinearMap = cG * phase
      exact angleCLM_det (cG * phase)
    have hAinverseAS03 : ∀ x : Plane, ((rawAAt baseG.1).symm x).down.val =
        H (((chiAIAt baseG.1).symm x).val.1,
          ((chiAIAt baseG.1).symm x).val.2.val) := by
      intro x
      exact hRawInverseAt baseG.1 x
    have hGinverseAS03 : ∀ y : Plane,
        let p : Circle × ↥T_G :=
          (extChartAt ((𝓡 1).prod 𝓘(ℝ)) baseG).symm (seam_plane_to_native_model y)
        (rawG.symm y).down.val = H (p.1, (rho p.2 : ℝ)) := by
      intro y
      exact (hrawGinverse y).trans (hG_original _)
    have hGM : 0 < LinearMap.det
        (fderiv ℝ (fun z : Plane => chiM (chiG.symm z)) (chiG q)).toLinearMap :=
      seam_annulus_selected_AS03_positive K H hH_injective eta heta V rho
        r0 sigma hsigma hzero hnonpos hnonneg baseG
        (chiAIAt baseG.1) (hForwardAt baseG.1)
        (rawAAt baseG.1) rawG chiM chiG
        (hRawTargetAt baseG.1) hAinverseAS03 hrawGtarget hGinverseAS03
        (hRawMaxAt baseG.1) hrawGmax
        (U_A baseA delta) UG Ra Rg hRaInvol
        hMtargetR hGtargetR hMinverseR hGinverseR
        epsilonF cG phase hphase hcompatible hdetRa hdetRg q hqM hqG
    have hMmax : chiM ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
      circleMember_maximal T_A K J_A hmemJ_A epsilonF chiM hchiMMember
    have hAmax : chiA ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
      hC_A_maximal hchiA
    have hMA : 0 < LinearMap.det
        (fderiv ℝ (fun z : Plane => chiA (chiM.symm z)) (chiM q)).toLinearMap :=
      circleMember_ordered_positive T_A K J_A hJ_A_injective hmemJ_A epsilonF hepsilonF
        chiM chiA hchiMMember hchiAMember q hqM hqA
    exact positive_ordered_overlap_comp chiG chiM chiA hchiGmax hMmax hAmax
      q hqG hqM hqA hGM hMA

  have hCapToGF : ∀ cap ∈ C_F, ∀ seam ∈ C_GF,
      union_family_positive cap seam := by
    intro cap hcap seam hseam q hqcap hqseam
    have hseamMax := hC_GF_maximal seam hseam
    rcases hseam with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    have hy : seam q ∈ (seam.symm.trans cap).source := by
      refine ⟨seam.map_source hqseam, ?_⟩
      change seam.symm (seam q) ∈ cap.source
      rw [seam.left_inv hqseam]
      exact hqcap
    exact positive_ordered_overlap_reverse seam cap hseamMax (hCapFMax cap hcap)
      q hqseam hqcap (hcapEdge cap hcap (seam q) hy)
  have hGSToCap : ∀ seam ∈ C_GS, ∀ cap ∈ C_S,
      union_family_positive seam cap := by
    rintro seam ⟨seam0,hseam0,rfl⟩ cap ⟨cap0,hcap0,rfl⟩ q hqseam hqcap
    change q ∈ seam0.source at hqseam
    change q ∈ cap0.source at hqcap
    have hseamMax := hC_GS0_maximal seam0 hseam0
    rcases hseam0 with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    have hy : seam0 q ∈ (seam0.symm.trans cap0).source := by
      refine ⟨seam0.map_source hqseam, ?_⟩
      change seam0.symm (seam0 q) ∈ cap0.source
      rw [seam0.left_inv hqseam]
      exact hqcap
    exact same_angle_ordered_overlap_positive b hb seam0 cap0
      hseamMax (hCapS0Max cap0 hcap0) q hqseam hqcap
      (hcapEdge cap0 hcap0 (seam0 q) hy)
  have hGFToA : ∀ seam ∈ C_GF, ∀ ann ∈ C_A,
      union_family_positive seam ann := by
    intro seam hseam ann hann q hqseam hqann
    rcases hseam with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    let UG : Set Sigma := annulusPhysicalLift TchartF K GF hmemF ''
      (annulusClockArc base.1 delta ×ˢ univ)
    have hsource' : seam.source = raw.source ∩ UG := hsource
    have htarget' : seam.target = familyReflection (epsilonF*phase) ⁻¹'
        (raw.target ∩ raw.symm ⁻¹' UG) := htarget
    have hcompat : (1:ℝ)*epsilonF*epsilonF = 1 := by
      simpa only [one_mul] using sign_square hepsilonF
    apply hSeamToAnnulus etaF hetaF VF rhoF 1 1 (Or.inl rfl) hrhoF_zero
      (fun s => by simpa only [one_mul,sub_nonpos] using (hrhoF_sign s).1)
      (fun s => by simpa only [one_mul,sub_nonneg] using (hrhoF_sign s).2)
      GF (fun p => rfl) hmemF epsilonF hepsilonF hcompat
      base delta phase hdelta hphase hclock raw seam
      hrawTarget hrawInverse hrawMax UG rfl hsource' htarget' hinverse hmax
      ann hann q hqseam hqann
  have hGSToA : ∀ seam ∈ C_GS, ∀ ann ∈ C_A,
      union_family_positive seam ann := by
    rintro seam ⟨seam0,hseam0,rfl⟩ ann hann q hqseam hqann
    rcases hseam0 with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    let UG : Set Sigma := annulusPhysicalLift TS K GS hmemS ''
      (annulusClockArc base.1 delta ×ˢ univ)
    have hsource' : (angleChart b hb seam0).source = raw.source ∩ UG := hsource
    have hReflection (y : Plane) :
        familyReflection (epsilonS*phase) (angleEquiv b hb y) =
          familyReflection ((b*epsilonS)*phase) y := by
      change familyReflection (epsilonS*phase) (angleCLM b y) = _
      rw [angleCLM_eq_familyReflection, familyReflection_comp]
      congr 1
      ring
    have htarget' : (angleChart b hb seam0).target =
        familyReflection ((b*epsilonS)*phase) ⁻¹'
          (raw.target ∩ raw.symm ⁻¹' UG) := by
      rw [angleChart_target,htarget]
      ext y
      change familyReflection (epsilonS*phase) (angleEquiv b hb y) ∈
        (raw.target ∩ raw.symm ⁻¹' UG) ↔
        familyReflection ((b*epsilonS)*phase) y ∈ (raw.target ∩ raw.symm ⁻¹' UG)
      rw [hReflection]
    have hinverse' : ∀ y : Plane,
        (angleChart b hb seam0).symm y =
          raw.symm (familyReflection ((b*epsilonS)*phase) y) := by
      intro y
      change seam0.symm (angleEquiv b hb y) = _
      rw [hinverse,hReflection]
    have hcompat : (-1:ℝ)*epsilonF*(b*epsilonS) = 1 := by
      rw [hb_epsilonS]
      nlinarith [sign_square hepsilonF]
    have hnonpos : ∀ s : ↥TS,
        s.val ≤ 0 ↔ (-1:ℝ)*((rhoS s:ℝ)-(-1)) ≤ 0 := by
      intro s
      constructor
      · intro hs
        have hh := (hrhoS_sign s).1.mp hs
        linarith
      · intro hs
        exact (hrhoS_sign s).1.mpr (by linarith)
    have hnonneg : ∀ s : ↥TS,
        0 ≤ s.val ↔ 0 ≤ (-1:ℝ)*((rhoS s:ℝ)-(-1)) := by
      intro s
      constructor
      · intro hs
        have hh := (hrhoS_sign s).2.mp hs
        linarith
      · intro hs
        exact (hrhoS_sign s).2.mpr (by linarith)
    exact hSeamToAnnulus etaS hetaS VS rhoS (-1) (-1) (Or.inr rfl) hrhoS_zero
      hnonpos hnonneg GS (fun p => rfl) hmemS
      (b*epsilonS) (sign_product hb hepsilonS) hcompat
      base delta phase hdelta hphase hclock raw (angleChart b hb seam0)
      hrawTarget hrawInverse hrawMax UG rfl hsource' htarget' hinverse'
      (angleChart_maximal b hb seam0 hmax) ann hann q hqseam hqann
  have hAToGS : ∀ ann ∈ C_A, ∀ seam ∈ C_GS,
      union_family_positive ann seam := by
    intro ann hann seam hseam q hqann hqseam
    exact positive_ordered_overlap_reverse seam ann
      (hC_GS_maximal seam hseam) (hC_A_maximal hann) q hqseam hqann
      (hGSToA seam hseam ann hann q hqseam hqann)

  obtain ⟨hmemF_NE,hmemS_NE,hCF_CS_NE,hCF_AI_NE,hCS_AI_NE,
      hCF_PS_NE,hCS_PF_NE,hPF_PS_NE⟩ :=
    Task0304FiveFamilyNonedgeDisjointness.actual_five_family_nonedge_disjointness
      m hm h2 w Kprime v e aF aS etaF etaS haF_pos haS_pos hetaF hetaS
      (lt_trans hetaF_lt_eta0F heta0F_lt_epsF_sub_aF)
      (lt_trans hetaS_lt_eta0S heta0S_lt_epsS_sub_aS)
      VF VS rhoF rhoS hVF_sub hVS_sub H hH_injective
      hKminus_Kplus_disjoint hF_intersectF hF_intersectS
      hGF_positive hGS_positive hGF_equals_F_nonpos hGS_equals_F_nonpos
  have hC_A_source : ∀ chi ∈ C_A, ∀ p ∈ chi.source,
      iSigma p ∈ F '' ActualAnnulusInterior := by
    intro chi hchi p hp
    obtain ⟨a,ha⟩ := circleMember_source_in_range T_A K J_A hmemJ_A
      epsilonF chi hchi p hp
    exact ⟨(annulusOpenToInterior a).val,(annulusOpenToInterior a).property,ha⟩
  have hDisjoint02 : ∀ chi ∈ C_F, ∀ psi ∈ C_A,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCF_AI_NE.mono (hCapFSource chi hchi) (hC_A_source psi hpsi)
  have hDisjoint03 : ∀ chi ∈ C_F, ∀ psi ∈ C_GS,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCF_PS_NE.mono (hCapFSource chi hchi) (hC_GS_source psi hpsi)
  have hDisjoint04 : ∀ chi ∈ C_F, ∀ psi ∈ C_S,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCF_CS_NE.mono (hCapFSource chi hchi) (hCapSSource psi hpsi)
  have hDisjoint13 : ∀ chi ∈ C_GF, ∀ psi ∈ C_GS,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hPF_PS_NE.mono (hC_GF_source chi hchi) (hC_GS_source psi hpsi)
  have hDisjoint14 : ∀ chi ∈ C_GF, ∀ psi ∈ C_S,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCS_PF_NE.symm.mono (hC_GF_source chi hchi) (hCapSSource psi hpsi)
  have hDisjoint24 : ∀ chi ∈ C_A, ∀ psi ∈ C_S,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCS_AI_NE.symm.mono (hC_A_source chi hchi) (hCapSSource psi hpsi)
  have hFiveFamilyCover : ∀ p : Sigma,
      (∃ chi ∈ C_F,p ∈ chi.source) ∨
      (∃ chi ∈ C_GF,p ∈ chi.source) ∨
      (∃ chi ∈ C_A,p ∈ chi.source) ∨
      (∃ chi ∈ C_GS,p ∈ chi.source) ∨
      (∃ chi ∈ C_S,p ∈ chi.source) := by
    intro s
    have hs : s.down ∈ ((range jGS0 ∪ range jGF0) ∪
        ((range jFI0 ∪ range jSI0) ∪ range jAI0)) := by
      rw [hPhysicalFiveCover]
      trivial
    rcases hs with (⟨p,hp⟩ | ⟨p,hp⟩) | ((⟨p,hp⟩ | ⟨p,hp⟩) | ⟨p,hp⟩)
    · exact .inr (.inr (.inr (.inl (hC_GS_actual_cover s
        ⟨p,congrArg Subtype.val hp⟩))))
    · exact .inr (.inl (hC_GF_actual_cover s ⟨p,congrArg Subtype.val hp⟩))
    · exact .inl (hCapFCover s ⟨p.val,p.property,congrArg Subtype.val hp⟩)
    · exact .inr (.inr (.inr (.inr (hCapSCover s
        ⟨p.val,p.property,congrArg Subtype.val hp⟩))))
    · have hJ : J_A (annulusInteriorToOpen p) = s.down.val := by
        change F p.val = s.down.val
        exact congrArg Subtype.val hp
      exact .inr (.inr (.inl (hC_A_actual_cover s ⟨annulusInteriorToOpen p,hJ⟩)))

  have hC_A_positive : ∀ chi ∈ C_A, ∀ psi ∈ C_A,
      union_family_positive chi psi := by
    intro chi hchi psi hpsi p hp hp'
    exact circleMember_ordered_positive T_A K J_A hJ_A_injective hmemJ_A
      epsilonF hepsilonF chi psi hchi hpsi p hp hp'
  have hUnion := five_family_union_oriented C_F C_GF C_A C_GS C_S
    hCapFMax hC_GF_maximal hC_A_maximal hC_GS_maximal hCapSMax
    hCapFPositive hC_GF_positive hC_A_positive hC_GS_positive hCapSPositive
    hCapToGF hGFToA hAToGS hGSToCap
    hDisjoint02 hDisjoint03 hDisjoint04 hDisjoint13 hDisjoint14 hDisjoint24
    hFiveFamilyCover
  let C : Set (OpenPartialHomeomorph Sigma Plane) := C_F ∪ C_GF ∪ C_A ∪ C_GS ∪ C_S
  have hCoverC : ∀ p : Sigma, ∃ chi ∈ C,p ∈ chi.source := hUnion.1
  have hMaximalC : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := hUnion.2.1
  have hPositiveC : ∀ chi ∈ C, ∀ psi ∈ C,
      ∀ y ∈ (chi.symm.trans psi).source,
        0 < LinearMap.det (fderiv ℝ (chi.symm.trans psi) y).toLinearMap := by
    intro chi hchi psi hpsi y hy
    have hpchi : chi.symm y ∈ chi.source := chi.map_target hy.1
    have hppsi : chi.symm y ∈ psi.source := hy.2
    have hpoint := hUnion.2.2 chi hchi psi hpsi (chi.symm y) hpchi hppsi
    have heq : chi (chi.symm y) = y := chi.right_inv hy.1
    change 0 < LinearMap.det
      (fderiv ℝ (fun z : Plane => psi (chi.symm z)) y).toLinearMap
    simpa only [heq] using hpoint

  exact ⟨Kprime, v, e, hBoundary,
    aF, aS, haF_pos, haF_width, haS_pos, haS_width,
    H, hH_smooth, hH_injective, hH_deriv_inj,
    hA_compact, hF_smooth, hF_embed, hF_deriv_inj,
    hF_minus, hF_plus, hF_intersectF, hF_intersectS,
    hK_compact, hKminus_compact, hKplus_compact, hKminus_Kplus_disjoint,
    hSigma_compact, hActualiSigma_embed, hActualjF_embed,
    hActualjS_embed, hActualjA_embed,
    hActualiSigma_jF, hActualiSigma_jS, hActualiSigma_jA,
    cSigma, hM, hAtlas, hiSigma_smooth, hiSigma_immersion,
    actualjFcont, hactualjFcont_val, hGenus0H1Cover,
    EF, hEF_eq, hTF_EF, hGenus0TF,
    C, hCoverC, hMaximalC, hPositiveC⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly


