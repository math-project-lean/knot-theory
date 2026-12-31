import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TrueComplementPullbackAndGaugeCurvatureOnOpenCoordinateGerms

universe u

private abbrev CoordinateSpace := EuclideanSpace ℝ (Fin 3)

/-- Both the coefficient and its first derivative are determined by the form's germ. -/
private theorem curvature_eq_of_form_germ
    {A B : CoordinateSpace → CoordinateSpace →L[ℝ] Matrix2}
    {p : CoordinateSpace} (h : A =ᶠ[𝓝 p] B) (u v : CoordinateSpace) :
    matrixFormCurvature A p u v = matrixFormCurvature B p u v := by
  unfold matrixFormCurvature
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- The derivative of an actual chart expression is the forward chart velocity
on the actual manifold derivative. -/
private theorem chart_derivative_eq_velocity
    {K : Representative} (a : Complement K) (π₀ : CoordinateSpace → Complement K)
    {x : CoordinateSpace} (hsrc : π₀ x ∈ (extChartAt (𝓡 3) a).source)
    (hπ : ContMDiffAt 𝓘(ℝ, CoordinateSpace) (𝓡 3) ∞ π₀ x) (u : CoordinateSpace) :
    fderiv ℝ (extChartAt (𝓡 3) a ∘ π₀) x u =
      chartVelocity K a (π₀ x) (mfderiv 𝓘(ℝ, CoordinateSpace) (𝓡 3) π₀ x u) := by
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞
      (extChartAt (𝓡 3) a) (π₀ x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsrc)
  have hd := mvfderiv_comp_apply x (hc.mdifferentiableAt (by simp))
    (hπ.mdifferentiableAt (by simp)) u
  rw [mvfderiv_eq_fderiv] at hd
  exact hd

/-- The true pullback germ is represented by the coordinate pullback of the
connection's actual coefficients in a chart centered at the image point. -/
private theorem coordinate_pullback_germ
    (K : Representative) (D : SmoothConnection K) (Ω : Set CoordinateSpace)
    (π₀ : CoordinateSpace → Complement K) (hΩ : IsOpen Ω)
    (hπ : ∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ, CoordinateSpace) (𝓡 3) ∞ π₀ x)
    (p : CoordinateSpace) (hp : p ∈ Ω) :
    let A : CoordinateSpace → CoordinateSpace →L[ℝ] Matrix2 :=
      coordinatePullback (𝓡 3) D.val π₀
    ContDiffAt ℝ ∞ A p ∧
      ∀ u v, matrixFormCurvature A p u v =
        complementCurvature K D.val (π₀ p)
          (mfderiv 𝓘(ℝ, CoordinateSpace) (𝓡 3) π₀ p u)
          (mfderiv 𝓘(ℝ, CoordinateSpace) (𝓡 3) π₀ p v) := by
  intro A
  let a := π₀ p
  let φ : CoordinateSpace → ComplementCoordinates := extChartAt (𝓡 3) a ∘ π₀
  let C : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2 :=
    complementChartForm K D.val a
  have hsrc : π₀ p ∈ (extChartAt (𝓡 3) a).source := mem_extChartAt_source a
  have htarget : φ p ∈ (extChartAt (𝓡 3) a).target :=
    (extChartAt (𝓡 3) a).map_source hsrc
  have hchart : ContMDiffAt (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞
      (extChartAt (𝓡 3) a) (π₀ p) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsrc)
  have hφ : ContDiffAt ℝ ∞ φ p := (hchart.comp p (hπ p hp)).contDiffAt
  have hC : ContDiffAt ℝ ∞ C (φ p) :=
    complementChartForm_contDiffAt K D.val D.property.2 a htarget
  have hsource :
      ∀ᶠ x in 𝓝 p, π₀ x ∈ (extChartAt (𝓡 3) a).source :=
    (hπ p hp).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds hsrc)
  have hgerm : A =ᶠ[𝓝 p] pullbackForm φ C := by
    filter_upwards [hΩ.mem_nhds hp, hsource] with x hx hs
    apply ContinuousLinearMap.ext
    intro u
    change D.val (π₀ x) (mfderiv 𝓘(ℝ, CoordinateSpace) (𝓡 3) π₀ x u) =
      C (φ x) (fderiv ℝ φ x u)
    exact (complementChartForm_chartVelocity K D.val a (π₀ x) hs _).symm.trans
      (congrArg (fun v => C (φ x) v) (chart_derivative_eq_velocity a π₀ hs (hπ x hx) u).symm)
  have hpull : ContDiffAt ℝ ∞ (pullbackForm φ C) p :=
    (hC.comp p hφ).clm_comp (hφ.fderiv_right (by simp))
  refine ⟨hpull.congr_of_eventuallyEq hgerm, ?_⟩
  intro u v
  calc
    matrixFormCurvature A p u v =
        matrixFormCurvature (pullbackForm φ C) p u v :=
      curvature_eq_of_form_germ hgerm u v
    _ = matrixFormCurvature C (φ p) (fderiv ℝ φ p u) (fderiv ℝ φ p v) :=
      matrixFormCurvature_pullback φ C p u v
        (hC.differentiableAt (by simp)) (hφ.of_le (by simp))
    _ = complementCurvature K D.val (π₀ p)
          (mfderiv 𝓘(ℝ, CoordinateSpace) (𝓡 3) π₀ p u)
          (mfderiv 𝓘(ℝ, CoordinateSpace) (𝓡 3) π₀ p v) := by
      have hu := chart_derivative_eq_velocity a π₀ hsrc (hπ p hp) u
      have hv := chart_derivative_eq_velocity a π₀ hsrc (hπ p hp) v
      exact (congrArg₂ (matrixFormCurvature C (φ p)) hu hv).trans
        (complementCurvature_in_chart K D.val D.property.2 a (π₀ p) hsrc _ _).symm

/-- A smooth map into the given open domain is the identity on a smaller germ.
Outside the support of the bump it is constant at the center. -/
private theorem smooth_map_into_open_germ {Ω : Set CoordinateSpace} (hΩ : IsOpen Ω)
    {p : CoordinateSpace} (hp : p ∈ Ω) :
    ∃ r : CoordinateSpace → CoordinateSpace, ContDiff ℝ ∞ r ∧
      (∀ x, r x ∈ Ω) ∧ r =ᶠ[𝓝 p] id := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let β : ContDiffBump p := ⟨ε / 2, ε, by positivity, by linarith⟩
  let r := fun x : CoordinateSpace => p + β x • (x - p)
  have hb : ContDiff ℝ ∞ (fun x => β x) := β.contDiff
  have hr : ContDiff ℝ ∞ r :=
    contDiff_const.add (hb.smul (contDiff_id.sub contDiff_const))
  refine ⟨r, hr, ?_, ?_⟩
  · intro x
    by_cases hx : dist x p < ε
    · apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖p + β x • (x - p) - p‖ < ε
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt (dist_eq_norm x p ▸ hx)
    · have hb0 : β x = 0 := β.zero_of_le_dist (le_of_not_gt hx)
      simpa only [r, hb0, zero_smul, add_zero] using hp
  · filter_upwards [β.eventuallyEq_one] with x hx
    change β x = 1 at hx
    simp [r, hx, add_comm p]

/-- To apply global gauge covariance to the genuine open-domain germ, compose
both inputs with one smooth map into the domain and transport their derivatives
using equality in a neighborhood. -/
private theorem gauge_curvature_germ
    (A : CoordinateSpace → CoordinateSpace →L[ℝ] Matrix2)
    (g : CoordinateSpace → SU2) (Ω : Set CoordinateSpace) (hΩ : IsOpen Ω)
    (hA : ∀ x ∈ Ω, ContDiffAt ℝ ∞ A x)
    (hg : ∀ x ∈ Ω, ContDiffAt ℝ ∞ (fun y => (g y).val) x)
    (p : CoordinateSpace) (hp : p ∈ Ω) :
    ContDiffAt ℝ ∞ (gaugeTransformForm A g) p ∧
      ∀ u v, matrixFormCurvature (gaugeTransformForm A g) p u v =
        (g p).val * matrixFormCurvature A p u v * ((g p)⁻¹ : SU2).val := by
  obtain ⟨r, hr, hmap, hid⟩ := smooth_map_into_open_germ hΩ hp
  let A' := A ∘ r
  let g' := g ∘ r
  have hA' : ContDiff ℝ ∞ A' :=
    contDiff_iff_contDiffAt.mpr fun x => (hA (r x) (hmap x)).comp x hr.contDiffAt
  have hg' : ContDiff ℝ ∞ (fun x => (g' x).val) :=
    contDiff_iff_contDiffAt.mpr fun x => (hg (r x) (hmap x)).comp x hr.contDiffAt
  have hAgerm : A =ᶠ[𝓝 p] A' := hid.symm.fun_comp A
  have hggerm : g =ᶠ[𝓝 p] g' := hid.symm.fun_comp g
  have hval : (fun x => (g x).val) =ᶠ[𝓝 p] (fun x => (g' x).val) :=
    hggerm.fun_comp (fun y : SU2 => y.val)
  have hderiv : fderiv ℝ (fun x => (g x).val) =ᶠ[𝓝 p]
      fderiv ℝ (fun x => (g' x).val) := hval.fderiv
  have hBgerm : gaugeTransformForm A g =ᶠ[𝓝 p] gaugeTransformForm A' g' := by
    filter_upwards [hAgerm, hggerm, hderiv] with x hAx hgx hdx
    apply ContinuousLinearMap.ext
    intro u
    simp only [gaugeTransformForm_apply, hAx, hgx, hdx]
  have hB' := gaugeTransformForm_contDiff A' g' hA' hg'
  refine ⟨hB'.contDiffAt.congr_of_eventuallyEq hBgerm, ?_⟩
  intro u v
  calc
    matrixFormCurvature (gaugeTransformForm A g) p u v =
        matrixFormCurvature (gaugeTransformForm A' g') p u v :=
      curvature_eq_of_form_germ hBgerm u v
    _ = (g' p).val * matrixFormCurvature A' p u v * ((g' p)⁻¹ : SU2).val :=
      matrixFormCurvature_gaugeTransform A' g' hA' hg' p u v
    _ = (g p).val * matrixFormCurvature A p u v * ((g p)⁻¹ : SU2).val := by
      rw [← hggerm.eq_of_nhds, ← curvature_eq_of_form_germ hAgerm u v]

theorem the_true_coordinate_pullback_and_its_gauge_transform_have_the_actual_curvatures_on_every_open_germ :
  let E := EuclideanSpace ℝ (Fin 3)
    ∀ (K : Representative) (D : SmoothConnection K) (Ω : Set E) (π₀ : E → Complement K)
      (g : E → SU2), IsOpen Ω →
      (∀ p ∈ Ω, ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ π₀ p) →
      (∀ p ∈ Ω, ContDiffAt ℝ ∞ (fun v => (g v).val) p) →
      let d := fun p => mfderiv 𝓘(ℝ, E) (𝓡 3) π₀ p
      let A : E → E →L[ℝ] Matrix2 := coordinatePullback (𝓡 3) D.val π₀
      let B : E → E →L[ℝ] Matrix2 := gaugeTransformForm A g
      ∀ p ∈ Ω,
        ContDiffAt ℝ ∞ A p ∧ ContDiffAt ℝ ∞ B p ∧
        (∀ u, A p u ∈ su2 ∧ B p u ∈ su2) ∧
        (∀ u v, matrixFormCurvature A p u v =
          complementCurvature K D.val (π₀ p) (d p u) (d p v)) ∧
        ∀ u v, matrixFormCurvature B p u v =
          (g p).val * complementCurvature K D.val (π₀ p) (d p u) (d p v) *
          ((g p)⁻¹ : SU2).val := by
  dsimp only
  intro K D Ω π₀ g hΩ hπ hg p hp
  let A : CoordinateSpace → CoordinateSpace →L[ℝ] Matrix2 :=
    coordinatePullback (𝓡 3) D.val π₀
  have hA : ∀ x ∈ Ω, ContDiffAt ℝ ∞ A x := fun x hx =>
    (coordinate_pullback_germ K D Ω π₀ hΩ hπ x hx).1
  have hcurvature := (coordinate_pullback_germ K D Ω π₀ hΩ hπ p hp).2
  obtain ⟨hB, hconjugation⟩ := gauge_curvature_germ A g Ω hΩ hA hg p hp
  refine ⟨hA p hp, hB, ?_, hcurvature, ?_⟩
  · intro u
    have hsu : A p u ∈ su2 :=
      coordinatePullback_mem_su2 (𝓡 3) D.val π₀ p u (D.property.1 (π₀ p))
    exact ⟨hsu, gaugeTransformForm_mem_su2 A g p u hsu ((hg p hp).differentiableAt (by simp))⟩
  · intro u v
    exact (hconjugation u v).trans
      (congrArg (fun F => (g p).val * F * ((g p)⁻¹ : SU2).val) (hcurvature u v))

end KnotHolonomy.ProofExecution20261113.TrueComplementPullbackAndGaugeCurvatureOnOpenCoordinateGerms
