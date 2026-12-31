import KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
import KnotHolonomy.Topology.ComplexLinearLocalWinding
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
Actual positive small normal circles in one explicit common complex coordinate.
The local transition and its positive actual derivative are supplied by the
SAME-packet theorem, and continuity is obtained on a genuine open neighborhood.
No canonical agreement of an arbitrary chosen complex coordinate with a global
normal orientation is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle

open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The actual transition in the same explicit complex coordinate at both ends. -/
def complexTransition (c : Plane ≃L[ℝ] ℂ) (f : Plane → Plane) : ℂ → ℂ :=
  fun z => c (f (c.symm z))

/-- The actual derivative conjugated by that same coordinate equivalence. -/
def complexDerivative (c : Plane ≃L[ℝ] ℂ) (f : Plane → Plane) : ℂ →L[ℝ] ℂ :=
  c.toContinuousLinearMap.comp
    ((fderiv ℝ f 0).comp c.symm.toContinuousLinearMap)

/-- The literal radius-r incoming normal circle in the actual ambient chart. -/
def incomingCircle (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (r : ℝ) : Circle → SphereChart.E4 :=
  fun z => E.symm (a,c.symm (r • (z : ℂ)))

/-- Transparent data and proved assertions for an actual small coordinate circle.
The last field concerns the literal phase-normalized outgoing coordinate map.
All fields, including derivative positivity and winding, are constructed below. -/
structure PositiveCoordinateCircle (c : Plane ≃L[ℝ] ℂ)
    (f : Plane → Plane) (V : Set Plane) where
  derivative_positive : 0 < (realMatrix (complexDerivative c f)).det
  δ : ℝ
  r : ℝ
  domain_positive : 0 < δ
  radius_positive : 0 < r
  radius_lt_domain : r < δ
  maps_to_neighborhood : ∀ z : ℂ, ‖z‖ < δ → c.symm z ∈ V
  continuous : ContinuousOn (complexTransition c f) (Metric.ball (0 : ℂ) δ)
  error : ∀ z : ℂ, ‖z‖ < δ →
    ‖complexTransition c f z - complexDerivative c f z‖ ≤
      (linearGap (complexDerivative c f) / 2) * ‖z‖
  winding :
    FundamentalGroup.mapOfEq
      (basedDirectionMap
        (derivativeCircleMap (complexTransition c f) (complexDerivative c f)
          derivative_positive.ne' δ r radius_positive radius_lt_domain continuous error))
      (basedDirectionMap_one _) positiveClass = positiveClass

private theorem realMatrix_det_eq_linearMap_det (J : ℂ →L[ℝ] ℂ) :
    (realMatrix J).det = LinearMap.det J.toLinearMap := by
  have hMatrix : realMatrix J =
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI J.toLinearMap := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realMatrix, LinearMap.toMatrix_apply]
  rw [hMatrix]
  exact LinearMap.det_toMatrix Complex.basisOneI J.toLinearMap

/-- Coordinate conjugation preserves the actual determinant, regardless of the
orientation of c itself; the same c occurs at both ends. -/
private theorem complexDerivative_det
    (c : Plane ≃L[ℝ] ℂ) (f : Plane → Plane) :
    (realMatrix (complexDerivative c f)).det =
      LinearMap.det (fderiv ℝ f 0).toLinearMap := by
  rw [realMatrix_det_eq_linearMap_det]
  change LinearMap.det
      ((c.toLinearEquiv : Plane →ₗ[ℝ] ℂ) ∘ₗ
        (fderiv ℝ f 0).toLinearMap ∘ₗ
          (c.symm.toLinearEquiv : ℂ →ₗ[ℝ] Plane)) = _
  exact LinearMap.det_conj (fderiv ℝ f 0).toLinearMap c.toLinearEquiv

private theorem actual_small_coordinate_circle
    (c : Plane ≃L[ℝ] ℂ) (f : Plane → Plane)
    (hPos : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap)
    (h0 : f 0 = 0) (V : Set Plane)
    (hVopen : IsOpen V) (hV0 : (0 : Plane) ∈ V)
    (hSmooth : ContDiffOn ℝ ∞ f V) :
    Nonempty (PositiveCoordinateCircle c f V) := by
  have hDiff : DifferentiableAt ℝ f 0 :=
    ((hSmooth 0 hV0).contDiffAt (hVopen.mem_nhds hV0)).differentiableAt (by simp)
  have hInner : HasFDerivAt (fun z : ℂ => f (c.symm z))
      ((fderiv ℝ f 0).comp c.symm.toContinuousLinearMap) 0 := by
    have hf : HasFDerivAt f (fderiv ℝ f 0) (c.symm 0) := by
      simpa only [map_zero] using hDiff.hasFDerivAt
    exact hf.comp 0 c.symm.toContinuousLinearMap.hasFDerivAt
  have hDer : HasFDerivAt (complexTransition c f) (complexDerivative c f) 0 :=
    c.toContinuousLinearMap.hasFDerivAt.comp 0 hInner
  have hZero : complexTransition c f 0 = 0 := by
    simp only [complexTransition, map_zero, h0]
  have hJ : 0 < (realMatrix (complexDerivative c f)).det := by
    rw [complexDerivative_det]
    exact hPos
  obtain ⟨η,hη,hError⟩ :=
    exists_derivative_error_radius hDer hZero hJ.ne'
  have hWopen : IsOpen (c.symm ⁻¹' V) := hVopen.preimage c.symm.continuous
  have hW0 : (0 : ℂ) ∈ c.symm ⁻¹' V := by
    simpa only [mem_preimage, map_zero] using hV0
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hW0)
  let δ : ℝ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  have hMaps : ∀ z : ℂ, ‖z‖ < δ → c.symm z ∈ V := by
    intro z hz
    apply hBall
    simpa only [Metric.mem_ball, dist_zero_right] using
      lt_of_lt_of_le hz (min_le_left ε η)
  have hContinuous : ContinuousOn (complexTransition c f) (Metric.ball (0 : ℂ) δ) := by
    have hf : ContinuousOn f (c.symm '' Metric.ball (0 : ℂ) δ) :=
      hSmooth.continuousOn.mono (by
        rintro _ ⟨z,hz,rfl⟩
        exact hMaps z (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
    exact c.continuous.comp_continuousOn'
      (hf.comp' c.symm.continuous.continuousOn (by intro z hz; exact ⟨z,hz,rfl⟩))
  have hEstimate : ∀ z : ℂ, ‖z‖ < δ →
      ‖complexTransition c f z - complexDerivative c f z‖ ≤
        (linearGap (complexDerivative c f) / 2) * ‖z‖ := by
    intro z hz
    exact hError z (lt_of_lt_of_le hz (min_le_right ε η))
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  exact ⟨{
    derivative_positive := hJ
    δ := δ
    r := r
    domain_positive := hδ
    radius_positive := hr
    radius_lt_domain := hrδ
    maps_to_neighborhood := hMaps
    continuous := hContinuous
    error := hEstimate
    winding := positive_derivative_circle_winding
      (complexTransition c f) (complexDerivative c f) hJ δ r hr hrδ
        hContinuous hEstimate }⟩

/-- For every original witness and every supplied SAME packet, literal local
normal circles have positive outgoing winding in the one explicitly chosen c.
The incoming physical circle lies in both actual chart sources and avoids the
whole original P.K. The pointwise chart family need not vary continuously. -/
theorem ball_safe_packet_actual_positive_normal_circles
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
        ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
          (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
          C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
          (∀ d1 ∈ C, ∀ d2 ∈ C,
            ∀ y ∈ (d1.symm.trans d2).source,
              0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
          ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
            ∀ (p q : P.Sigma) (x : SphereChart.E4),
              x ∈ P.K → x ∈ (A p).E.source → x ∈ (A q).E.source →
              let a := ((A p).E x).1
              let f : Plane → Plane := fun z => ((A q).E ((A p).E.symm (a,z))).2
              0 < LinearMap.det (fderiv ℝ f 0).toLinearMap ∧ f 0 = 0 ∧
                ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
                  (∀ z ∈ V, (a,z) ∈ (A p).E.target ∧
                    (A p).E.symm (a,z) ∈ (A q).E.source) ∧
                  ContDiffOn ℝ ∞ f V ∧
                  ∃ D : PositiveCoordinateCircle c f V,
                    Continuous (incomingCircle c (A p).E a D.r) ∧
                    ∀ z : Circle,
                      incomingCircle c (A p).E a D.r z ∈ (A p).E.source ∧
                      incomingCircle c (A p).E a D.r z ∈ (A q).E.source ∧
                      incomingCircle c (A p).E a D.r z ∉ P.K := by
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hTransitions⟩ :=
    ball_safe_packet_actual_positive_normal_transitions e m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,?_⟩
  intro p q x hx hxA hxB
  let a := ((A p).E x).1
  let f : Plane → Plane := fun z => ((A q).E ((A p).E.symm (a,z))).2
  obtain ⟨hPos,h0,V,hVopen,hV0,hDomain,hSmooth⟩ :=
    hTransitions p q x hx hxA hxB
  obtain ⟨D⟩ := actual_small_coordinate_circle c f hPos h0 V hVopen hV0 hSmooth
  have hRadius : ∀ z : Circle, ‖D.r • (z : ℂ)‖ < D.δ := by
    intro z
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos D.radius_positive,
      Circle.norm_coe, mul_one] using D.radius_lt_domain
  have hTarget : ∀ z : Circle, (a,c.symm (D.r • (z : ℂ))) ∈ (A p).E.target := by
    intro z
    exact (hDomain _ (D.maps_to_neighborhood _ (hRadius z))).1
  have hOutSource : ∀ z : Circle,
      incomingCircle c (A p).E a D.r z ∈ (A q).E.source := by
    intro z
    exact (hDomain _ (D.maps_to_neighborhood _ (hRadius z))).2
  have hContinuous : Continuous (incomingCircle c (A p).E a D.r) := by
    exact (A p).E.symm.continuousOn.comp_continuous
      (continuous_const.prodMk (c.symm.continuous.comp (by fun_prop))) hTarget
  refine ⟨hPos,h0,V,hVopen,hV0,hDomain,hSmooth,D,hContinuous,?_⟩
  intro z
  have hInSource : incomingCircle c (A p).E a D.r z ∈ (A p).E.source :=
    (A p).E.map_target (hTarget z)
  refine ⟨hInSource,hOutSource z,?_⟩
  intro hzK
  have hzRange : incomingCircle c (A p).E a D.r z ∈ range P.iSigma :=
    ⟨ULift.up (⟨incomingCircle c (A p).E a D.r z,hzK⟩ : ↥P.K),rfl⟩
  have hZero := ((A p).whole_zero _ hInSource).mp hzRange
  change ((A p).E ((A p).E.symm (a,c.symm (D.r • (z : ℂ))))).2 = 0 at hZero
  rw [(A p).E.right_inv (hTarget z)] at hZero
  have hComplexZero : D.r • (z : ℂ) = 0 := by
    simpa only [c.apply_symm_apply, map_zero] using congrArg c hZero
  exact (smul_ne_zero D.radius_positive.ne' (Circle.coe_ne_zero z)) hComplexZero

end KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
