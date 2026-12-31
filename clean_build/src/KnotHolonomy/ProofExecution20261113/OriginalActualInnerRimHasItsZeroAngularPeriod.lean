import KnotHolonomy.ProofExecution20261113.OriginalInnerRimExtendsItsActualNormalCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalFilledInnerDirectionsHaveZeroAngularPeriod

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open KnotHolonomy.ProofExecution20261113.OriginalInnerRimExtendsItsActualNormalCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalFilledInnerDirectionsHaveZeroAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalActualInnerRimHasItsZeroAngularPeriod

theorem the_same_actual_inner_rim_has_zero_angular_period :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let g := punctureGeometry d
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let A := fun p => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (w : E2 → E2) (R : E4 →L[ℝ] E2),
      (∀ u, w u = R (fderiv ℝ g.chart.symm (d.map (g.center + u))
        (F (g.center + u) (basis2 0)))) ∧
      (∀ u ∈ Metric.closedBall (0 : E2) g.radius, ContDiffAt ℝ ∞ w u ∧ w u ≠ 0 ∧
        ∀ (s : Circle) (v : E2),
          (A (g.center + u)).mkQ (fderiv ℝ g.chart (sourcePlane u)
            (normalDirectionsCLM unknotRepresentative s v)) =
          (A (g.center + u)).mkQ (F (g.center + u) (basis2 0)) ↔ v = w u) ∧
      0 < g.radius ∧
      (∀ s : Circle,
        let u := g.radius • circlePoint s
        let p : E2 := (innerSourceCircle d s : E2)
        p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
        ∀ v : E2,
          (A p).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x))
            (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
          (A p).mkQ (F p (basis2 0)) ↔ v = g.radius⁻¹ • w u) ∧
      let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
      let F₀ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm
        (w (g.radius • circlePoint (Circle.exp t)))
      let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
      ContDiff ℝ ∞ F₀ ∧ (∀ t, F₀ t ≠ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F₀ t) = 0 ∧
      ContDiff ℝ ∞ F₁ ∧ (∀ t, F₁ t ≠ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F₁ t) = 0 ∧
      ∀ v : Circle → E2,
        (∀ s : Circle,
          let p : E2 := (innerSourceCircle d s : E2)
          (A p).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x))
            (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s (v s))) =
          (A p).mkQ (F p (basis2 0))) →
        v = z ∧ (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate
          (fun a => Complex.orthonormalBasisOneI.repr.symm (v (Circle.exp a))) t) = 0 := by
  intro K d g F A
  obtain ⟨w,R,hw,hball,hpos,hrim⟩ :=
    the_actual_inner_rim_extends_its_nonzero_normal_coordinates d
  refine ⟨w,R,hw,hball,hpos,hrim,?_⟩
  intro z F₀ F₁
  have hmem (u : E2) (hu : ‖u‖ ≤ g.radius) : u ∈ Metric.closedBall (0 : E2) g.radius :=
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hu)
  obtain ⟨h0,n0,i0,scaled⟩ := the_same_filled_inner_directions_have_zero_angular_period
    w g.radius hpos (fun u hu => (hball u (hmem u hu)).1)
      (fun u hu => (hball u (hmem u hu)).2.1)
  obtain ⟨h1,n1,i1⟩ := scaled g.radius⁻¹ (inv_pos.mpr hpos)
  refine ⟨h0,n0,i0,h1,n1,i1,?_⟩
  intro v hv
  have eq : v = z := funext fun s => ((hrim s).2.2 (v s)).mp (hv s)
  exact ⟨eq,by rw [eq]; exact i1⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let g := punctureGeometry d
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let A := fun p => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (w : E2 → E2) (R : E4 →L[ℝ] E2),
      (∀ u, w u = R (fderiv ℝ g.chart.symm (d.map (g.center + u))
        (F (g.center + u) (basis2 0)))) ∧
      (∀ u ∈ Metric.closedBall (0 : E2) g.radius, ContDiffAt ℝ ∞ w u ∧ w u ≠ 0 ∧
        ∀ (s : Circle) (v : E2),
          (A (g.center + u)).mkQ (fderiv ℝ g.chart (sourcePlane u)
            (normalDirectionsCLM unknotRepresentative s v)) =
          (A (g.center + u)).mkQ (F (g.center + u) (basis2 0)) ↔ v = w u) ∧
      0 < g.radius ∧
      (∀ s : Circle,
        let u := g.radius • circlePoint s
        let p : E2 := (innerSourceCircle d s : E2)
        p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
        ∀ v : E2,
          (A p).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x))
            (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
          (A p).mkQ (F p (basis2 0)) ↔ v = g.radius⁻¹ • w u) ∧
      let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
      let F₀ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm
        (w (g.radius • circlePoint (Circle.exp t)))
      let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
      ContDiff ℝ ∞ F₀ ∧ (∀ t, F₀ t ≠ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F₀ t) = 0 ∧
      ContDiff ℝ ∞ F₁ ∧ (∀ t, F₁ t ≠ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F₁ t) = 0 ∧
      ∀ v : Circle → E2,
        (∀ s : Circle,
          let p : E2 := (innerSourceCircle d s : E2)
          (A p).mkQ (fderiv ℝ (fun x : E4 => g.chart (g.radius • x))
            (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s (v s))) =
          (A p).mkQ (F p (basis2 0))) →
        v = z ∧ (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate
          (fun a => Complex.orthonormalBasisOneI.repr.symm (v (Circle.exp a))) t) = 0 := the_same_actual_inner_rim_has_zero_angular_period

end KnotHolonomy.ProofExecution20261113.OriginalActualInnerRimHasItsZeroAngularPeriod
