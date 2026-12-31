import KnotHolonomy.Dots.Development.ImmersedCobordism.SphereNormalization

/-!
# Concrete inner-boundary orientation signs

The removed-side tests are identities about actual source and ambient coordinate
balls. Determinants use the fixed standard bases. They distinguish positive Circle
parametrization, the induced inner-boundary sign, and the sign reversal for an
incoming boundary. No bundled manifold-with-boundary orientation is assumed.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Actual positive angular velocity in the ordered real/imaginary source plane. -/
def sourceAngularVelocity (θ : ℝ) : E2 := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

theorem circlePoint_exp_coordinates (θ : ℝ) :
    circlePoint (Circle.exp θ) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  change KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates (Circle.exp θ) = _
  rw [KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im]
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem circlePoint_exp_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun t => circlePoint (Circle.exp t)) (sourceAngularVelocity θ) θ := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt θ
    (KnotHolonomy.Unknotting.DiagramEquivalence.Diagram.roundCurve_angular_hasDerivAt θ)
  convert h using 1
  · funext t
    exact KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im (Circle.exp t)
  · rfl

/-- The source-circle angular velocity is an actual derivative, not an assigned direction. -/
theorem innerSource_exp_hasDerivAt (p : E2) (r θ : ℝ) :
    HasDerivAt (fun t => innerSource p r (Circle.exp t)) (r • sourceAngularVelocity θ) θ :=
  ((circlePoint_exp_hasDerivAt θ).const_smul r).const_add p

/-- Two-frame determinant in the exact ordered source coordinates. -/
def sourceFrameDet (u v : E2) : ℝ :=
  Matrix.det (fun i j => (![u, v] : Fin 2 → E2) j i)

theorem source_radial_angular_det (r θ : ℝ) :
    sourceFrameDet (circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ) = r := by
  rw [circlePoint_exp_coordinates]
  simp only [sourceFrameDet, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.smul_apply, sourceAngularVelocity]
  change Real.cos θ * (r * Real.cos θ) - (r * -Real.sin θ) * Real.sin θ = r
  calc
    _ = r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = r := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- On the annulus inner boundary, the outward normal points toward the removed disk.
Thus the positive source Circle parametrization has negative induced boundary sign. -/
theorem source_inner_outward_angular_det (r θ : ℝ) :
    sourceFrameDet (-circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ) = -r := by
  calc
    _ = -sourceFrameDet (circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ) := by
      simp only [sourceFrameDet, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply]
      ring
    _ = -r := by rw [source_radial_angular_det]

/-- Reversing the angular tangent restores the induced annulus inner-boundary sign. -/
theorem source_inner_outward_reversed_det (r θ : ℝ) :
    sourceFrameDet (-circlePoint (Circle.exp θ)) (-(r • sourceAngularVelocity θ)) = r := by
  calc
    _ = -sourceFrameDet (-circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ) := by
      simp only [sourceFrameDet, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply]
      ring
    _ = r := by rw [source_inner_outward_angular_det, neg_neg]

/-- The radial sign really determines the removed side of the source boundary. -/
theorem source_radial_removed_side (p : E2) {r t : ℝ} (hrt : 0 < r + t) (z : Circle) :
    innerSource p (r + t) z ∈ Metric.ball p r ↔ t < 0 := by
  rw [Metric.mem_ball, innerSource_dist p hrt z]
  constructor <;> intro h <;> linarith

/-- Four-frame determinant in the fixed standard orientation of actual E4. -/
def ambientFrameDet (v : Fin 4 → E4) : ℝ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v

theorem ambientFrameDet_map (L : E4 →L[ℝ] E4) (v : Fin 4 → E4) :
    ambientFrameDet (L ∘ v) = LinearMap.det L.toLinearMap * ambientFrameDet v :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp L.toLinearMap v

theorem ambientFrameDet_neg_normal (v : Fin 4 → E4) :
    ambientFrameDet (Function.update v 0 (-v 0)) = -ambientFrameDet v := by
  unfold ambientFrameDet
  rw [AlternatingMap.map_update_neg, Function.update_eq_self]

/-- A positive Jacobian transports the standard outward-first sphere frame positively. -/
theorem ambient_outward_frame_pos (L : E4 →L[ℝ] E4)
    (hL : 0 < LinearMap.det L.toLinearMap) (v : Fin 4 → E4) (hv : 0 < ambientFrameDet v) :
    0 < ambientFrameDet (L ∘ v) := by
  rw [ambientFrameDet_map]
  exact mul_pos hL hv

/-- Reversing the first (outward radial) vector gives the negative boundary sign on
the punctured ambient manifold's inner sphere. An incoming boundary reverses this sign again. -/
theorem ambient_inner_boundary_frame_neg (L : E4 →L[ℝ] E4)
    (hL : 0 < LinearMap.det L.toLinearMap) (v : Fin 4 → E4) (hv : 0 < ambientFrameDet v) :
    ambientFrameDet (Function.update (L ∘ v) 0 (-L (v 0))) < 0 := by
  have hn := ambientFrameDet_neg_normal (L ∘ v)
  simp only [Function.comp_apply] at hn
  rw [hn]
  exact neg_neg_of_pos (ambient_outward_frame_pos L hL v hv)

theorem ambient_incoming_frame_pos (L : E4 →L[ℝ] E4)
    (hL : 0 < LinearMap.det L.toLinearMap) (v : Fin 4 → E4) (hv : 0 < ambientFrameDet v) :
    0 < -ambientFrameDet (Function.update (L ∘ v) 0 (-L (v 0))) :=
  neg_pos.mpr (ambient_inner_boundary_frame_neg L hL v hv)

/-- The constructed ambient chart's radial side agrees with the deleted actual ball.
Positive radial motion points into the retained side; negative motion points into the hole. -/
theorem ambient_radial_removed_side (e : OpenPartialHomeomorph E4 E4) {r t : ℝ}
    (hrt : 0 < r + t) (s : UnitS3)
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (hs : (r + t) • (s : E4) ∈ e.source) :
    e ((r + t) • (s : E4)) ∈ coordinateBall e r ↔ t < 0 := by
  have hnorm : ‖(r + t) • (s : E4)‖ = r + t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrt, mem_sphere_zero_iff_norm.mp s.property, mul_one]
  constructor
  · rintro ⟨v, hv, heq⟩
    have hv' := e.injOn (hsub (Metric.ball_subset_closedBall hv)) hs heq
    have hlt : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
    rw [hv', hnorm] at hlt
    linarith
  · intro ht
    refine ⟨(r + t) • (s : E4), ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    linarith


/-- The actual ambient radial path has the differential used in the frame sign formulas. -/
theorem coordinate_radial_hasDerivAt (e : OpenPartialHomeomorph E4 E4)
    (he : ContDiff ℝ ∞ e) (r : ℝ) (s : UnitS3) :
    HasDerivAt (fun t : ℝ => e ((r + t) • (s : E4)))
      (fderiv ℝ e (r • (s : E4)) (s : E4)) 0 := by
  have hs : HasDerivAt (fun t : ℝ => (r + t) • (s : E4)) (s : E4) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).smul_const (s : E4)
  have hed : HasFDerivAt e (fderiv ℝ e (r • (s : E4))) ((r + 0) • (s : E4)) := by
    simpa using (he.differentiable (by simp) (r • (s : E4))).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (r + t) • (s : E4))
    (l := e) 0 hed hs

/-- Negating the annulus inner-boundary orientation, as required for an incoming
knot, recovers the positive original Circle parametrization with determinant r. -/
theorem source_incoming_angular_det (r θ : ℝ) :
    -sourceFrameDet (-circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ) = r := by
  rw [source_inner_outward_angular_det, neg_neg]

/-- Apply the incoming-sphere sign comparison to the actual constructed chart derivative.
Together with the actual radial-side test, this records both required sign reversals. -/
theorem coordinate_incoming_frame_pos (e : OpenPartialHomeomorph E4 E4)
    (hpos : ∀ w ∈ e.source, 0 < LinearMap.det (fderiv ℝ e w).toLinearMap)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (s : UnitS3) (v : Fin 4 → E4) (hv0 : v 0 = (s : E4)) (hv : 0 < ambientFrameDet v) :
    0 < -ambientFrameDet (Function.update ((fderiv ℝ e (r • (s : E4))) ∘ v) 0
      (-(fderiv ℝ e (r • (s : E4)) (s : E4)))) := by
  have hs : r • (s : E4) ∈ e.source := by
    apply hsub
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp s.property]
  have h := ambient_incoming_frame_pos (fderiv ℝ e (r • (s : E4))) (hpos _ hs) v hv
  simpa only [hv0] using h

end KnotHolonomy.Dots.Development.ImmersedCobordism
