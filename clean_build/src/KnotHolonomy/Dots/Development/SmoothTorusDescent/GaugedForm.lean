import KnotHolonomy.Dots.Development.SmoothTorusDescent.TangentLift
import KnotHolonomy.Dots.Development.GaugeGeometry.LocalGauge

/-!
# Actual gauge transformation of the smooth torus one-form

The gauge is exactly the existing `gaugeOnTorus`. The derivative is its actual
manifold derivative and the domain remains the point-dependent torus tangent
space. Pullback identifies this formula with the accepted plane gauge form.
Actual su(2) range then follows by the proved surjectivity of the covering
map's derivative, rather than an assumed tangent trivialization.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- Gauge-transform the actual tangent-dependent torus form using the actual
descended gauge and its manifold derivative. -/
def gaugedTorusConnection (omega v : ℝ) (g : PeriodicGauge) (q : TorusSource) :
    TangentSpace torusModel q →L[ℝ] Matrix2 := LinearMap.toContinuousLinearMap {
  toFun u := (gaugeOnTorus g q : Matrix2) * torusConnection omega v q u *
      ((gaugeOnTorus g q)⁻¹ : SU2) -
    mvfderiv torusModel (fun r : TorusSource => (gaugeOnTorus g r : Matrix2)) q u *
      ((gaugeOnTorus g q)⁻¹ : SU2)
  map_add' := by
    intro u w
    simp only [map_add, mul_add, add_mul]
    abel
  map_smul' := by
    intro r w
    simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub,
      RingHom.id_apply] }

@[simp] theorem gaugedTorusConnection_apply (omega v : ℝ) (g : PeriodicGauge)
    (q : TorusSource) (u : TangentSpace torusModel q) :
    gaugedTorusConnection omega v g q u =
      (gaugeOnTorus g q : Matrix2) * torusConnection omega v q u *
        ((gaugeOnTorus g q)⁻¹ : SU2) -
      mvfderiv torusModel (fun r : TorusSource => (gaugeOnTorus g r : Matrix2)) q u *
        ((gaugeOnTorus g q)⁻¹ : SU2) := rfl

/-- The transformed torus form pulls back exactly to the already accepted plane form.
Only actual C¹ regularity of the original periodic gauge is needed. -/
theorem gaugedTorusConnection_pullback (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ 1 (fun p : Plane => (g.val p : Matrix2))) (p : Plane) :
    (gaugedTorusConnection omega v g (planeToTorus p)).comp
      (mfderiv 𝓘(ℝ, Plane) torusModel planeToTorus p) =
      (boundaryGaugeConnectionForm omega v g p).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  have hA := congrArg (fun L => L u) (torusConnection_pullback omega v p)
  have hG := congrArg (fun L => L u)
    (gaugeOnTorus_mvfderiv_pullback (by norm_num) (by simp) g hg p)
  simp only [ContinuousLinearMap.comp_apply] at hA hG ⊢
  rw [gaugedTorusConnection_apply, gaugeOnTorus_plane, hA, hG]
  rfl

/-- The exact original transformed coefficient is recovered on each actual lifted tangent. -/
theorem gaugedTorusConnection_liftedTangent (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ 1 (fun p : Plane => (g.val p : Matrix2))) (p w : Plane) :
    gaugedTorusConnection omega v g (planeToTorus p) (liftedTangent p w) =
      boundaryGaugeConnectionForm omega v g p w := by
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w))
    (gaugedTorusConnection_pullback omega v g hg p)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, liftedTangent] using h

/-- Actual su(2) range on every genuine torus tangent, using the proved lift-surjectivity. -/
theorem gaugedTorusConnection_mem_su2 (omega v : ℝ) (g : PeriodicGauge)
    (hg : ContDiff ℝ 1 (fun p : Plane => (g.val p : Matrix2)))
    (q : TorusSource) (u : TangentSpace torusModel q) :
    gaugedTorusConnection omega v g q u ∈ su2 := by
  obtain ⟨p, rfl⟩ := planeToTorus_surjective q
  obtain ⟨w, rfl⟩ := liftedTangent_surjective p u
  rw [gaugedTorusConnection_liftedTangent omega v g hg]
  exact boundaryGaugeConnection_mem_su2 omega v g p w
    ((hg.differentiable (by norm_num)) p)

end KnotHolonomy.Dots.Development.SmoothTorusDescent
