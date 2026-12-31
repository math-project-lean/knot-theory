import KnotHolonomy.Dots.Development.ImmersedCobordism.UniformCollarEnds

/-!
# Boundary-first collar orientation versus radial-first normal coordinates

The collar products are sphere-first and time-last. The earlier radial chart
Jacobian computations are radial-first. The actual permutation is proved here;
the induced inner boundary and incoming sphere orientations are distinguished explicitly.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Moving the radial first vector to the last slot reverses four-dimensional orientation. -/
theorem ambientFrameDet_radial_last (v : Fin 4 → E4) :
    ambientFrameDet ![v 1, v 2, v 3, v 0] = -ambientFrameDet v := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have heq : (![v 1, v 2, v 3, v 0] : Fin 4 → E4) = v ∘ σ := by
    funext i
    fin_cases i <;> rfl
  rw [heq, ambientFrameDet, AlternatingMap.map_perm]
  norm_num [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap', ambientFrameDet]

/-- The actual derivative frame reordered to boundary coordinates first and retained time last. -/
def collarProductFrame (L : E4 →L[ℝ] E4) : Fin 4 → E4 :=
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  ![L (b 1), L (b 2), L (b 3), L (b 0)]

theorem collarProductFrame_det (L : E4 →L[ℝ] E4) :
    ambientFrameDet (collarProductFrame L) = -LinearMap.det L.toLinearMap := by
  rw [collarProductFrame, ambientFrameDet_radial_last
    (fun i => L ((EuclideanSpace.basisFun (Fin 4) ℝ) i))]
  have hh := ambientFrameDet_map L (EuclideanSpace.basisFun (Fin 4) ℝ)
  rw [show ambientFrameDet (EuclideanSpace.basisFun (Fin 4) ℝ) = 1 from
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_self, mul_one] at hh
  simpa only [Function.comp_def] using congrArg (fun a : ℝ => -a) hh

/-- The outer knot's actual radial normal form has positive boundary-first,
retained-time-last ambient orientation. -/
theorem outer_collar_product_frame_pos (K : Representative) (z : Circle) :
    0 < ambientFrameDet (collarProductFrame (fderiv ℝ (radialAmbient K z 1 (-1)) 0)) := by
  rw [collarProductFrame_det]
  exact neg_pos.mpr (outer_radialAmbient_jacobian_neg K z)

/-- The inner standard sphere is the incoming sphere orientation. Its
sphere-first/time-last product has negative ambient sign; the incoming
time-first convention instead has the positive Jacobian proved earlier. -/
theorem inner_collar_product_frame_neg (d : ImmersedDisk K) (z : Circle) :
    ambientFrameDet (collarProductFrame (fderiv ℝ
      ((punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z (punctureGeometry d).radius 1) 0)) < 0 := by
  rw [collarProductFrame_det]
  exact neg_neg_of_pos (inner_normal_form_jacobian_pos d z)

/-- Replacing the standard incoming sphere frame by the induced inner-boundary
frame reverses one sphere tangent vector. The induced-boundary-first and inward-
time-last convention has positive ambient sign. This is not a second reversal
of the already standard-oriented incoming sphere. -/
theorem inner_collar_induced_boundary_product_frame_pos (d : ImmersedDisk K) (z : Circle) :
    let v := collarProductFrame (fderiv ℝ
      ((punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z (punctureGeometry d).radius 1) 0)
    0 < ambientFrameDet (Function.update v 0 (-v 0)) := by
  dsimp only
  rw [ambientFrameDet_neg_normal]
  exact neg_pos.mpr (inner_collar_product_frame_neg d z)

end KnotHolonomy.Dots.Development.ImmersedCobordism
