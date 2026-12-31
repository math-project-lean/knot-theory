import KnotHolonomy.Dots.Development.GaugeGeometry.LocalNativeFrameExistence
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementCurvature

/-!
# Actual complement coordinates for local full-SU2 parallel frames

Literal global flatness of the existing complement tensor implies actual zero
coordinate curvature throughout the true chart target. The genuine radial
frame existence theorem is then applied to these actual chart coefficients.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace Set Metric
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry

/-- The actual inverse-chart derivative lifts every model direction, and
the canonical chart velocity recovers it at every genuine chart-target point. -/
theorem complementChartVelocity_inverse_tangent (K : Representative) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (u : ComplementCoordinates) :
    chartVelocity K a ((extChartAt (𝓡 3) a).symm x)
      (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
        ((fromTangentSpace (𝕜 := ℝ) x).symm u)) = u := by
  have hi := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  change (fromTangentSpace (𝕜 := ℝ)
    (extChartAt (𝓡 3) a ((extChartAt (𝓡 3) a).symm x)))
    (mfderiv (𝓡 3) 𝓘(ℝ, ComplementCoordinates) (extChartAt (𝓡 3) a)
      ((extChartAt (𝓡 3) a).symm x)
      (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
        ((fromTangentSpace (𝕜 := ℝ) x).symm u))) = u
  rw [(extChartAt (𝓡 3) a).right_inv hx]
  have he := congrArg (fun L => L ((fromTangentSpace (𝕜 := ℝ) x).symm u)) hi
  change mfderiv (𝓡 3) 𝓘(ℝ, ComplementCoordinates) (extChartAt (𝓡 3) a)
    ((extChartAt (𝓡 3) a).symm x)
    (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
      ((fromTangentSpace (𝕜 := ℝ) x).symm u)) = (fromTangentSpace (𝕜 := ℝ) x).symm u at he
  exact (congrArg (fromTangentSpace (𝕜 := ℝ) x) he).trans
    ((fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply u)

/-- Actual zero complement curvature gives zero of the existing coordinate
curvature on the whole genuine inverse-chart domain, for all directions. -/
theorem complementChartForm_curvature_zero_of_flat (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (u v : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K A a) x u v = 0 := by
  have hc := complementCurvature_in_chart K A hreg a ((extChartAt (𝓡 3) a).symm x)
    ((extChartAt (𝓡 3) a).map_target hx)
    (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
      ((fromTangentSpace (𝕜 := ℝ) x).symm u))
    (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
      ((fromTangentSpace (𝕜 := ℝ) x).symm v))
  rw [(extChartAt (𝓡 3) a).right_inv hx,
    complementChartVelocity_inverse_tangent K a hx u,
    complementChartVelocity_inverse_tangent K a hx v] at hc
  rw [hflat _] at hc
  exact hc.symm

/-- Genuine local smooth full-SU2 matrix frames now follow from the actual
original form, its actual tangent smoothness/range, and its literal global
curvature equation on the fixed complement. The ball remains in its real chart. -/
theorem exists_complementChart_smooth_SU2_matrixFrame (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (a : Complement K) :
    ∃ r : ℝ, 0 < r ∧ ball (extChartAt (𝓡 3) a a) r ⊆ (extChartAt (𝓡 3) a).target ∧
      ∃ U : ComplementCoordinates → Matrix2,
        ContDiffOn ℝ ∞ U (ball (extChartAt (𝓡 3) a a) r) ∧
        (∀ x ∈ ball (extChartAt (𝓡 3) a a) r, U x ∈ SU2) ∧
        (∀ x ∈ ball (extChartAt (𝓡 3) a a) r, ∀ v : ComplementCoordinates,
          fderiv ℝ U x v = -(complementChartForm K A a x v * U x)) :=
  exists_local_smooth_SU2_parallel_matrixFrame (complementChartForm K A a)
    (isOpen_extChartAt_target (I := 𝓡 3) a) (complementChartForm_contDiffOn K A hreg a)
    (fun x _ v => complementChartForm_mem_su2 K A a hA x v)
    (fun _ hx u v => complementChartForm_curvature_zero_of_flat K A hreg hflat a hx u v)
    (mem_extChartAt_target a)

end KnotHolonomy.Dots.Development.GaugeGeometry
