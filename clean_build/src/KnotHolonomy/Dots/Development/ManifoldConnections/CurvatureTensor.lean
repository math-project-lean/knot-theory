import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementRegularity
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# A single chart-independent curvature tensor on the actual open complement

The tensor is obtained by bundling and evaluating the existing
`GaugeGeometry.matrixFormCurvature` in an actual centered chart. The proved
chart-overlap law shows that every other actual chart gives the same value.
No replacement local curvature formula, manifold, or metric is introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Bundle the existing coordinate curvature; the underlying formula is unchanged. -/
def coordinateCurvatureBilinear
    (A : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    (x : ComplementCoordinates) : ComplementCoordinates →L[ℝ] ComplementCoordinates →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap {
    toFun u := LinearMap.toContinuousLinearMap {
      toFun w := matrixFormCurvature A x u w
      map_add' := by
        intro v w
        simp only [matrixFormCurvature, map_add, add_apply, mul_add, add_mul]
        noncomm_ring
      map_smul' := by
        intro r w
        simp only [matrixFormCurvature, map_smul, smul_apply, RingHom.id_apply,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub, smul_add] }
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro w
      change matrixFormCurvature A x (u + v) w =
        matrixFormCurvature A x u w + matrixFormCurvature A x v w
      simp only [matrixFormCurvature, map_add, add_apply, add_mul, mul_add]
      noncomm_ring
    map_smul' := by
      intro r u
      apply ContinuousLinearMap.ext
      intro w
      change matrixFormCurvature A x (r • u) w = r • matrixFormCurvature A x u w
      simp only [matrixFormCurvature, map_smul, smul_apply,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub, smul_add] }

@[simp] theorem coordinateCurvatureBilinear_apply
    (A : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    (x u w : ComplementCoordinates) :
    coordinateCurvatureBilinear A x u w = matrixFormCurvature A x u w := rfl

theorem coordinateCurvatureBilinear_self
    (A : ComplementCoordinates → ComplementCoordinates →L[ℝ] Matrix2)
    (x u : ComplementCoordinates) : coordinateCurvatureBilinear A x u u = 0 := by
  simp [coordinateCurvatureBilinear_apply, matrixFormCurvature]

/-- Genuine coordinate velocity of an actual complement tangent in an actual chart. -/
def chartVelocity (K : Representative) (a p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] ComplementCoordinates :=
  mvfderiv (𝓡 3) (extChartAt (𝓡 3) a) p

/-- Actual chart velocities transform by the actual derivative of the chart transition. -/
theorem chartVelocity_transition (K : Representative) (a b p : Complement K)
    (ha : p ∈ (extChartAt (𝓡 3) a).source) (hb : p ∈ (extChartAt (𝓡 3) b).source)
    (u : TangentSpace (𝓡 3) p) :
    fderiv ℝ (complementTransition K a b) (extChartAt (𝓡 3) a p)
      (chartVelocity K a p u) = chartVelocity K b p u := by
  have hx := (extChartAt (𝓡 3) a).map_source ha
  have hi : (extChartAt (𝓡 3) a).symm (extChartAt (𝓡 3) a p) = p :=
    (extChartAt (𝓡 3) a).left_inv ha
  have hbinv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ComplementCoordinates)
      (extChartAt (𝓡 3) b) ((extChartAt (𝓡 3) a).symm (extChartAt (𝓡 3) a p)) := by
    rw [hi]
    exact (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
      (by simpa only [extChartAt_source] using hb)).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp (extChartAt (𝓡 3) a p) hbinv
    ((complementChartInverse_contMDiffAt K a hx).mdifferentiableAt (by simp))
  change mvfderiv 𝓘(ℝ, ComplementCoordinates) (complementTransition K a b)
      (extChartAt (𝓡 3) a p) = _ at hchain
  rw [mvfderiv_eq_fderiv, hi] at hchain
  have hinverse := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 3) ha
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinverse
  have he := congrArg (fun L => L (mfderiv (𝓡 3) 𝓘(ℝ, ComplementCoordinates)
    (extChartAt (𝓡 3) a) p u)) hchain
  change fderiv ℝ (complementTransition K a b) (extChartAt (𝓡 3) a p)
      (chartVelocity K a p u) =
    chartVelocity K b p ((mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3)
      (extChartAt (𝓡 3) a).symm (extChartAt (𝓡 3) a p))
        (mfderiv (𝓡 3) 𝓘(ℝ, ComplementCoordinates) (extChartAt (𝓡 3) a) p u)) at he
  have hu := congrArg (fun L => L u) hinverse
  rw [show (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3)
      (extChartAt (𝓡 3) a).symm (extChartAt (𝓡 3) a p))
        (mfderiv (𝓡 3) 𝓘(ℝ, ComplementCoordinates) (extChartAt (𝓡 3) a) p u) = u from hu] at he
  exact he

/-- The derived actual global curvature tensor, with both tangent arguments explicit. -/
def complementCurvature (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] Matrix2 := by
  let C := coordinateCurvatureBilinear (complementChartForm K B p) (extChartAt (𝓡 3) p p)
  let L := chartVelocity K p p
  exact (L.precomp Matrix2).comp (C.comp L)

@[simp] theorem complementCurvature_apply (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K)
    (u w : TangentSpace (𝓡 3) p) :
    complementCurvature K B p u w = matrixFormCurvature (complementChartForm K B p)
      (extChartAt (𝓡 3) p p) (chartVelocity K p p u) (chartVelocity K p p w) := rfl

/-- This tensor is alternating, not merely an arbitrary two-slot coefficient function. -/
theorem complementCurvature_self (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) : complementCurvature K B p u u = 0 := by
  simp [complementCurvature_apply, matrixFormCurvature]

/-- Independence of the centered-chart choice: every actual chart computes the
same tensor, by the previously proved existing-curvature overlap law. -/
theorem complementCurvature_in_chart (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => B u.proj u.2))
    (a p : Complement K) (ha : p ∈ (extChartAt (𝓡 3) a).source)
    (u w : TangentSpace (𝓡 3) p) :
    complementCurvature K B p u w = matrixFormCurvature (complementChartForm K B a)
      (extChartAt (𝓡 3) a p) (chartVelocity K a p u) (chartVelocity K a p w) := by
  have hp : p ∈ (extChartAt (𝓡 3) p).source := mem_extChartAt_source p
  have hx : extChartAt (𝓡 3) p p ∈ (complementTransition K p a).source := by
    apply (complementTransition_source K p a _).mpr
    exact ⟨mem_extChartAt_target p, by simpa only [extChartAt_to_inv] using ha⟩
  have h := matrixFormCurvature_complementChartForm_overlap_of_smooth K B hB p a hx
    (chartVelocity K p p u) (chartVelocity K p p w)
  rw [chartVelocity_transition K p a p hp ha u, chartVelocity_transition K p a p hp ha w] at h
  simpa only [complementCurvature_apply, complementTransition_apply, extChartAt_to_inv] using h

end KnotHolonomy.Dots.Development.ManifoldConnections
