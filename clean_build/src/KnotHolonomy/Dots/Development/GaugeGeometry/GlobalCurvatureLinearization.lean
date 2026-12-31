import KnotHolonomy.Dots.Development.GaugeGeometry.AffineCurvature
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementOneFormCoordinates

/-!
# Actual global curvature linearization on the canonical smooth one-form carrier

The affine family is the literal A+s·B, with B the existing inclusion of a native
smooth su2 one-form. Its genuine curvature is an exact quadratic polynomial. The
linear term is exactly native D1, and the quadratic coefficient is one commutator.
No Hodge star, integrated CS functional, Stokes formula or singular domain is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Actual coordinate pullback is linear in the original tangent form. -/
theorem complementChartForm_add_const_smul (K : Representative)
    (A B : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K) (s : ℝ) :
    complementChartForm K (A + s • B) a =
      complementChartForm K A a + s • complementChartForm K B a := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- The actual affine variation stays in the original su2 range. -/
theorem affineNativeOneForm_mem_su2 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2))
    (s : ℝ) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (A + s • su2FormToMatrix (𝓡 3) α) p u ∈ su2 :=
  su2.add_mem (hA p u) (su2.smul_mem s (α p u).property)

/-- The actual affine family consists of genuinely smooth canonical tangent
forms, with smoothness derived from the supplied native one-form carrier. -/
theorem affineNativeOneForm_contMDiff (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2)) (s : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => (A + s • su2FormToMatrix (𝓡 3) α) z.proj z.2) := by
  have hs : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 3) (Complement K) => s) := contMDiff_const
  exact hreg.add (hs.smul (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) α))

/-- Exact quadratic expansion of the existing actual global curvature.
The coefficient of s is the genuine native D1; the coefficient of s² is a
single literal matrix commutator, without a hidden wedge-bracket factor. -/
theorem complementCurvature_affine_expansion (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2))
    (s : ℝ) (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    complementCurvature K (A + s • su2FormToMatrix (𝓡 3) α) p u w =
      complementCurvature K A p u w +
        s • (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) α p u w : Matrix2) +
        s ^ 2 • ((α p u : Matrix2) * α p w - (α p w : Matrix2) * α p u) := by
  have hB := nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) α
  have hAC := (complementChartForm_contDiffAt K A hreg p (mem_extChartAt_target p)).differentiableAt (by simp)
  have hBC := (complementChartForm_contDiffAt K (su2FormToMatrix (𝓡 3) α) hB p
    (mem_extChartAt_target p)).differentiableAt (by simp)
  have hlocal := matrixFormCurvature_add_const_smul (complementChartForm K A p)
    (complementChartForm K (su2FormToMatrix (𝓡 3) α) p) (extChartAt (𝓡 3) p p)
    (chartVelocity K p p u) (chartVelocity K p p w) hAC hBC s
  have hpull := complementChartForm_add_const_smul K A (su2FormToMatrix (𝓡 3) α) p s
  have hcurv := complementCurvature_apply K (A + s • su2FormToMatrix (𝓡 3) α) p u w
  rw [hpull] at hcurv
  have hlinear := congrArg (fun M : Matrix2 => s • M)
    (nativeSmoothD1_complementChart_matrix K A hA α p u w).symm
  have hquadratic := congrArg₂ (fun X Y : Matrix2 => s ^ 2 • (X * Y - Y * X))
    (complementChartForm_center_apply K (su2FormToMatrix (𝓡 3) α) p u)
    (complementChartForm_center_apply K (su2FormToMatrix (𝓡 3) α) p w)
  have hsum := congrArg₂ (fun X Y : Matrix2 => X + Y)
    (congrArg₂ (fun X Y : Matrix2 => X + Y) (complementCurvature_apply K A p u w).symm hlinear)
    hquadratic
  exact hcurv.trans (hlocal.trans hsum)

/-- Genuine scalar derivative of the actual curvature curve at every
parameter. The quadratic contribution has exactly the coefficient 2*s. -/
theorem complementCurvature_affine_hasDerivAt (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2))
    (s : ℝ) (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    HasDerivAt (fun t : ℝ => complementCurvature K (A + t • su2FormToMatrix (𝓡 3) α) p u w)
      ((nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) α p u w : Matrix2) +
        (2 * s) • ((α p u : Matrix2) * α p w - (α p w : Matrix2) * α p u)) s := by
  have hB := nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) α
  have hAC := (complementChartForm_contDiffAt K A hreg p (mem_extChartAt_target p)).differentiableAt (by simp)
  have hBC := (complementChartForm_contDiffAt K (su2FormToMatrix (𝓡 3) α) hB p
    (mem_extChartAt_target p)).differentiableAt (by simp)
  have hd := matrixFormCurvature_affine_hasDerivAt (complementChartForm K A p)
    (complementChartForm K (su2FormToMatrix (𝓡 3) α) p) (extChartAt (𝓡 3) p p)
    (chartVelocity K p p u) (chartVelocity K p p w) hAC hBC s
  have he : (fun t : ℝ => complementCurvature K (A + t • su2FormToMatrix (𝓡 3) α) p u w) =
      (fun t : ℝ => matrixFormCurvature
        (complementChartForm K A p + t • complementChartForm K (su2FormToMatrix (𝓡 3) α) p)
        (extChartAt (𝓡 3) p p) (chartVelocity K p p u) (chartVelocity K p p w)) := by
    funext t
    rw [complementCurvature_apply, complementChartForm_add_const_smul]
  rw [← he, ← nativeSmoothD1_complementChart_matrix K A hA α p u w,
    complementChartForm_center_apply K (su2FormToMatrix (𝓡 3) α) p u,
    complementChartForm_center_apply K (su2FormToMatrix (𝓡 3) α) p w] at hd
  exact hd

/-- At the original connection, its actual curvature derivative is exactly
the same native D1 map used in the smooth closed/exact quotient. -/
theorem complementCurvature_linearization_hasDerivAt (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    HasDerivAt (fun t : ℝ => complementCurvature K (A + t • su2FormToMatrix (𝓡 3) α) p u w)
      (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) α p u w : Matrix2) 0 := by
  simpa only [mul_zero, zero_smul, add_zero] using
    complementCurvature_affine_hasDerivAt K A hA hreg α 0 p u w

/-- Vanishing of the actual curvature linearization is precisely native
D1-closedness. At a genuinely flat base connection this is the linearized
flatness condition; base flatness itself is not inferred here. -/
theorem nativeSmoothD1_eq_zero_iff_curvature_deriv_eq_zero (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2)) :
    nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) α = 0 ↔
      ∀ (p : Complement K) (u w : TangentSpace (𝓡 3) p),
        deriv (fun t : ℝ => complementCurvature K (A + t • su2FormToMatrix (𝓡 3) α) p u w) 0 = 0 := by
  constructor
  · intro hz p u w
    rw [(complementCurvature_linearization_hasDerivAt K A hA hreg α p u w).deriv]
    simp [hz]
  · intro hz
    funext p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    have h := hz p u w
    rw [(complementCurvature_linearization_hasDerivAt K A hA hreg α p u w).deriv] at h
    exact h

end KnotHolonomy.Dots.Development.GaugeGeometry
