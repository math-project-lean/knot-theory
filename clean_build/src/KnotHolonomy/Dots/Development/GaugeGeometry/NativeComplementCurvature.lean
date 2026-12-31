import KnotHolonomy.Dots.Development.GaugeGeometry.NativeVariableCurvature
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePullback
import KnotHolonomy.Dots.Development.ManifoldConnections.CurvatureTensor

/-!
# Actual complement curvature identified through native chart derivatives

The global curvature is exactly the separately constructed complementCurvature.
Native chart derivatives are evaluations of the existing pulled-back native
connection. The first-order chain rule links them to the original connection;
the actual second-derivative commutator computes that existing global tensor.
Variable coordinate fields retain their genuine Lie-bracket correction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Actual native coordinate evaluation of the actual complement tangent
form in its actual chart. No alternate curvature or connection carrier. -/
def complementChartNativeDerivative (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (a : Complement K) (Φ : ComplementCoordinates → su2) (x u : ComplementCoordinates) : su2 :=
  coordinateNativeDerivative (complementChartForm K A a)
    (fun q v => coordinatePullback_mem_su2 (𝓡 3) A (extChartAt (𝓡 3) a).symm q v
      (hA ((extChartAt (𝓡 3) a).symm q))) Φ x u

/-- At the actual chart center, the native chart derivative equals the
original native connection on the original tangent vector. -/
theorem complementChartNativeDerivative_center (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (σ : Complement K → su2) (p : Complement K) (u : TangentSpace (𝓡 3) p)
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) σ p) :
    complementChartNativeDerivative K A hA p (fun x => σ ((extChartAt (𝓡 3) p).symm x))
      (extChartAt (𝓡 3) p p) (chartVelocity K p p u) =
      nativeAdjointConnection (𝓡 3) A hA σ p u := by
  have hi := (complementChartInverse_contMDiffAt K p (mem_extChartAt_target p)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) σ
      ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p)) := by
    simpa only [extChartAt_to_inv] using hσ
  have h := coordinateNativeDerivative_pullback_section (𝓡 3) A hA
    (extChartAt (𝓡 3) p).symm σ (extChartAt (𝓡 3) p p) (chartVelocity K p p u) hi hs
  have hc := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 3) (mem_extChartAt_source p)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hc
  have hu := congrArg (fun L => L u) hc
  simp only [ContinuousLinearMap.comp_apply] at hu
  simp only [chartVelocity, mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [hu] at h
  convert h using 1
  · rfl
  · change nativeAdjointConnection (𝓡 3) A hA σ p u =
      nativeAdjointConnection (𝓡 3) A hA σ
        ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p)) u
    rw [extChartAt_to_inv (I := 𝓡 3) p]

/-- The actual centered chart section has genuine local C² regularity from
actual pointwise manifold regularity, without a global chart extension. -/
theorem complementChartSection_contDiffAt_two (K : Representative)
    (σ : Complement K → su2) (p : Complement K)
    (hσ : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) 2 σ p) :
    ContDiffAt ℝ 2 (fun x => σ ((extChartAt (𝓡 3) p).symm x)) (extChartAt (𝓡 3) p p) := by
  have hi := (complementChartInverse_contMDiffAt K p (mem_extChartAt_target p)).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) 2 σ
      ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p)) := by
    simpa only [extChartAt_to_inv] using hσ
  simpa only [contMDiffAt_iff_contDiffAt, Function.comp_def] using hs.comp _ hi

/-- The separately constructed global complement curvature tensor has
actual su2 range, derived from the genuine range of the original tangent form. -/
theorem complementCurvature_mem_su2 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) : complementCurvature K A p u w ∈ su2 := by
  rw [complementCurvature_apply]
  exact matrixFormCurvature_mem_su2_at (complementChartForm K A p)
    (fun q v => coordinatePullback_mem_su2 (𝓡 3) A (extChartAt (𝓡 3) p).symm q v
      (hA ((extChartAt (𝓡 3) p).symm q))) _ _ _
    ((complementChartForm_contDiffAt K A hreg p (mem_extChartAt_target p)).differentiableAt (by simp))

/-- Genuine native chart commutators compute the already constructed actual
complement curvature tensor on arbitrary original tangent vectors. -/
theorem complementCurvature_native_chart_commutator (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (p : Complement K) (u w : TangentSpace (𝓡 3) p)
    (hσ : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) 2 σ p) :
    let x := extChartAt (𝓡 3) p p
    let Φ := fun y => σ ((extChartAt (𝓡 3) p).symm y)
    let v := chartVelocity K p p u
    let z := chartVelocity K p p w
    (complementChartNativeDerivative K A hA p (fun y => complementChartNativeDerivative K A hA p Φ y z) x v : Matrix2) -
      (complementChartNativeDerivative K A hA p (fun y => complementChartNativeDerivative K A hA p Φ y v) x z : Matrix2) =
      complementCurvature K A p u w * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p u w := by
  dsimp only
  have hc := coordinateNativeDerivative_curvature_commutator (complementChartForm K A p)
    (fun q v => coordinatePullback_mem_su2 (𝓡 3) A (extChartAt (𝓡 3) p).symm q v
      (hA ((extChartAt (𝓡 3) p).symm q)))
    (fun x => σ ((extChartAt (𝓡 3) p).symm x)) (extChartAt (𝓡 3) p p)
    (chartVelocity K p p u) (chartVelocity K p p w)
    ((complementChartForm_contDiffAt K A hreg p (mem_extChartAt_target p)).of_le (by simp))
    (complementChartSection_contDiffAt_two K σ p hσ)
  simpa only [complementChartNativeDerivative, complementCurvature_apply, extChartAt_to_inv] using hc

/-- For actual varying coordinate fields, the native commutator with its
actual Lie-bracket correction computes the same existing global tensor. -/
theorem complementCurvature_native_chart_vectorFields (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (p : Complement K) (u w : TangentSpace (𝓡 3) p)
    (hσ : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) 2 σ p)
    (X Y : ComplementCoordinates → ComplementCoordinates)
    (hX : DifferentiableAt ℝ X (extChartAt (𝓡 3) p p))
    (hY : DifferentiableAt ℝ Y (extChartAt (𝓡 3) p p))
    (hXu : X (extChartAt (𝓡 3) p p) = chartVelocity K p p u)
    (hYw : Y (extChartAt (𝓡 3) p p) = chartVelocity K p p w) :
    let x := extChartAt (𝓡 3) p p
    let Φ := fun y => σ ((extChartAt (𝓡 3) p).symm y)
    (complementChartNativeDerivative K A hA p (fun y => complementChartNativeDerivative K A hA p Φ y (Y y)) x (X x) : Matrix2) -
      (complementChartNativeDerivative K A hA p (fun y => complementChartNativeDerivative K A hA p Φ y (X y)) x (Y x) : Matrix2) -
      (complementChartNativeDerivative K A hA p Φ x (VectorField.lieBracket ℝ X Y x) : Matrix2) =
      complementCurvature K A p u w * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p u w := by
  dsimp only
  have hc := coordinateNativeDerivative_vectorField_curvature (complementChartForm K A p)
    (fun q v => coordinatePullback_mem_su2 (𝓡 3) A (extChartAt (𝓡 3) p).symm q v
      (hA ((extChartAt (𝓡 3) p).symm q)))
    (fun x => σ ((extChartAt (𝓡 3) p).symm x)) X Y (extChartAt (𝓡 3) p p)
    ((complementChartForm_contDiffAt K A hreg p (mem_extChartAt_target p)).of_le (by simp))
    (complementChartSection_contDiffAt_two K σ p hσ) hX hY
  rw [hXu, hYw] at hc
  simpa only [complementChartNativeDerivative, complementCurvature_apply, extChartAt_to_inv,
    hXu, hYw] using hc

end KnotHolonomy.Dots.Development.GaugeGeometry
