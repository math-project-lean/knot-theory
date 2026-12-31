import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormCoefficients

/-! Actual extended native adjoint fibers and their fixed-cone Hilbert coordinates.
The inherited model/operator norms on native covectors are not relabeled: the
physical cone pairing is identified separately with the real Hilbert target. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Manifold
open scoped Manifold InnerProductSpace

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open SU2HilbertTrace SU2OneForm

/-- Real orthonormal color components for the unchanged trace-Hilbert su2 model. -/
def colorCoordinate (i : Fin 3) : HilbertSU2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun v := ![v.fst, v.snd.re, v.snd.im] i
  map_add' v w := by fin_cases i <;> simp
  map_smul' c v := by fin_cases i <;> simp [Complex.real_smul] }

theorem color_inner (u v : HilbertSU2) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 3, colorCoordinate i u * colorCoordinate i v := by
  simp [WithLp.prod_inner_apply, Complex.inner, colorCoordinate, Fin.sum_univ_succ]
  ring

/-- A genuine native adjoint-valued spatial covector, on the actual tangent carrier. -/
abbrev NativeOneForm (K : Representative) (p : Complement K) := TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2

/-- Extended gauge zero-form plus native spatial one-form. -/
abbrev ExtendedFiber (K : Representative) (p : Complement K) := HilbertSU2 × NativeOneForm K p

/-- Color contraction of the actual intrinsic inverse tangent metric. -/
def coloredCometric (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a b : NativeOneForm K p) : ℝ :=
  ∑ c : Fin 3, patchedConeCometric K nu z₀ p ((colorCoordinate c).comp a) ((colorCoordinate c).comp b)

/-- The actual invariant color/cometric pairing equals the genuine orthonormal-frame sum. -/
theorem coloredCometric_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (p : Complement K) (a b : NativeOneForm K p) :
    coloredCometric K nu z₀ p a b =
      ∑ i : Fin 3, ⟪a (patchedConeFrame K nu z₀ p i), b (patchedConeFrame K nu z₀ p i)⟫_ℝ := by
  simp only [coloredCometric, patchedConeCometric_eq_frame_sum K hnu,
    ContinuousLinearMap.comp_apply, color_inner]
  exact Finset.sum_comm

theorem coloredCometric_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K) (a b : NativeOneForm K p) :
    coloredCometric K nu z₀ p a b = coloredCometric K nu z₁ p a b := by
  apply Finset.sum_congr rfl
  intro c _
  exact patchedConeCometric_anchor_independent K hnu z₀ z₁ p _ _

/-- Actual extended physical fiber pairing; its inherited product/operator norm is not used. -/
def extendedInner (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u v : ExtendedFiber K p) : ℝ := ⟪u.1, v.1⟫_ℝ + coloredCometric K nu z₀ p u.2 v.2

/-- Actual gauge component and evaluations on the constructed native orthonormal frame. -/
def fiberCoordinates (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u : ExtendedFiber K p) : RealForm :=
  WithLp.toLp 2 ![u.1, u.2 (patchedConeFrame K nu z₀ p 0),
    u.2 (patchedConeFrame K nu z₀ p 1), u.2 (patchedConeFrame K nu z₀ p 2)]

/-- Reconstruct actual native covectors, not vectors of model tangent coefficients. -/
def fiberReconstruct (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (v : RealForm) : ExtendedFiber K p :=
  (v 0, ∑ i : Fin 3, (patchedConeCoframe K nu z₀ p i).smulRight (v i.succ))

theorem fiberCoordinates_reconstruct (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (v : RealForm) :
    fiberCoordinates K nu z₀ p (fiberReconstruct K nu z₀ p v) = v := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [fiberCoordinates, fiberReconstruct, Fin.sum_univ_succ, patchedConeCoframe_frame K hnu]

theorem fiberReconstruct_coordinates (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u : ExtendedFiber K p) :
    fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p u) = u := by
  apply Prod.ext
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change (∑ i : Fin 3, (patchedConeCoframe K nu z₀ p i).smulRight
      (fiberCoordinates K nu z₀ p u i.succ)) v = u.2 v
    have h := congrArg u.2 (patchedConeFrame_expansion K hnu z₀ p v)
    simp only [map_sum, map_smul] at h
    simpa [fiberCoordinates, Fin.sum_univ_succ] using h

/-- Exact pointwise Hilbert identity with the intrinsic patched-cone cometric and trace color pairing. -/
theorem fiberCoordinates_inner (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u v : ExtendedFiber K p) :
    ⟪fiberCoordinates K nu z₀ p u, fiberCoordinates K nu z₀ p v⟫_ℝ = extendedInner K nu z₀ p u v := by
  rw [extendedInner, coloredCometric_frame K hnu]
  simp [fiberCoordinates, PiLp.inner_apply, Fin.sum_univ_succ]

theorem fiberCoordinates_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u : ExtendedFiber K p) :
    ‖fiberCoordinates K nu z₀ p u‖ ^ 2 = extendedInner K nu z₀ p u u := by
  rw [← real_inner_self_eq_norm_sq, fiberCoordinates_inner K hnu]

theorem extendedInner_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K) (u v : ExtendedFiber K p) :
    extendedInner K nu z₀ p u v = extendedInner K nu z₁ p u v := by
  rw [extendedInner, extendedInner, coloredCometric_anchor_independent K hnu z₀ z₁]

theorem extendedInner_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) {u : ExtendedFiber K p} (hu : u ≠ 0) :
    0 < extendedInner K nu z₀ p u u := by
  rw [← fiberCoordinates_inner K hnu]
  apply real_inner_self_pos.mpr
  intro h
  have he := fiberReconstruct_coordinates K hnu z₀ p u
  rw [h] at he
  have hz : fiberReconstruct K nu z₀ p 0 = 0 := by simp [fiberReconstruct]
  rw [hz] at he
  exact hu he.symm

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
