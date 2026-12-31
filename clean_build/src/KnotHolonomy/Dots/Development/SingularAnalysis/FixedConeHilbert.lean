import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeFibers
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual fixed real L2 Hilbert carrier for the native patched cone metric.
It is independent of the auxiliary holonomy parameter. Native extended sections
are represented through the proved physical fiber coordinates, with exact a.e.
identification and integral pairing. No Hessian domain is assumed or constructed
merely by defining this Hilbert space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Manifold MeasureTheory Filter
open scoped Manifold InnerProductSpace ENNReal

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open SU2HilbertTrace SU2OneForm

/-- The fixed actual real L2 carrier, using the genuine patched-cone volume. -/
abbrev H (K : Representative) (nu : ℝ) := Lp RealForm 2 (patchedConeMeasure K nu)

theorem H_complete (K : Representative) (nu : ℝ) : CompleteSpace (H K nu) := inferInstance

/-- Actual native extended adjoint sections of the original trivialized su2 bundle. -/
abbrev NativeField (K : Representative) := ∀ p : Complement K, ExtendedFiber K p

/-- Coefficients of an actual native section, using the proved global orthonormal coframe. -/
def fieldCoordinates (K : Representative) (nu : ℝ) (z₀ : Circle) (u : NativeField K) : Complement K → RealForm :=
  fun p => fiberCoordinates K nu z₀ p (u p)

/-- Actual finite L2 condition; measurability and integrability are explicit. -/
def NativeMemL2 (K : Representative) (nu : ℝ) (z₀ : Circle) (u : NativeField K) : Prop :=
  MemLp (fieldCoordinates K nu z₀ u) 2 (patchedConeMeasure K nu)

/-- The L2 class of a genuine native extended section. -/
def toH (K : Representative) (nu : ℝ) (z₀ : Circle) (u : NativeField K)
    (hu : NativeMemL2 K nu z₀ u) : H K nu := hu.toLp (fieldCoordinates K nu z₀ u)

theorem toH_ae (K : Representative) (nu : ℝ) (z₀ : Circle) (u : NativeField K)
    (hu : NativeMemL2 K nu z₀ u) :
    (toH K nu z₀ u hu : Complement K → RealForm) =ᵐ[patchedConeMeasure K nu] fieldCoordinates K nu z₀ u :=
  hu.coeFn_toLp

/-- Equality in H is exactly native a.e. equality, not equality of arbitrary point representatives. -/
theorem toH_eq_iff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (u v : NativeField K) (hu : NativeMemL2 K nu z₀ u) (hv : NativeMemL2 K nu z₀ v) :
    toH K nu z₀ u hu = toH K nu z₀ v hv ↔ ∀ᵐ p ∂patchedConeMeasure K nu, u p = v p := by
  constructor
  · intro h
    filter_upwards [toH_ae K nu z₀ u hu, toH_ae K nu z₀ v hv] with p hp hq
    have he := congrArg (fun w : H K nu => w p) h
    rw [hp, hq] at he
    have hn := congrArg (fiberReconstruct K nu z₀ p) he
    change fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p (u p)) =
      fiberReconstruct K nu z₀ p (fiberCoordinates K nu z₀ p (v p)) at hn
    simpa only [fiberReconstruct_coordinates K hnu] using hn
  · intro h
    apply Lp.ext
    filter_upwards [toH_ae K nu z₀ u hu, toH_ae K nu z₀ v hv, h] with p hp hq he
    rw [hp, hq]
    exact congrArg (fiberCoordinates K nu z₀ p) he

/-- Every actual H element has a native extended-section representative. -/
theorem toH_surjective (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (v : H K nu) :
    ∃ u : NativeField K, ∃ hu : NativeMemL2 K nu z₀ u, toH K nu z₀ u hu = v := by
  let u : NativeField K := fun p => fiberReconstruct K nu z₀ p (v p)
  have he : fieldCoordinates K nu z₀ u = (v : Complement K → RealForm) := by
    funext p
    exact fiberCoordinates_reconstruct K hnu z₀ p (v p)
  have hu : NativeMemL2 K nu z₀ u := by
    change MemLp (fieldCoordinates K nu z₀ u) 2 (patchedConeMeasure K nu)
    rw [he]
    exact Lp.memLp v
  refine ⟨u, hu, ?_⟩
  apply Lp.ext
  filter_upwards [toH_ae K nu z₀ u hu] with p hp
  rw [hp, he]

/-- Genuine integrability of the actual native physical pairing precedes the Green/domain steps. -/
theorem native_pairing_integrable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (u v : NativeField K) (hu : NativeMemL2 K nu z₀ u) (hv : NativeMemL2 K nu z₀ v) :
    Integrable (fun p => extendedInner K nu z₀ p (u p) (v p)) (patchedConeMeasure K nu) := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (toH K nu z₀ u hu) (toH K nu z₀ v hv)
  apply hi.congr
  filter_upwards [toH_ae K nu z₀ u hu, toH_ae K nu z₀ v hv] with p hp hq
  rw [hp, hq]
  exact fiberCoordinates_inner K hnu z₀ p (u p) (v p)

/-- The real Hilbert pairing is exactly the integrated intrinsic native cone pairing. -/
theorem toH_inner (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (u v : NativeField K) (hu : NativeMemL2 K nu z₀ u) (hv : NativeMemL2 K nu z₀ v) :
    ⟪toH K nu z₀ u hu, toH K nu z₀ v hv⟫_ℝ =
      ∫ p, extendedInner K nu z₀ p (u p) (v p) ∂patchedConeMeasure K nu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toH_ae K nu z₀ u hu, toH_ae K nu z₀ v hv] with p hp hq
  rw [hp, hq]
  exact fiberCoordinates_inner K hnu z₀ p (u p) (v p)

theorem toH_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (u : NativeField K) (hu : NativeMemL2 K nu z₀ u) :
    ‖toH K nu z₀ u hu‖ ^ 2 = ∫ p, extendedInner K nu z₀ p (u p) (u p) ∂patchedConeMeasure K nu := by
  rw [← real_inner_self_eq_norm_sq, toH_inner K hnu]

/-- Native a.e. equality uses the unchanged actual complement null sets. -/
theorem native_ae_eq_round_iff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (u v : NativeField K) :
    (∀ᵐ p ∂patchedConeMeasure K nu, u p = v p) ↔ ∀ᵐ p ∂complementMeasure K, u p = v p :=
  ae_patchedConeMeasure_iff K hnu _

/-- Fixed unweighted cylinder target L2(R;H), before any smooth end-weight conjugation. -/
abbrev Y (K : Representative) (nu : ℝ) := Lp (H K nu) 2 (volume : Measure ℝ)

theorem Y_complete (K : Representative) (nu : ℝ) : CompleteSpace (Y K nu) := inferInstance

theorem Y_inner_integrable (K : Representative) (nu : ℝ) (u v : Y K nu) :
    Integrable (fun t => ⟪u t, v t⟫_ℝ) (volume : Measure ℝ) := L2.integrable_inner u v

theorem Y_inner (K : Representative) (nu : ℝ) (u v : Y K nu) :
    ⟪u, v⟫_ℝ = ∫ t : ℝ, ⟪u t, v t⟫_ℝ := L2.inner_def u v

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
