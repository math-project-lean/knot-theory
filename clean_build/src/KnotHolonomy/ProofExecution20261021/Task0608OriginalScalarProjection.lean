import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Support

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

noncomputable section

open MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped ENNReal

namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection

/-- Original real PiLp coefficients; retain exactly scalar slot zero. -/
def scalarCoefficientProjectionLinear : RealForm →ₗ[ℝ] RealForm where
  toFun a := PiLp.single 2 (0 : Fin 4) (a 0)
  map_add' a b := by
    apply PiLp.ext
    intro i
    simp only [PiLp.single_apply, PiLp.add_apply]
    by_cases hi : i = 0 <;> simp [hi]
  map_smul' c a := by
    apply PiLp.ext
    intro i
    simp only [PiLp.single_apply, PiLp.smul_apply]
    by_cases hi : i = 0 <;> simp [hi]

theorem scalarCoefficientProjectionLinear_norm_le (a : RealForm) :
    ‖scalarCoefficientProjectionLinear a‖ ≤ ‖a‖ := by
  change ‖(PiLp.single 2 (0 : Fin 4) (a 0) : RealForm)‖ ≤ ‖a‖
  rw [PiLp.norm_single]
  exact PiLp.norm_apply_le a 0

def scalarCoefficientProjection : RealForm →L[ℝ] RealForm :=
  scalarCoefficientProjectionLinear.mkContinuous 1
    (fun a => by simpa only [one_mul] using scalarCoefficientProjectionLinear_norm_le a)

@[simp] theorem scalarCoefficientProjection_apply (a : RealForm) (i : Fin 4) :
    scalarCoefficientProjection a i = if i = 0 then a 0 else 0 := by
  change (PiLp.single 2 (0 : Fin 4) (a 0) : RealForm) i = _
  simp only [PiLp.single_apply]

theorem scalarCoefficientProjection_norm_le : ‖scalarCoefficientProjection‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem scalarCoefficientProjection_idempotent (a : RealForm) :
    scalarCoefficientProjection (scalarCoefficientProjection a) = scalarCoefficientProjection a := by
  apply PiLp.ext
  intro i
  by_cases hi : i = 0 <;> simp [scalarCoefficientProjection_apply, hi]

/-- Pointwise original native scalar/oneform pair; no changed fiber norm. -/
def nativeScalarProjection (K : Representative) (u : NativeField K) : NativeField K :=
  fun p => ((u p).1, 0)

theorem nativeScalarProjection_coordinates
    (K : Representative) (nu : ℝ) (z0 : Circle) (u : NativeField K) :
    fieldCoordinates K nu z0 (nativeScalarProjection K u) =
      fun p => scalarCoefficientProjection (fieldCoordinates K nu z0 u p) := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [nativeScalarProjection, fieldCoordinates, fiberCoordinates,
      scalarCoefficientProjection_apply]

/-- Original smooth pair projection, defined without any PDE or energy premise. -/
def smoothScalarProjection (K : Representative) : SmoothExtended K →ₗ[ℝ] SmoothExtended K where
  toFun u := (u.1, 0)
  map_add' u v := by
    apply Prod.ext
    · rfl
    · simp
  map_smul' c u := by
    apply Prod.ext
    · rfl
    · simp

theorem smoothScalarProjection_native (K : Representative) (u : SmoothExtended K) :
    smoothNativeField K (smoothScalarProjection K u) =
      nativeScalarProjection K (smoothNativeField K u) := rfl

theorem smoothScalarProjection_support_subset
    (K : Representative) (nu : ℝ) (z0 : Circle) (u : SmoothExtended K) :
    Function.support (fieldCoordinates K nu z0
      (smoothNativeField K (smoothScalarProjection K u))) ⊆
        Function.support (fieldCoordinates K nu z0 (smoothNativeField K u)) := by
  intro p hp
  change fieldCoordinates K nu z0 (smoothNativeField K u) p ≠ 0
  intro hz
  change fieldCoordinates K nu z0
    (smoothNativeField K (smoothScalarProjection K u)) p ≠ 0 at hp
  apply hp
  calc
    fieldCoordinates K nu z0 (smoothNativeField K (smoothScalarProjection K u)) p =
        scalarCoefficientProjection (fieldCoordinates K nu z0 (smoothNativeField K u) p) :=
      congrFun (nativeScalarProjection_coordinates K nu z0 (smoothNativeField K u)) p
    _ = 0 := by rw [hz, map_zero]

theorem smoothScalarProjection_compactSupport
    (K : Representative) (nu : ℝ) (z0 : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z0 (smoothNativeField K u))) :
    HasCompactSupport (fieldCoordinates K nu z0
      (smoothNativeField K (smoothScalarProjection K u))) :=
  hu.mono (smoothScalarProjection_support_subset K nu z0 u)

def scalarCoreProjection (K : Representative) (nu : ℝ) (z0 : Circle) :
    compactSmoothCore K nu z0 →ₗ[ℝ] compactSmoothCore K nu z0 where
  toFun u := ⟨smoothScalarProjection K u.val,
    smoothScalarProjection_compactSupport K nu z0 u.val u.property⟩
  map_add' u v := Subtype.ext ((smoothScalarProjection K).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((smoothScalarProjection K).map_smul c u.val)

/-- The SAME original patched-cone L² space and original RealForm Hilbert norm. -/
def scalarProjectionH (K : Representative) (nu : ℝ) : H K nu →L[ℝ] H K nu := by
  letI : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact scalarCoefficientProjection.compLpL 2 (patchedConeMeasure K nu)

theorem scalarProjectionH_ae (K : Representative) (nu : ℝ) (u : H K nu) :
    (scalarProjectionH K nu u : Complement K → RealForm) =ᵐ[patchedConeMeasure K nu]
      fun p => scalarCoefficientProjection (u p) := by
  letI : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact scalarCoefficientProjection.coeFn_compLpL u

theorem scalarProjectionH_norm_le (K : Representative) (nu : ℝ) :
    ‖scalarProjectionH K nu‖ ≤ 1 := by
  letI : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  change ‖scalarCoefficientProjection.compLpL 2 (patchedConeMeasure K nu)‖ ≤ 1
  exact (ContinuousLinearMap.norm_compLpL_le scalarCoefficientProjection).trans
    scalarCoefficientProjection_norm_le

theorem scalarProjectionH_contraction (K : Representative) (nu : ℝ) (u : H K nu) :
    ‖scalarProjectionH K nu u‖ ≤ ‖u‖ := by
  calc
    ‖scalarProjectionH K nu u‖ ≤ ‖scalarProjectionH K nu‖ * ‖u‖ :=
      (scalarProjectionH K nu).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (scalarProjectionH_norm_le K nu) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem scalarProjectionH_idempotent (K : Representative) (nu : ℝ) (u : H K nu) :
    scalarProjectionH K nu (scalarProjectionH K nu u) = scalarProjectionH K nu u := by
  apply Lp.ext
  filter_upwards [scalarProjectionH_ae K nu (scalarProjectionH K nu u),
    scalarProjectionH_ae K nu u] with p hhp hp
  rw [hhp, hp]
  exact scalarCoefficientProjection_idempotent (u p)

theorem nativeScalarProjection_memL2
    (K : Representative) (nu : ℝ) (z0 : Circle) (u : NativeField K)
    (hu : NativeMemL2 K nu z0 u) :
    NativeMemL2 K nu z0 (nativeScalarProjection K u) := by
  have hv := scalarCoefficientProjection.comp_memLp (toH K nu z0 u hu)
  apply hv.ae_eq
  filter_upwards [toH_ae K nu z0 u hu] with p hp
  change scalarCoefficientProjection ((toH K nu z0 u hu) p) =
    fieldCoordinates K nu z0 (nativeScalarProjection K u) p
  rw [hp]
  exact (congrFun (nativeScalarProjection_coordinates K nu z0 u) p).symm

theorem scalarProjectionH_toH
    (K : Representative) (nu : ℝ) (z0 : Circle) (u : NativeField K)
    (hu : NativeMemL2 K nu z0 u) :
    scalarProjectionH K nu (toH K nu z0 u hu) =
      toH K nu z0 (nativeScalarProjection K u) (nativeScalarProjection_memL2 K nu z0 u hu) := by
  apply Lp.ext
  filter_upwards [scalarProjectionH_ae K nu (toH K nu z0 u hu),
    toH_ae K nu z0 u hu,
    toH_ae K nu z0 (nativeScalarProjection K u) (nativeScalarProjection_memL2 K nu z0 u hu)]
      with p hP hu' hP'
  calc
    (scalarProjectionH K nu (toH K nu z0 u hu)) p =
        scalarCoefficientProjection ((toH K nu z0 u hu) p) := hP
    _ = scalarCoefficientProjection (fieldCoordinates K nu z0 u p) := congrArg _ hu'
    _ = fieldCoordinates K nu z0 (nativeScalarProjection K u) p :=
      (congrFun (nativeScalarProjection_coordinates K nu z0 u) p).symm
    _ = (toH K nu z0 (nativeScalarProjection K u)
        (nativeScalarProjection_memL2 K nu z0 u hu)) p := hP'.symm

theorem scalarCoreProjection_toH
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (u : compactSmoothCore K nu z0) :
    scalarProjectionH K nu (compactCoreToH K z0 hnu u) =
      compactCoreToH K z0 hnu (scalarCoreProjection K nu z0 u) := by
  exact scalarProjectionH_toH K nu z0 (smoothNativeField K u.val)
    (smoothNativeField_memL2 K hnu z0 u.val u.property)


-- Exact closed-type bare applications of all six constructed Data declarations.
private def checkedData_scalarCoefficientProjectionLinear :
    RealForm →ₗ[ℝ] RealForm :=
  @_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoefficientProjectionLinear

private def checkedData_scalarCoefficientProjection :
    RealForm →L[ℝ] RealForm :=
  @_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoefficientProjection

private def checkedData_nativeScalarProjection :
    ∀ (K : Representative) (u : NativeField K),
      NativeField K :=
  @_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.nativeScalarProjection

private def checkedData_smoothScalarProjection :
    ∀ (K : Representative),
      SmoothExtended K →ₗ[ℝ] SmoothExtended K :=
  @_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.smoothScalarProjection

private def checkedData_scalarCoreProjection :
    ∀ (K : Representative) (nu : ℝ) (z0 : Circle),
      compactSmoothCore K nu z0 →ₗ[ℝ] compactSmoothCore K nu z0 :=
  @_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarCoreProjection

private def checkedData_scalarProjectionH :
    ∀ (K : Representative) (nu : ℝ),
      H K nu →L[ℝ] H K nu :=
  @_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH

end KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
