import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport

/-! Fresh value-L2 reconstruction in the unchanged native fixed-cone H. The
physical real trace norm and actual finite spatial cone volume are used explicitly.
No graph-domain or full-time cylinder integrability follows merely from this value statement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Manifold MeasureTheory Set Filter Topology
open scoped Manifold InnerProductSpace ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm

/-- Isometric zero-form summand of the existing physical four-component fiber. -/
def zeroFormInclusion : HilbertSU2 →L[ℝ] RealForm := LinearMap.toContinuousLinearMap {
  toFun v := WithLp.toLp 2 ![v, 0, 0, 0]
  map_add' v w := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' r v := by apply PiLp.ext; intro i; fin_cases i <;> simp }

theorem zeroFormInclusion_inner (u v : HilbertSU2) :
    ⟪zeroFormInclusion u, zeroFormInclusion v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [zeroFormInclusion, PiLp.inner_apply, Fin.sum_univ_succ]

theorem zeroFormInclusion_norm (v : HilbertSU2) : ‖zeroFormInclusion v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, zeroFormInclusion_inner]

/-- A literal native gauge zero-form with zero spatial covector. -/
def nativeZeroForm (K : Representative) (phi : Complement K → HilbertSU2) : NativeField K :=
  fun p => (phi p, 0)

theorem nativeZeroForm_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (phi : Complement K → HilbertSU2) :
    fieldCoordinates K nu z₀ (nativeZeroForm K phi) = fun p => zeroFormInclusion (phi p) := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fieldCoordinates, nativeZeroForm, fiberCoordinates, zeroFormInclusion]

/-- Actual spatial L2 admission, including measurability, from a genuine physical coefficient bound. -/
theorem nativeZeroForm_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    {phi : Complement K → HilbertSU2} (hp : Continuous phi) (C : ℝ) (hb : ∀ p, ‖phi p‖ ≤ C) :
    NativeMemL2 K nu z₀ (nativeZeroForm K phi) := by
  let := patchedConeMeasure_isFinite K hnu
  rw [NativeMemL2, nativeZeroForm_coordinates]
  exact MemLp.of_bound (zeroFormInclusion.continuous.comp hp).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun p => by rw [zeroFormInclusion_norm]; exact hb p))

/-- Exact integrated physical squared norm in the fixed actual H. -/
theorem nativeZeroForm_toH_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (phi : Complement K → HilbertSU2) (hp : NativeMemL2 K nu z₀ (nativeZeroForm K phi)) :
    ‖toH K nu z₀ (nativeZeroForm K phi) hp‖ ^ 2 =
      ∫ p, ‖phi p‖ ^ 2 ∂patchedConeMeasure K nu := by
  rw [toH_norm_sq K hnu]
  apply integral_congr_ae
  filter_upwards with p
  rw [← fiberCoordinates_norm_sq K hnu z₀ p]
  change ‖zeroFormInclusion (phi p)‖ ^ 2 = ‖phi p‖ ^ 2
  rw [zeroFormInclusion_norm]

/-- A proved constant physical norm yields the literal finite-volume formula. -/
theorem nativeZeroForm_toH_norm_sq_of_constant_norm (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (phi : Complement K → HilbertSU2) (hp : NativeMemL2 K nu z₀ (nativeZeroForm K phi))
    (c : ℝ) (hc : ∀ p, ‖phi p‖ = c) :
    ‖toH K nu z₀ (nativeZeroForm K phi) hp‖ ^ 2 = (patchedConeMeasure K nu).real univ * c ^ 2 := by
  rw [nativeZeroForm_toH_norm_sq K hnu]
  simp_rw [hc]
  rw [integral_const]
  rfl

/-- Positive physical norm is not lost in the actual L2 quotient. -/
theorem nativeZeroForm_toH_ne_zero (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (b : Complement K) (phi : Complement K → HilbertSU2) (hp : NativeMemL2 K nu z₀ (nativeZeroForm K phi))
    (c : ℝ) (hc : ∀ p, ‖phi p‖ = c) (hc0 : c ≠ 0) : toH K nu z₀ (nativeZeroForm K phi) hp ≠ 0 := by
  intro hz
  have hpos : 0 < (patchedConeMeasure K nu).real univ * c ^ 2 :=
    mul_pos (patchedConeMeasure_real_univ_pos K hnu b) (sq_pos_of_ne_zero hc0)
  rw [← nativeZeroForm_toH_norm_sq_of_constant_norm K hnu.ne' z₀ phi hp c hc, hz,
    norm_zero, zero_pow (by decide)] at hpos
  exact lt_irrefl 0 hpos

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
