import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Compact operators from actual L² operator-valued kernels

For a finite-dimensional input fiber E, an L² function taking values in
continuous linear maps E → F defines a compact operator L²(E) → F by ordinary
Bochner integration.  This is proved by L² simple-function density: each
indicator kernel factors through E, and compact operators are norm closed.

This is a general compact-kernel lemma for constructing compact spatial
smoothing operators.  No native Rellich or compact-inclusion conclusion is
claimed by this file, and no compactness hypothesis occurs in the theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (μ : Measure X)

/-- The actual L² kernel-to-operator map, using the pinned continuous
Hölder/Bochner pairing. -/
def l2OperatorKernel : Lp (E →L[ℝ] F) 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] F :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).lpPairing μ 2 2

omit [CompleteSpace E] in
theorem l2OperatorKernel_apply (h : Lp (E →L[ℝ] F) 2 μ) (u : Lp E 2 μ) :
    l2OperatorKernel μ h u = ∫ x, h x (u x) ∂μ :=
  ContinuousLinearMap.lpPairing_eq_integral _ h u

/-- Integration over a finite-measure measurable set, bundled by the actual
L² scalar indicator and Hölder pairing. -/
def l2SetIntegral {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    Lp E 2 μ →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing μ 2 2
    (indicatorConstLp 2 hs hμs (1 : ℝ))

theorem l2SetIntegral_apply {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (u : Lp E 2 μ) :
    l2SetIntegral μ hs hμs u =
      ∫ x, (indicatorConstLp 2 hs hμs (1 : ℝ)) x • u x ∂μ :=
  ContinuousLinearMap.lpPairing_eq_integral _ _ u

/-- A literal indicator-valued operator kernel factors through the original
input fiber. This is the finite-rank step in the compactness proof. -/
theorem l2OperatorKernel_indicator {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (T : E →L[ℝ] F) :
    l2OperatorKernel μ (indicatorConstLp 2 hs hμs T) = T.comp (l2SetIntegral μ hs hμs) := by
  ext u
  rw [l2OperatorKernel_apply, ContinuousLinearMap.comp_apply, l2SetIntegral_apply]
  have hi : Integrable
      (fun x => (indicatorConstLp 2 hs hμs (1 : ℝ)) x • u x) μ :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp (indicatorConstLp 2 hs hμs (1 : ℝ))).smul (Lp.memLp u))
  rw [← T.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards
    [(indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := T)),
     (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℝ)))] with x hT h1
  rw [hT, h1]
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, one_smul]
  · simp only [indicator_of_notMem hx, zero_apply, zero_smul, map_zero]

/-- Every genuine L² operator-valued kernel with a finite-dimensional input
fiber is compact. Neither an approximation sequence nor compactness is
accepted as input: simple-kernel density and norm-closedness prove both. -/
theorem l2OperatorKernel_isCompact [FiniteDimensional ℝ E]
    (h : Lp (E →L[ℝ] F) 2 μ) : IsCompactOperator (l2OperatorKernel μ h) := by
  let : LocallyCompactSpace E := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  refine Lp.induction (by norm_num)
    (fun k : Lp (E →L[ℝ] F) 2 μ => IsCompactOperator (l2OperatorKernel μ k)) ?_ ?_ ?_ h
  · intro T s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst, l2OperatorKernel_indicator]
    exact (isCompactOperator_of_locallyCompactSpace_rng T).comp_clm (l2SetIntegral μ hs hμs.ne)
  · intro f g hf hg _ hfc hgc
    rw [map_add]
    exact hfc.add hgc
  · exact (isClosed_setOfPred_isCompactOperator
      (𝕜₁ := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (M₁ := Lp E 2 μ) (M₂ := F)).preimage (l2OperatorKernel μ).continuous

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
