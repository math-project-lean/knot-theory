import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckAveragePairing
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceL2Extension
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The actual finite native deck average as a bounded L2 operator

The coefficient measure, full tensor/color action, and finite deck subgroup
are the original regular-source objects.  The construction supplies continuity
of averaging for an approximation sequence; it does not supply the sequence,
its derivative estimate, or descent into the native compact graph.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis
open SingularAnalysis.FixedCone SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The original true-speed regular-source L2 space. -/
abbrev NativeRegularSourceL2 (K : Representative) (R : ℝ) :=
  Lp RealForm 2 (regularOpenSourceMeasure K R)

/-- The literal full tensor/color deck test action on actual L2 classes. -/
def nativeRegularDeckL2Action (K : Representative) (ell : ℕ) (c : Circle)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    NativeRegularSourceL2 K R →L[ℝ] NativeRegularSourceL2 K R :=
  ((extendedDeckAction ell c⁻¹).toLinearIsometry.toContinuousLinearMap.compLpL 2
    (regularOpenSourceMeasure K R)).comp
      (Lp.compMeasurePreservingₗᵢ ℝ (nativeDeckRotation K c)
        (nativeDeckRotation_measurePreserving K c hR)).toContinuousLinearMap

theorem nativeRegularDeckL2Action_norm_le (K : Representative) (ell : ℕ) (c : Circle)
    {R : ℝ} (hR : R ≤ innerRadius K) : ‖nativeRegularDeckL2Action K ell c hR‖ ≤ 1 := by
  let L := (extendedDeckAction ell c⁻¹).toLinearIsometry.toContinuousLinearMap
  let B := Lp.compMeasurePreservingₗᵢ (E := RealForm) (p := 2) ℝ
    (nativeDeckRotation K c) (nativeDeckRotation_measurePreserving K c hR)
  have hL : ‖L.compLpL 2 (regularOpenSourceMeasure K R)‖ ≤ 1 :=
    (L.norm_compLpL_le (p := 2) (μ := regularOpenSourceMeasure K R)).trans
      (extendedDeckAction ell c⁻¹).toLinearIsometry.norm_toContinuousLinearMap_le
  change ‖(L.compLpL 2 (regularOpenSourceMeasure K R)).comp B.toContinuousLinearMap‖ ≤ 1
  exact ((L.compLpL 2 (regularOpenSourceMeasure K R)).opNorm_comp_le B.toContinuousLinearMap).trans
    (by simpa only [one_mul] using
      mul_le_mul hL B.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one)

/-- Exact AE identification with the pre-existing pointwise deck test action. -/
theorem nativeRegularDeckL2Action_ae (K : Representative) (ell : ℕ) (c : Circle)
    {R : ℝ} (hR : R ≤ innerRadius K) (u : NativeRegularSourceL2 K R) :
    nativeRegularDeckL2Action K ell c hR u =ᵐ[regularOpenSourceMeasure K R]
      regularDeckTestAction K ell c u := by
  let L := (extendedDeckAction ell c⁻¹).toLinearIsometry.toContinuousLinearMap
  let hmp := nativeDeckRotation_measurePreserving K c hR
  let v := Lp.compMeasurePreserving (nativeDeckRotation K c) hmp u
  have h1 := L.coeFn_compLpL v
  have h2 := Lp.coeFn_compMeasurePreserving u hmp
  filter_upwards [h1,h2] with x hx hy
  exact hx.trans (congrArg L hy)

/-- The normalized finite average over the actual proved deck subgroup. -/
def nativeRegularDeckAverageL2 (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    NativeRegularSourceL2 K R →L[ℝ] NativeRegularSourceL2 K R := by
  letI := nativeDeckFintype hn
  exact (Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
    ∑ c : deckSubgroup n, nativeRegularDeckL2Action K ell c hR

theorem nativeRegularDeckAverageL2_norm_le (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K) :
    ‖nativeRegularDeckAverageL2 K hn ell hR‖ ≤ 1 := by
  let := nativeDeckFintype hn
  have hc : 0 ≤ (Fintype.card (deckSubgroup n) : ℝ) := Nat.cast_nonneg _
  have hcn : (Fintype.card (deckSubgroup n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change ‖(Fintype.card (deckSubgroup n) : ℝ)⁻¹ •
    ∑ c : deckSubgroup n, nativeRegularDeckL2Action K ell c hR‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hc]
  calc
    _ ≤ (Fintype.card (deckSubgroup n) : ℝ)⁻¹ *
        ∑ c : deckSubgroup n, ‖nativeRegularDeckL2Action K ell c hR‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc)
    _ ≤ (Fintype.card (deckSubgroup n) : ℝ)⁻¹ * ∑ _c : deckSubgroup n, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc)
      exact Finset.sum_le_sum (fun c _ => nativeRegularDeckL2Action_norm_le K ell c hR)
    _ = 1 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact inv_mul_cancel₀ hcn

theorem nativeRegularDeckAverageL2_apply_norm_le (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : NativeRegularSourceL2 K R) : ‖nativeRegularDeckAverageL2 K hn ell hR u‖ ≤ ‖u‖ :=
  ((nativeRegularDeckAverageL2 K hn ell hR).le_opNorm u).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (nativeRegularDeckAverageL2_norm_le K hn ell hR) (norm_nonneg u)))

/-- Averaging is continuous in the original regular-source L2 norm. -/
theorem nativeRegularDeckAverageL2_continuous (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K) :
    Continuous (nativeRegularDeckAverageL2 K hn ell hR) :=
  (nativeRegularDeckAverageL2 K hn ell hR).continuous

/-- A genuine L2 approximation remains convergent after actual finite averaging. -/
theorem nativeRegularDeckAverageL2_tendsto (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    {ι : Type*} {l : Filter ι} {u : ι → NativeRegularSourceL2 K R}
    {v : NativeRegularSourceL2 K R} (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun j => nativeRegularDeckAverageL2 K hn ell hR (u j)) l
      (𝓝 (nativeRegularDeckAverageL2 K hn ell hR v)) :=
  ((nativeRegularDeckAverageL2 K hn ell hR).continuous.tendsto v).comp hu

end KnotHolonomy.Dots.Development.FixedConeBridge
