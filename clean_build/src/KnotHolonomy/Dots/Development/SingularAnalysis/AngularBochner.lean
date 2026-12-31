import KnotHolonomy.Dots.Development.SingularAnalysis.BoundaryAngular
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted-measure angular domains and estimates

For any explicitly supplied measure μ, the domain is the genuine Bochner
space L²(μ, FourierH1). Its fiber norm is the frozen maximum graph norm.
The actual negative angular operator and its explicit inverse act fiberwise.
No radial, time, or longitudinal derivatives are included in this space.
-/
noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory
open scoped InnerProductSpace
open KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Analysis.TwistedCircleDomain

namespace KnotHolonomy.Dots.Development.SingularAnalysis

variable {B : Type*} [MeasurableSpace B] (μ : Measure B)

abbrev AngularL2 := Lp FourierL2 2 μ
abbrev AngularH1 := Lp FourierH1 2 μ

theorem angularH1_complete : CompleteSpace (AngularH1 μ) := inferInstance

/-- The exact Bochner norm: integral of the square of the fiber maximum graph norm. -/
theorem angularH1_norm_sq (u : AngularH1 μ) :
    ‖u‖ ^ 2 = ∫ p, (max ‖valueProjection (u p)‖ ‖derivativeProjection (u p)‖) ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ p, ‖u p‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast,
    ← Real.rpow_mul hi]
  norm_num
  rfl

def angularValue : AngularH1 μ →L[ℂ] AngularL2 μ := valueProjection.compLpL 2 μ

def angularDerivative : AngularH1 μ →L[ℂ] AngularL2 μ := derivativeProjection.compLpL 2 μ

def angularOperator (ω : ℝ) : AngularH1 μ →L[ℂ] AngularL2 μ :=
  (boundaryOperator ω).compLpL 2 μ

theorem angularValue_ae (u : AngularH1 μ) :
    angularValue μ u =ᵐ[μ] fun p => valueProjection (u p) := valueProjection.coeFn_compLpL u

theorem angularDerivative_ae (u : AngularH1 μ) :
    angularDerivative μ u =ᵐ[μ] fun p => derivativeProjection (u p) := derivativeProjection.coeFn_compLpL u

theorem angularOperator_ae (ω : ℝ) (u : AngularH1 μ) :
    angularOperator μ ω u =ᵐ[μ] fun p => boundaryOperator ω (u p) :=
  (boundaryOperator ω).coeFn_compLpL u

/-- The fiberwise multiplier relation is an a.e. theorem about actual Bochner classes. -/
theorem angularOperator_frequency_ae (ω : ℝ) (u : AngularH1 μ) :
    ∀ᵐ p ∂μ, ∀ n : ℤ, angularOperator μ ω u p n =
      twistedSymbol (-2 * ω) n * angularValue μ u p n := by
  filter_upwards [angularOperator_ae μ ω u, angularValue_ae μ u] with p hp hv
  intro n
  rw [hp, hv, boundaryOperator_frequency]

/-- The value inclusion is injective because each actual Fourier graph has a unique derivative. -/
theorem angularValue_injective : Function.Injective (angularValue μ) := by
  intro u v huv
  apply Lp.ext
  filter_upwards [angularValue_ae μ u, angularValue_ae μ v] with p hu hv
  apply KnotHolonomy.Analysis.TwistedCircleInverse.valueProjection_injective
  rw [← hu, ← hv, huv]

theorem angular_graph_bound {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (u : AngularH1 μ) :
    ‖u‖ ≤ (boundaryGap a b)⁻¹ * ‖angularOperator μ ω u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [angularOperator_ae μ ω u] with p hp
  rw [hp]
  exact boundary_graph_bound ha hb hω (u p)

/-- Coercivity constants do not depend on the base measure or on its radial/end weights. -/
theorem angular_graph_coercive {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (u : AngularH1 μ) :
    boundaryGap a b * ‖u‖ ≤ ‖angularOperator μ ω u‖ := by
  have h := mul_le_mul_of_nonneg_left (angular_graph_bound μ ha hb hω u)
    (boundaryGap_pos ha hb).le
  simpa only [← mul_assoc, mul_inv_cancel₀ (boundaryGap_pos ha hb).ne', one_mul] using h

private theorem angularOperator_sub (ω ν : ℝ) :
    angularOperator μ ω - angularOperator μ ν =
      (boundaryOperator ω - boundaryOperator ν).compLpL 2 μ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (angularOperator μ ω u) (angularOperator μ ν u),
    angularOperator_ae μ ω u, angularOperator_ae μ ν u,
    (boundaryOperator ω - boundaryOperator ν).coeFn_compLpL u] with p hs hω hν hd
  change (angularOperator μ ω u - angularOperator μ ν u) p = _
  rw [hs, Pi.sub_apply, hω, hν, hd]
  rfl

/-- Operator-norm continuity on one complete domain, with the exact root-space factor two. -/
theorem norm_angularOperator_sub_le (ω ν : ℝ) :
    ‖angularOperator μ ω - angularOperator μ ν‖ ≤ 2 * |ω - ν| := by
  rw [angularOperator_sub]
  exact (ContinuousLinearMap.norm_compLpL_le _).trans (norm_boundaryOperator_sub_le ω ν)

theorem angularOperator_lipschitz : LipschitzWith 2 (angularOperator μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro ω ν
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] using
    norm_angularOperator_sub_le μ ω ν

theorem angularOperator_continuous : Continuous (angularOperator μ) :=
  (angularOperator_lipschitz μ).continuous

def angularInverse (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    AngularL2 μ →L[ℂ] AngularH1 μ := (boundaryBoundedInverse ω hω0 hω1).compLpL 2 μ

@[simp] theorem angularInverse_right (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (g : AngularL2 μ) : angularOperator μ ω (angularInverse μ ω hω0 hω1 g) = g := by
  apply Lp.ext
  filter_upwards [angularOperator_ae μ ω (angularInverse μ ω hω0 hω1 g),
    (boundaryBoundedInverse ω hω0 hω1).coeFn_compLpL g] with p hop hinv
  rw [hop]
  change angularInverse μ ω hω0 hω1 g p = _ at hinv
  rw [hinv, boundaryBoundedInverse_apply, boundaryInverseGraph_right]

@[simp] theorem angularInverse_left (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2)
    (u : AngularH1 μ) : angularInverse μ ω hω0 hω1 (angularOperator μ ω u) = u := by
  apply Lp.ext
  filter_upwards [(boundaryBoundedInverse ω hω0 hω1).coeFn_compLpL (angularOperator μ ω u),
    angularOperator_ae μ ω u] with p hinv hop
  change angularInverse μ ω hω0 hω1 (angularOperator μ ω u) p = _ at hinv
  rw [hinv, hop, boundaryBoundedInverse_apply, boundaryInverseGraph_left]

def angularEquiv (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    AngularH1 μ ≃L[ℂ] AngularL2 μ :=
  ContinuousLinearEquiv.equivOfInverse (angularOperator μ ω) (angularInverse μ ω hω0 hω1)
    (angularInverse_left μ ω hω0 hω1) (angularInverse_right μ ω hω0 hω1)

theorem norm_angularInverse_le {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    ‖angularInverse μ ω hω0 hω1‖ ≤ (boundaryGap a b)⁻¹ :=
  (ContinuousLinearMap.norm_compLpL_le _).trans
    (norm_boundaryBoundedInverse_le ha hb hω hω0 hω1)

/-- The unbounded operator graph, parametrized by its actual Bochner graph domain. -/
def angularGraphMap (ω : ℝ) : AngularH1 μ →L[ℂ] (AngularL2 μ × AngularL2 μ) :=
  (angularValue μ).prod (angularOperator μ ω)

/-- The graph is closed in the product of value and output L² spaces. -/
theorem angularGraph_isClosed {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1 / 2) :
    IsClosed (Set.range (angularGraphMap μ ω)) := by
  have hanti : AntilipschitzWith
      ⟨(boundaryGap ω ω)⁻¹, inv_nonneg.mpr (boundaryGap_pos hω0 hω1).le⟩ (angularGraphMap μ ω) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    exact (angular_graph_bound μ hω0 hω1 ⟨le_rfl, le_rfl⟩ u).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _)
        (inv_nonneg.mpr (boundaryGap_pos hω0 hω1).le))
  exact hanti.isClosed_range (angularGraphMap μ ω).uniformContinuous

/-- Green's skew identity survives integration over an arbitrary weighted base measure. -/
theorem angularOperator_skew (ω : ℝ) (u v : AngularH1 μ) :
    inner ℂ (angularOperator μ ω u) (angularValue μ v) =
      -inner ℂ (angularValue μ u) (angularOperator μ ω v) := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [angularOperator_ae μ ω u, angularValue_ae μ v,
    angularValue_ae μ u, angularOperator_ae μ ω v] with p hu hv hvu hov
  rw [hu, hv, hvu, hov]
  exact boundaryOperator_skew ω (u p) (v p)

/-- A quantitative perturbation estimate; the perturbation is an actual bounded map. -/
theorem angular_perturbation_coercive {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (P : AngularH1 μ →L[ℂ] AngularL2 μ) (u : AngularH1 μ) :
    (boundaryGap a b - ‖P‖) * ‖u‖ ≤ ‖(angularOperator μ ω + P) u‖ := by
  have hbase := angular_graph_coercive μ ha hb hω u
  have hp := P.le_opNorm u
  have htri : ‖angularOperator μ ω u‖ ≤ ‖(angularOperator μ ω + P) u‖ + ‖P u‖ := by
    have h := norm_sub_le ((angularOperator μ ω + P) u) (P u)
    simpa only [add_apply, add_sub_cancel_right] using h
  nlinarith

theorem angular_perturbation_closedRange {a b ω : ℝ} (ha : 0 < a) (hb : b < 1 / 2)
    (hω : ω ∈ Set.Icc a b) (P : AngularH1 μ →L[ℂ] AngularL2 μ)
    (hP : ‖P‖ < boundaryGap a b) :
    Function.Injective (angularOperator μ ω + P) ∧
      IsClosed (Set.range (angularOperator μ ω + P)) := by
  have hpos : 0 < boundaryGap a b - ‖P‖ := sub_pos.mpr hP
  have hanti : AntilipschitzWith ⟨(boundaryGap a b - ‖P‖)⁻¹, inv_nonneg.mpr hpos.le⟩
      (angularOperator μ ω + P) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro u
    have h := mul_le_mul_of_nonneg_left (angular_perturbation_coercive μ ha hb hω P u)
      (inv_nonneg.mpr hpos.le)
    change ‖u‖ ≤ (boundaryGap a b - ‖P‖)⁻¹ * ‖(angularOperator μ ω + P) u‖
    simpa only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] using h
  exact ⟨hanti.injective, hanti.isClosed_range (angularOperator μ ω + P).uniformContinuous⟩

end KnotHolonomy.Dots.Development.SingularAnalysis
