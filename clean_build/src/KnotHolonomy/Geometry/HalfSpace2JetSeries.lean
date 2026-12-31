import KnotHolonomy.Geometry.HalfSpace2CompactJets
import KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! Actual Seeley reflection series and its genuine boundary derivatives.
The common halfspace/canonical jet ABI is owned by HalfSpace2CompactJets.
The extension is one literal reflected function; its actual canonical jets and
boundary derivatives are derived from Euclidean multilinearity, MVT, and Tannery. -/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff EuclideanSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.HalfSpace2JetSeries
open KnotHolonomy.Dots.SharedGeometry

section Remainders
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Literal normalized first-order remainder of an actual function and linear map. -/
def normalizedRemainder (g : E2 → G) (L : E2 →L[ℝ] G) (x y : E2) : G :=
  ‖y - x‖⁻¹ • (g y - g x - L (y - x))

/-- Actual within-differentiability gives the normalized vector remainder limit. -/
theorem normalizedRemainder_tendsto (g : E2 → G) (L : E2 →L[ℝ] G)
    (s : Set E2) (x : E2) (h : HasFDerivWithinAt g L s x) :
    Tendsto (normalizedRemainder g L x) (𝓝[s] x) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [normalizedRemainder, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using
      hasFDerivWithinAt_iff_tendsto.mp h

/-- The actual convex mean-value bound yields the uniform normalized remainder
majorant, including at the base point where the literal remainder is zero. -/
theorem normalizedRemainder_bound (g : E2 → G) (D : E2 → E2 →L[ℝ] G)
    (s : Set E2) (hs : Convex ℝ s) (C : ℝ)
    (hD : ∀ y ∈ s, HasFDerivWithinAt g (D y) s y)
    (hBound : ∀ y ∈ s, ‖D y‖ ≤ C) (x y : E2) (hx : x ∈ s) (hy : y ∈ s) :
    ‖normalizedRemainder g (D x) x y‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hBound x hx)
  by_cases hxy : y = x
  · subst y
    simp only [normalizedRemainder, sub_self, norm_zero, inv_zero, zero_smul, norm_zero]
    positivity
  have hNorm : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hDiff : ‖g y - g x‖ ≤ C * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hBound hs hx hy
  have hLinear : ‖D x (y - x)‖ ≤ C * ‖y - x‖ :=
    (D x).le_opNorm (y - x) |>.trans (mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _))
  rw [normalizedRemainder, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  calc
    ‖y - x‖⁻¹ * ‖g y - g x - D x (y - x)‖ ≤
        ‖y - x‖⁻¹ * (C * ‖y - x‖ + C * ‖y - x‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add hDiff hLinear)
    _ = 2 * C := by field_simp; ring

variable [CompleteSpace G]

/-- Actual within-differentiation of an actual infinite series on a convex
source set, proved from MVT and Tannery. This applies at the closed-halfspace
boundary and does not require globally differentiable individual summands. -/
theorem hasFDerivWithinAt_tsum_of_summable_bound
    (s : Set E2) (hs : Convex ℝ s) (g : ℕ → E2 → G)
    (D : ℕ → E2 → E2 →L[ℝ] G) (C : ℕ → ℝ) (hC : Summable C)
    (hD : ∀ n y, y ∈ s → HasFDerivWithinAt (g n) (D n y) s y)
    (hBound : ∀ n y, y ∈ s → ‖D n y‖ ≤ C n)
    (hSum : ∀ y ∈ s, Summable (fun n => g n y)) (x : E2) (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' n, g n y) (∑' n, D n x) s x := by
  have hDSum : Summable (fun n => D n x) :=
    hC.of_norm_bounded (fun n => hBound n x hx)
  have hRemainderSum : ∀ y ∈ s,
      (∑' n, normalizedRemainder (g n) (D n x) x y) =
        normalizedRemainder (fun y => ∑' n, g n y) (∑' n, D n x) x y := by
    intro y hy
    have hEval : HasSum (fun n => D n x (y - x)) ((∑' n, D n x) (y - x)) :=
      hDSum.hasSum.mapL (ContinuousLinearMap.apply ℝ G (y - x))
    exact (((hSum y hy).hasSum.sub (hSum x hx).hasSum).sub hEval).const_smul
      ‖y - x‖⁻¹ |>.tsum_eq
  have hTannery : Tendsto (fun y => ∑' n, normalizedRemainder (g n) (D n x) x y)
      (𝓝[s] x) (𝓝 (∑' n : ℕ, (0 : G))) := by
    have hTwoC : Summable (fun n => 2 * C n) := by
      simpa only [smul_eq_mul] using hC.const_smul (2 : ℝ)
    apply tendsto_tsum_of_dominated_convergence hTwoC
    · intro n
      exact normalizedRemainder_tendsto (g n) (D n x) s x (hD n x hx)
    · filter_upwards [self_mem_nhdsWithin] with y hy n
      exact normalizedRemainder_bound (g n) (D n) s hs (C n) (hD n) (hBound n) x y hx hy
  have hLimit : Tendsto
      (normalizedRemainder (fun y => ∑' n, g n y) (∑' n, D n x) x)
      (𝓝[s] x) (𝓝 0) := by
    simpa only [tsum_zero] using hTannery.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hRemainderSum y hy)
  apply hasFDerivWithinAt_iff_tendsto.mpr
  simpa only [normalizedRemainder, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_zero] using hLimit.norm

end Remainders
/-- Literal normal reflection/dilation and unchanged tangential coordinate,
as an actual Euclidean continuous linear map. -/
def normalDilation (b : ℝ) : E2 →L[ℝ] E2 :=
  (-b) • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (basis2 0) +
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (basis2 1)

@[simp] theorem normalDilation_apply_zero (b : ℝ) (x : E2) :
    normalDilation b x 0 = -b * x 0 := by
  simp [normalDilation, basis2]

@[simp] theorem normalDilation_apply_one (b : ℝ) (x : E2) :
    normalDilation b x 1 = x 1 := by
  simp [normalDilation, basis2]

theorem normalDilation_basis (b : ℝ) (i : Fin 2) :
    normalDilation b (basis2 i) = (if i = 0 then -b else 1) • basis2 i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [basis2]

/-- Genuine L2 norm estimate; this is not a bound in the raw Pi maximum norm. -/
theorem normalDilation_norm_apply_le (b : ℝ) (hb : 1 ≤ b) (x : E2) :
    ‖normalDilation b x‖ ≤ b * ‖x‖ := by
  have hb0 : 0 ≤ b := by linarith
  have hA : ‖normalDilation b x‖ ^ 2 = b ^ 2 * (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [normalDilation_apply_zero, normalDilation_apply_one]
    ring
  have hx : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb0 (norm_nonneg _))).mp
  rw [hA, mul_pow, hx]
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hb2) (sq_nonneg (x 1))]

theorem normalDilation_norm_le (b : ℝ) (hb : 1 ≤ b) : ‖normalDilation b‖ ≤ b :=
  ContinuousLinearMap.opNorm_le_bound _ (by linarith) (normalDilation_norm_apply_le b hb)

theorem normalDilation_fixes_boundary (b : ℝ) (x : E2) (hx : x 0 = 0) :
    normalDilation b x = x := by
  ext i
  fin_cases i
  · simp [hx]
  · simp

/-- Actual continuous linear precomposition in every slot of a Euclidean jet. -/
def dilationJetMap (k : ℕ) (b : ℝ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4 :=
  ContinuousMultilinearMap.compContinuousLinearMapL (F := E4) (fun _ => normalDilation b)

@[simp] theorem dilationJetMap_apply (k : ℕ) (b : ℝ)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4) :
    dilationJetMap k b J = J.compContinuousLinearMap (fun _ => normalDilation b) := rfl

theorem dilationJetMap_norm_le (k : ℕ) (b : ℝ) (hb : 1 ≤ b) :
    ‖dilationJetMap k b‖ ≤ b ^ k := by
  calc
    _ ≤ ‖normalDilation b‖ ^ k := by
      simpa [dilationJetMap] using ContinuousMultilinearMap.norm_compContinuousLinearMapL_le E4
        (fun _ : Fin k => normalDilation b)
    _ ≤ b ^ k := pow_le_pow_left₀ (norm_nonneg _) (normalDilation_norm_le b hb) k
theorem dilationJetMap_norm_apply_le (k : ℕ) (b : ℝ) (hb : 1 ≤ b)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4) :
    ‖dilationJetMap k b J‖ ≤ b ^ k * ‖J‖ :=
  (dilationJetMap k b).le_opNorm J |>.trans
    (mul_le_mul_of_nonneg_right (dilationJetMap_norm_le k b hb) (norm_nonneg J))

/-- Absolute summability of actual reflected jets follows from weighted
summability and the actual diagonal Euclidean operator bound. -/
theorem dilationJet_series_summable (a : ℕ → ℝ) (k : ℕ)
    (hSum : Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4) :
    Summable (fun n => a n • dilationJetMap k ((2 : ℝ) ^ n) J) := by
  have hMajorant : Summable (fun n => ‖J‖ * (|a n| * ((2 : ℝ) ^ n) ^ k)) := by
    simpa only [smul_eq_mul] using hSum.const_smul ‖J‖
  apply hMajorant.of_norm_bounded
  intro n
  rw [norm_smul, Real.norm_eq_abs]
  have hNorm := dilationJetMap_norm_apply_le k ((2 : ℝ) ^ n)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) J
  calc
    |a n| * ‖dilationJetMap k ((2 : ℝ) ^ n) J‖ ≤
        |a n| * (((2 : ℝ) ^ n) ^ k * ‖J‖) :=
      mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)
    _ = ‖J‖ * (|a n| * ((2 : ℝ) ^ n) ^ k) := by ring

/-- The actual dyadic reflection moments match every actual multilinear jet.
The proof tests the actual Euclidean coordinate basis; each normal argument
contributes one factor -2^n, and the corresponding actual moment is one. -/
theorem dilationJet_moments (a : ℕ → ℝ)
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1)
    (k : ℕ) (J : ContinuousMultilinearMap ℝ (fun _ : Fin k => E2) E4) :
    (∑' n, a n • dilationJetMap k ((2 : ℝ) ^ n) J) = J := by
  classical
  have hTerms := dilationJet_series_summable a k (hSum k) J
  have hScalar : ∀ r : ℕ, Summable (fun n => a n * (-((2 : ℝ) ^ n)) ^ r) := by
    intro r
    apply (hSum r).of_norm_bounded
    intro n
    simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n), le_refl]
  have hMaps : (∑' n, a n • dilationJetMap k ((2 : ℝ) ^ n) J).toMultilinearMap =
      J.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : Fin k => (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    intro v
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (∑' n, a n • dilationJetMap k ((2 : ℝ) ^ n) J)
      (fun i => basis2 (v i)) = J (fun i => basis2 (v i))
    rw [tsum_apply hTerms]
    let r : ℕ := (Finset.univ.filter (fun i : Fin k => v i = 0)).card
    have hEval : ∀ n,
        (a n • dilationJetMap k ((2 : ℝ) ^ n) J) (fun i => basis2 (v i)) =
          (a n * (-((2 : ℝ) ^ n)) ^ r) • J (fun i => basis2 (v i)) := by
      intro n
      simp only [smul_apply, dilationJetMap_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, normalDilation_basis]
      rw [J.map_smul_univ]
      have hProduct : (∏ i : Fin k, if v i = 0 then -((2 : ℝ) ^ n) else 1) =
          (-((2 : ℝ) ^ n)) ^ r := by
        simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, r]
      rw [hProduct, smul_smul]
    simp_rw [hEval]
    rw [(hScalar r).tsum_smul_const, hMoment r, one_smul]
  ext1 v
  exact congrArg (fun M : MultilinearMap ℝ (fun _ : Fin k => E2) E4 => M v) hMaps

/-- Actual currying commutes with the actual linear reflection in every slot.
This identifies the next reflected jet with the true chain-rule derivative. -/
theorem dilationJetMap_curryLeft (k : ℕ) (b : ℝ)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E2) E4) :
    (dilationJetMap (k + 1) b J).curryLeft =
      ((dilationJetMap k b).comp J.curryLeft).comp (normalDilation b) := by
  ext1 u
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.curryLeft_apply,
    dilationJetMap_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

open KnotHolonomy.Geometry.HalfSpace2CompactJets

/-- The actual closed lower halfspace, complementary to the unchanged native H. -/
def lowerHalfSpace : Set E2 := {x | x 0 ≤ 0}

@[simp] theorem mem_lowerHalfSpace (x : E2) : x ∈ lowerHalfSpace ↔ x 0 ≤ 0 := Iff.rfl

theorem lowerHalfSpace_closed : IsClosed lowerHalfSpace :=
  isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const

theorem lowerHalfSpace_convex : Convex ℝ lowerHalfSpace := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) 0 ≤ 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
    (mul_nonpos_of_nonneg_of_nonpos hb hy)

theorem H_union_lowerHalfSpace : H ∪ lowerHalfSpace = univ := by
  ext x
  simp only [mem_union, mem_H, mem_lowerHalfSpace, mem_univ, iff_true]
  exact le_total 0 (x 0)

theorem normalDilation_maps_lower (b : ℝ) (hb : 0 ≤ b) :
    MapsTo (normalDilation b) lowerHalfSpace H := by
  intro x hx
  rw [mem_H, normalDilation_apply_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) hx

/-- Literal reflected canonical jet summand. -/
def reflectionTerm (a : ℕ → ℝ) (f : E2 → E4) (k n : ℕ) (x : E2) : Jet k :=
  a n • dilationJetMap k ((2 : ℝ) ^ n) (jet f k (normalDilation ((2 : ℝ) ^ n) x))

/-- Literal actual lower-side jet series, including the boundary. -/
def negativeJet (a : ℕ → ℝ) (f : E2 → E4) (k : ℕ) (x : E2) : Jet k :=
  ∑' n, reflectionTerm a f k n x

theorem reflectionTerm_bound (a : ℕ → ℝ) (f : E2 → E4) (k n : ℕ) (M : ℝ)
    (hM : ∀ z ∈ H, ‖jet f k z‖ ≤ M) (x : E2) (hx : x ∈ lowerHalfSpace) :
    ‖reflectionTerm a f k n x‖ ≤ M * (|a n| * ((2 : ℝ) ^ n) ^ k) := by
  rw [reflectionTerm, norm_smul, Real.norm_eq_abs]
  have hA := normalDilation_maps_lower ((2 : ℝ) ^ n) (by positivity) hx
  have hJ := hM _ hA
  have hPre := dilationJetMap_norm_apply_le k ((2 : ℝ) ^ n)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (jet f k (normalDilation ((2 : ℝ) ^ n) x))
  calc
    _ ≤ |a n| * (((2 : ℝ) ^ n) ^ k * M) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact hPre.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
    _ = M * (|a n| * ((2 : ℝ) ^ n) ^ k) := by ring

/-- Summability follows from actual compact canonical-jet bounds. -/
theorem reflectionTerm_summable (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) (k : ℕ)
    (hSum : Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (x : E2) (hx : x ∈ lowerHalfSpace) : Summable (fun n => reflectionTerm a f k n x) := by
  obtain ⟨M, _, hM⟩ := exists_jet_bound hf hs k
  have hMajorant : Summable (fun n => M * (|a n| * ((2 : ℝ) ^ n) ^ k)) := by
    simpa only [smul_eq_mul] using hSum.const_smul M
  exact hMajorant.of_norm_bounded (fun n => reflectionTerm_bound a f k n M hM x hx)

/-- Uniformly summable actual jets are continuous up to the lower boundary. -/
theorem negativeJet_continuousOn (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) (k : ℕ)
    (hSum : Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k)) :
    ContinuousOn (negativeJet a f k) lowerHalfSpace := by
  obtain ⟨M, _, hM⟩ := exists_jet_bound hf hs k
  have hMajorant : Summable (fun n => M * (|a n| * ((2 : ℝ) ^ n) ^ k)) := by
    simpa only [smul_eq_mul] using hSum.const_smul M
  have hCont : ∀ n, ContinuousOn (reflectionTerm a f k n) lowerHalfSpace := by
    intro n
    exact ((dilationJetMap k ((2 : ℝ) ^ n)).continuous.comp_continuousOn
      ((jet_continuousOn hf k).comp (normalDilation ((2 : ℝ) ^ n)).continuous.continuousOn
        (normalDilation_maps_lower _ (by positivity)))).const_smul (a n)
  exact continuousOn_tsum hCont hMajorant (fun n x hx => reflectionTerm_bound a f k n M hM x hx)

/-- The actual canonical upper jets, composed with actual linear reflection,
have the actual next reflected jet as derivative, also at the boundary. -/
theorem reflectionTerm_hasFDerivWithinAt (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (k n : ℕ) (x : E2) (hx : x ∈ lowerHalfSpace) :
    HasFDerivWithinAt (reflectionTerm a f k n)
      (reflectionTerm a f (k + 1) n x).curryLeft lowerHalfSpace x := by
  have hMaps := normalDilation_maps_lower ((2 : ℝ) ^ n) (by positivity)
  have hJet := (jet_hasFDerivWithinAt hf k (hMaps hx)).comp x
    (normalDilation ((2 : ℝ) ^ n)).hasFDerivAt.hasFDerivWithinAt hMaps
  have hPre := (dilationJetMap k ((2 : ℝ) ^ n)).hasFDerivAt.comp_hasFDerivWithinAt x hJet
  have hScaled := hPre.const_smul (a n)
  apply hScaled.congr_fderiv
  change a n • ((dilationJetMap k ((2 : ℝ) ^ n)).comp
    ((jet f (k + 1) (normalDilation ((2 : ℝ) ^ n) x)).curryLeft.comp
      (normalDilation ((2 : ℝ) ^ n)))) =
        (a n • dilationJetMap (k + 1) ((2 : ℝ) ^ n)
          (jet f (k + 1) (normalDilation ((2 : ℝ) ^ n) x))).curryLeft
  rw [← ContinuousLinearMap.comp_assoc, ← dilationJetMap_curryLeft]
  ext1 u
  ext1 v
  simp only [smul_apply, ContinuousMultilinearMap.curryLeft_apply]

/-- Genuine lower within-derivative of the actual jet series. Its boundary
remainder is proved by the actual MVT/Tannery lemma above. -/
theorem negativeJet_hasFDerivWithinAt (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (k : ℕ) (x : E2) (hx : x ∈ lowerHalfSpace) :
    HasFDerivWithinAt (negativeJet a f k) (negativeJet a f (k + 1) x).curryLeft
      lowerHalfSpace x := by
  obtain ⟨M, _, hM⟩ := exists_jet_bound hf hs (k + 1)
  have hMajorant : Summable (fun n => M * (|a n| * ((2 : ℝ) ^ n) ^ (k + 1))) := by
    simpa only [smul_eq_mul] using (hSum (k + 1)).const_smul M
  have hD : HasFDerivWithinAt (negativeJet a f k)
      (∑' n, (reflectionTerm a f (k + 1) n x).curryLeft) lowerHalfSpace x := by
    apply hasFDerivWithinAt_tsum_of_summable_bound lowerHalfSpace lowerHalfSpace_convex
      (reflectionTerm a f k) (fun n y => (reflectionTerm a f (k + 1) n y).curryLeft)
      (fun n => M * (|a n| * ((2 : ℝ) ^ n) ^ (k + 1))) hMajorant
    · intro n y hy
      exact reflectionTerm_hasFDerivWithinAt a f hf k n y hy
    · intro n y hy
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact reflectionTerm_bound a f (k + 1) n M hM y hy
    · intro y hy
      exact reflectionTerm_summable a f hf hs k (hSum k) y hy
    · exact hx
  apply hD.congr_fderiv
  let curryMap : Jet (k + 1) →L[ℝ] (E2 →L[ℝ] Jet k) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E2) E4).toLinearIsometry.toContinuousLinearMap
  exact (curryMap.map_tsum
    (reflectionTerm_summable a f hf hs (k + 1) (hSum (k + 1)) x hx)).symm
/-- Actual equality of every canonical jet at the boundary, derived from
multilinearity in the actual coordinates and the actual scalar moments. -/
theorem negativeJet_boundary (a : ℕ → ℝ) (f : E2 → E4)
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1)
    (k : ℕ) (x : E2) (hx : x 0 = 0) : negativeJet a f k x = jet f k x := by
  simp only [negativeJet, reflectionTerm]
  simp_rw [normalDilation_fixes_boundary _ x hx]
  exact dilationJet_moments a hSum hMoment k (jet f k x)

/-- Literal reflected extension, with the original actual function on H. -/
def extension (a : ℕ → ℝ) (f : E2 → E4) (x : E2) : E4 :=
  if x ∈ H then f x else ∑' n, a n • f (normalDilation ((2 : ℝ) ^ n) x)

/-- The actual glued jet family; matching and differentiation are proved below. -/
def extensionJet (a : ℕ → ℝ) (f : E2 → E4) (k : ℕ) (x : E2) : Jet k :=
  if x ∈ H then jet f k x else negativeJet a f k x

theorem extension_eq_H (a : ℕ → ℝ) (f : E2 → E4) (x : E2) (hx : x ∈ H) :
    extension a f x = f x := by simp [extension, hx]

theorem extension_eq_negative (a : ℕ → ℝ) (f : E2 → E4) (x : E2) (hx : x 0 < 0) :
    extension a f x = ∑' n, a n • f (normalDilation ((2 : ℝ) ^ n) x) := by
  have hxH : x ∉ H := fun h => (not_le_of_gt hx) ((mem_H x).mp h)
  simp [extension, hxH]

theorem extensionJet_eq_H (a : ℕ → ℝ) (f : E2 → E4) (k : ℕ) (x : E2) (hx : x ∈ H) :
    extensionJet a f k x = jet f k x := by simp [extensionJet, hx]

/-- The glued jets equal the actual lower series on the entire closed lower
halfspace, because actual moment matching was proved at the boundary. -/
theorem extensionJet_eq_lower (a : ℕ → ℝ) (f : E2 → E4)
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1)
    (k : ℕ) (x : E2) (hx : x ∈ lowerHalfSpace) :
    extensionJet a f k x = negativeJet a f k x := by
  by_cases hxH : x ∈ H
  · rw [extensionJet_eq_H a f k x hxH, negativeJet_boundary a f hSum hMoment k x
      (le_antisymm hx ((mem_H x).mp hxH))]
  · simp [extensionJet, hxH]

/-- Actual global continuity follows from the actual closed-halfspace cover. -/
theorem extensionJet_continuous (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1) (k : ℕ) :
    Continuous (extensionJet a f k) := by
  have hUpper : ContinuousOn (extensionJet a f k) H :=
    (jet_continuousOn hf k).congr (fun x hx => extensionJet_eq_H a f k x hx)
  have hLower : ContinuousOn (extensionJet a f k) lowerHalfSpace :=
    (negativeJet_continuousOn a f hf hs k (hSum k)).congr
      (fun x hx => extensionJet_eq_lower a f hSum hMoment k x hx)
  have hUnion := hUpper.union_of_isClosed hLower H_closed lowerHalfSpace_closed
  rw [H_union_lowerHalfSpace] at hUnion
  exact continuousOn_univ.mp hUnion

theorem H_mem_nhds_of_pos (x : E2) (hx : 0 < x 0) : H ∈ 𝓝 x := by
  have hOpen : IsOpen {y : E2 | 0 < y 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  exact mem_of_superset (hOpen.mem_nhds hx) (fun y hy => (mem_H y).mpr hy.le)

theorem lowerHalfSpace_mem_nhds_of_neg (x : E2) (hx : x 0 < 0) : lowerHalfSpace ∈ 𝓝 x := by
  have hOpen : IsOpen {y : E2 | y 0 < 0} :=
    isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  exact mem_of_superset (hOpen.mem_nhds hx) (fun y hy => (mem_lowerHalfSpace y).mpr hy.le)

/-- The actual full derivative is the actual curried next jet. At a boundary
point the two genuine within-derivatives are combined by union, not merely by
matching symbolic derivative expressions. -/
theorem extensionJet_hasFDerivAt (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1) (k : ℕ) (x : E2) :
    HasFDerivAt (extensionJet a f k) (extensionJet a f (k + 1) x).curryLeft x := by
  have hUpper (hx : x ∈ H) : HasFDerivWithinAt (extensionJet a f k)
      (extensionJet a f (k + 1) x).curryLeft H x := by
    rw [extensionJet_eq_H a f (k + 1) x hx]
    exact (jet_hasFDerivWithinAt hf k hx).congr'
      (fun y hy => extensionJet_eq_H a f k y hy) hx
  have hLower (hx : x ∈ lowerHalfSpace) : HasFDerivWithinAt (extensionJet a f k)
      (extensionJet a f (k + 1) x).curryLeft lowerHalfSpace x := by
    rw [extensionJet_eq_lower a f hSum hMoment (k + 1) x hx]
    exact (negativeJet_hasFDerivWithinAt a f hf hs hSum k x hx).congr'
      (fun y hy => extensionJet_eq_lower a f hSum hMoment k y hy) hx
  by_cases hxH : x ∈ H
  · by_cases hxL : x ∈ lowerHalfSpace
    · have hUnion := (hUpper hxH).union (hLower hxL)
      rw [H_union_lowerHalfSpace] at hUnion
      exact hasFDerivWithinAt_univ.mp hUnion
    · exact (hUpper hxH).hasFDerivAt
        (H_mem_nhds_of_pos x (lt_of_not_ge ((mem_lowerHalfSpace x).not.mp hxL)))
  · have hxNeg : x 0 < 0 := lt_of_not_ge ((mem_H x).not.mp hxH)
    exact (hLower hxNeg.le).hasFDerivAt (lowerHalfSpace_mem_nhds_of_neg x hxNeg)

/-- The actual zeroth glued jet is the literal reflected extension. -/
theorem extensionJet_zero_eq (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k)) (x : E2) :
    (extensionJet a f 0 x).curry0 = extension a f x := by
  by_cases hxH : x ∈ H
  · rw [extensionJet_eq_H a f 0 x hxH, extension_eq_H a f x hxH]
    rfl
  · rw [extensionJet, ite_eq_right hxH, extension, ite_eq_right hxH]
    change (∑' n, reflectionTerm a f 0 n x) (0 : Fin 0 → E2) =
      ∑' n, a n • f (normalDilation ((2 : ℝ) ^ n) x)
    rw [tsum_apply (reflectionTerm_summable a f hf hs 0 (hSum 0) x
      (le_of_not_ge ((mem_H x).not.mp hxH)))]
    apply tsum_congr
    intro n
    simp only [reflectionTerm, smul_apply, dilationJetMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, jet, iteratedFDerivWithin_zero_apply]

/-- An actual Taylor derivative ladder for one already defined actual F. Every
field is proved from actual continuity/derivatives, including the boundary. -/
theorem extension_hasFTaylorSeries (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (extension a f)
      (fun x k => extensionJet a f k x) univ where
  zero_eq x _ := extensionJet_zero_eq a f hf hs hSum x
  fderivWithin k _ x _ := (extensionJet_hasFDerivAt a f hf hs hSum hMoment k x).hasFDerivWithinAt
  cont k _ := (extensionJet_continuous a f hf hs hSum hMoment k).continuousOn

/-- Genuine globally C∞ extension of the actual compactly supported within-
smooth halfspace function. No jet-matching or ambient-extension field is an input. -/
theorem extension_smooth (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1) :
    ContDiff ℝ ∞ (extension a f) :=
  contDiffOn_univ.mp (extension_hasFTaylorSeries a f hf hs hSum hMoment).contDiffOn

/-- Literal actual extension with the already proved fixed arithmetic coefficients. -/
def seeleyExtension (f : E2 → E4) : E2 → E4 :=
  extension KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient f

theorem seeleyExtension_eq_H (f : E2 → E4) : EqOn (seeleyExtension f) f H :=
  fun x hx => extension_eq_H _ f x hx

/-- Unconditional geometry theorem: the coefficient hypotheses are discharged
by the actual frozen arithmetic construction. -/
theorem seeleyExtension_smooth (f : E2 → E4) (hf : ContDiffOn ℝ ∞ f H)
    (hs : IsCompact (relativeSupport f)) : ContDiff ℝ ∞ (seeleyExtension f) :=
  extension_smooth _ f hf hs
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_weighted_summable
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_negative_moment

theorem exists_global_smooth_extension_on_halfSpace (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) :
    ∃ F : E2 → E4, ContDiff ℝ ∞ F ∧ EqOn F f H :=
  ⟨seeleyExtension f, seeleyExtension_smooth f hf hs, seeleyExtension_eq_H f⟩

/-- The proved derivative ladder is the actual global canonical derivative
ladder, by uniqueness on the actual ambient open domain. -/
theorem extensionJet_eq_iteratedFDeriv (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1) (k : ℕ) (x : E2) :
    extensionJet a f k x = iteratedFDeriv ℝ k (extension a f) x := by
  have h : extensionJet a f k x = iteratedFDerivWithin ℝ k (extension a f) univ x :=
    (extension_hasFTaylorSeries a f hf hs hSum hMoment).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (by simp) uniqueDiffOn_univ (mem_univ x)
  simpa only [iteratedFDerivWithin_univ] using h

/-- All actual ambient canonical jets agree with the original actual within-
jets throughout the native halfspace, including its boundary. -/
theorem extension_iteratedFDeriv_eq_on_H (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1)
    (k : ℕ) (x : E2) (hx : x ∈ H) :
    iteratedFDeriv ℝ k (extension a f) x = jet f k x := by
  rw [← extensionJet_eq_iteratedFDeriv a f hf hs hSum hMoment k x]
  exact extensionJet_eq_H a f k x hx

/-- Actual fixed-coefficient Seeley extension preserves every finite canonical
jet on the native halfspace without adding an extension hypothesis. -/
theorem seeleyExtension_iteratedFDeriv_eq_on_H (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (k : ℕ) (x : E2) (hx : x ∈ H) :
    iteratedFDeriv ℝ k (seeleyExtension f) x = jet f k x :=
  extension_iteratedFDeriv_eq_on_H _ f hf hs
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_weighted_summable
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_negative_moment k x hx

/-- Actual ambient first derivatives equal the canonical original within-
derivatives; this uses genuine extension smoothness and native unique differentiability. -/
theorem extension_fderiv_eq_within (a : ℕ → ℝ) (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f))
    (hSum : ∀ k : ℕ, Summable (fun n => |a n| * ((2 : ℝ) ^ n) ^ k))
    (hMoment : ∀ k : ℕ, (∑' n, a n * (-((2 : ℝ) ^ n)) ^ k) = 1)
    (x : E2) (hx : x ∈ H) :
    fderiv ℝ (extension a f) x = fderivWithin ℝ f H x := by
  have hFull : HasFDerivAt (extension a f) (fderiv ℝ (extension a f) x) x :=
    ((extension_smooth a f hf hs hSum hMoment).differentiable (by simp) x).hasFDerivAt
  have hD : HasFDerivWithinAt f (fderiv ℝ (extension a f) x) H x :=
    hFull.hasFDerivWithinAt.congr' (fun y hy => (extension_eq_H a f y hy).symm) hx
  exact (hD.fderivWithin (H_uniqueDiffOn x hx)).symm

/-- Actual fixed-coefficient ambient first derivative preservation on H. -/
theorem seeleyExtension_fderiv_eq_within (f : E2 → E4)
    (hf : ContDiffOn ℝ ∞ f H) (hs : IsCompact (relativeSupport f)) (x : E2) (hx : x ∈ H) :
    fderiv ℝ (seeleyExtension f) x = fderivWithin ℝ f H x :=
  extension_fderiv_eq_within _ f hf hs
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_weighted_summable
    KnotHolonomy.Geometry.HalfSpace2ExtensionCoefficients.coefficient_negative_moment x hx

end KnotHolonomy.Geometry.HalfSpace2JetSeries