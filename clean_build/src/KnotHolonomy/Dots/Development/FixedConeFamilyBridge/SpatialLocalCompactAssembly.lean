import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthScalarLocalization
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Exact finite assembly of locally compact physical L² maps

This ordinary gluing lemma avoids assuming a smooth partition of unity.
The actual local scalar cutoffs are squared and summed.  On the fixed
compact support a finite selection has sum of squares at least one, so the
bounded continuous reciprocal of `max 1` of that sum reconstructs the
original map exactly.  Its local compactness premises must be supplied by
proved native H¹ realizations and Rellich before it is a native conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FixedConeBridge
open SU2OneForm SpatialHessian

/-- Literal multiplication by a real bounded continuous scalar on the
unchanged physical L² carrier. -/
def spatialRealBoundedScalar (c : Spatial →ᵇ ℝ) :
    RealSpatialL2 →L[ℝ] RealSpatialL2 :=
  realScalarL2 volume c c.continuous.aestronglyMeasurable ‖c‖
    (Eventually.of_forall c.norm_coe_le_norm)

theorem spatialRealBoundedScalar_ae (c : Spatial →ᵇ ℝ) (u : RealSpatialL2) :
    spatialRealBoundedScalar c u =ᵐ[volume] fun x => c x • u x :=
  realScalarL2_ae volume c c.continuous.aestronglyMeasurable ‖c‖
    (Eventually.of_forall c.norm_coe_le_norm) u

theorem spatialRealBoundedScalar_mul (a b : Spatial →ᵇ ℝ) :
    spatialRealBoundedScalar (a * b) =
      (spatialRealBoundedScalar a).comp (spatialRealBoundedScalar b) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [spatialRealBoundedScalar_ae (a * b) u,
    spatialRealBoundedScalar_ae a (spatialRealBoundedScalar b u),
    spatialRealBoundedScalar_ae b u] with x hab ha hb
  change spatialRealBoundedScalar (a * b) u x =
    spatialRealBoundedScalar a (spatialRealBoundedScalar b u) x
  rw [hab, ha, hb]
  exact mul_smul (a x) (b x) (u x)

theorem spatialRealBoundedScalar_sum {ι : Type*} (t : Finset ι)
    (c : ι → Spatial →ᵇ ℝ) :
    spatialRealBoundedScalar (∑ i ∈ t, c i) =
      ∑ i ∈ t, spatialRealBoundedScalar (c i) := by
  ext u : 1
  simp only [sum_apply]
  apply Lp.ext
  have ha := Lp.coeFn_finsetSum t (fun i => spatialRealBoundedScalar (c i) u)
  have hb := eventuallyEq_sum (fun i (_ : i ∈ t) => spatialRealBoundedScalar_ae (c i) u)
  filter_upwards [spatialRealBoundedScalar_ae (∑ i ∈ t, c i) u, ha.trans hb] with x hs ht
  rw [hs, ht]
  simp only [Finset.sum_apply, BoundedContinuousFunction.coe_sum, Finset.sum_smul]

/-- Exact finite scalar reconstruction of a compactly localized physical
L² map.  This is a compositional helper, not a native analytic supplier. -/
theorem spatialCompact_of_finite_cutoffs
    {D ι : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (V : D →L[ℝ] RealSpatialL2) (S : Set Spatial)
    (hs : ∀ u : D, ∀ᵐ x : Spatial ∂volume, x ∉ S → V u x = 0)
    (t : Finset ι) (c : ι → Spatial →ᵇ ℝ)
    (hcover : ∀ x ∈ S, ∃ i ∈ t, c i x = 1)
    (hlocal : ∀ i ∈ t, IsCompactOperator ((spatialRealBoundedScalar (c i)).comp V)) :
    IsCompactOperator V := by
  classical
  let d : Spatial →ᵇ ℝ := ∑ i ∈ t, c i * c i
  have hd (x : Spatial) : d x = ∑ i ∈ t, (c i x) ^ 2 := by
    simp only [d, BoundedContinuousFunction.coe_sum, Finset.sum_apply,
      BoundedContinuousFunction.coe_mul, Pi.mul_apply, pow_two]
  have hdge (x : Spatial) (hx : x ∈ S) : 1 ≤ d x := by
    obtain ⟨i, hi, hix⟩ := hcover x hx
    rw [hd]
    have h := Finset.single_le_sum (fun j (_ : j ∈ t) => sq_nonneg (c j x)) hi
    simpa only [hix, one_pow] using h
  have hden (x : Spatial) : 0 < max 1 (d x) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let b : Spatial →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => 1 / max 1 (d x))
    (continuous_const.div (continuous_const.max d.continuous) (fun x => ne_of_gt (hden x)))
    1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hden x))]
      exact (div_le_one (hden x)).mpr (le_max_left _ _))
  let Q : D →L[ℝ] RealSpatialL2 :=
    ∑ i ∈ t, (spatialRealBoundedScalar (c i)).comp ((spatialRealBoundedScalar (c i)).comp V)
  have hQ : IsCompactOperator Q :=
    (compactOperator (RingHom.id ℝ) D RealSpatialL2).sum_mem
      (fun i hi => (hlocal i hi).clm_comp (spatialRealBoundedScalar (c i)))
  have hQeq : Q = (spatialRealBoundedScalar d).comp V := by
    dsimp only [Q, d]
    rw [spatialRealBoundedScalar_sum]
    ext u : 1
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun T : RealSpatialL2 →L[ℝ] RealSpatialL2 => T (V u))
      (spatialRealBoundedScalar_mul (c i) (c i)).symm
  have hEq : (spatialRealBoundedScalar b).comp Q = V := by
    rw [hQeq]
    ext u : 1
    change spatialRealBoundedScalar b (spatialRealBoundedScalar d (V u)) = V u
    apply Lp.ext
    filter_upwards [spatialRealBoundedScalar_ae b (spatialRealBoundedScalar d (V u)),
      spatialRealBoundedScalar_ae d (V u), hs u] with x hb hdv hsu
    rw [hb, hdv, ← mul_smul]
    by_cases hx : x ∈ S
    · have hdx : 0 < d x := lt_of_lt_of_le zero_lt_one (hdge x hx)
      change (1 / max 1 (d x) * d x) • V u x = V u x
      rw [max_eq_right (hdge x hx), one_div, inv_mul_cancel₀ (ne_of_gt hdx), one_smul]
    · rw [hsu hx, smul_zero]
  rw [← hEq]
  exact hQ.clm_comp (spatialRealBoundedScalar b)

/-- Compactness glues from genuine local cutoff maps on a fixed compact
support.  The finite subcover and reciprocal correction are constructed. -/
theorem spatialCompact_of_local_cutoffs
    {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (V : D →L[ℝ] RealSpatialL2) (S : Set Spatial) (hS : IsCompact S)
    (hs : ∀ u : D, ∀ᵐ x : Spatial ∂volume, x ∉ S → V u x = 0)
    (c : S → Spatial →ᵇ ℝ)
    (hcone : ∀ p : S, ∀ᶠ x : Spatial in 𝓝 (p : Spatial), c p x = 1)
    (hlocal : ∀ p : S, IsCompactOperator ((spatialRealBoundedScalar (c p)).comp V)) :
    IsCompactOperator V := by
  obtain ⟨t, ht⟩ := hS.elim_nhds_subcover' (fun x hx => {y | c ⟨x, hx⟩ y = 1})
    (fun x hx => hcone ⟨x, hx⟩)
  apply spatialCompact_of_finite_cutoffs V S hs t c
  · intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi, hix⟩
  · intro p hp
    exact hlocal p

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
