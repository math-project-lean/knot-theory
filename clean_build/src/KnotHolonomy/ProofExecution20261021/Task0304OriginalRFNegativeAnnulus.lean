import KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Module
import KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
import KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Maps.Basic

/-! Same original raw ONE family with a parameterized small negative-raw annulus.
Registration-before-native is required. This complete-body draft has not been
elaborated or kernel checked. The raw ONE tuple is selected first; subsequent
north and property-level Gauss helpers must consume exactly this returned tuple.
No second existential tuple is identified and no Gauss conclusion is an input. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter
open scoped _root_.Topology Manifold ContDiff InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality
  (rawV ball_safe_packet_actual_original_rf_raw_transversality)
open KnotHolonomy.ProofExecution20261021.Task0304CompactTransverseSecant
  (compact_transverse_secant)
open private normalized_remainder_bound from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalRFNegativeAnnulus

/-- The literal physical negative-time variation, before any sphere motion. -/
private def rawNegativeN (m : ℕ) (hm : 0 < m)
    (q : ℝ × PositiveCarrier m hm) : E4 :=
  OrientedSphereChart.ambientMap
    (TargetSeifertPairing.rawNormalOffset m hm (-q.1) q.2)

/-- The actual time derivative at the current offset, with the negative sign. -/
private def rawNegativeD (m : ℕ) (hm : 0 < m)
    (q : ℝ × PositiveCarrier m hm) : E4 :=
  -fderiv ℝ OrientedSphereChart.ambientMap
    (TargetSeifertPairing.rawNormalOffset m hm (-q.1) q.2)
    (positiveUnitNormal m hm q.2)

private theorem continuous_rawNegativeRawPoint (m : ℕ) (hm : 0 < m) :
    Continuous (fun q : ℝ × PositiveCarrier m hm =>
      TargetSeifertPairing.rawNormalOffset m hm (-q.1) q.2) := by
  change Continuous (fun q : ℝ × PositiveCarrier m hm =>
    (q.2 : Space) + (-q.1) • positiveUnitNormal m hm q.2)
  exact (continuous_subtype_val.comp continuous_snd).add
    (continuous_fst.neg.smul
      ((positiveUnitNormal_continuous m hm).comp continuous_snd))

private theorem continuous_rawNegativeN (m : ℕ) (hm : 0 < m) :
    Continuous (rawNegativeN m hm) := by
  simpa only [rawNegativeN, Function.comp_def] using!
    OrientedSphereChart.ambientMap_contDiff.continuous.comp
      (continuous_rawNegativeRawPoint m hm)

private theorem continuous_rawNegativeD (m : ℕ) (hm : 0 < m) :
    Continuous (rawNegativeD m hm) := by
  have hA : Continuous (fun q : OrientedSphereChart.R3 × OrientedSphereChart.R3 =>
      fderiv ℝ OrientedSphereChart.ambientMap q.1 q.2) :=
    OrientedSphereChart.ambientMap_contDiff.continuous_fderiv_apply (by simp)
  have hpair : Continuous (fun q : ℝ × PositiveCarrier m hm =>
      (TargetSeifertPairing.rawNormalOffset m hm (-q.1) q.2,
        positiveUnitNormal m hm q.2)) :=
    (continuous_rawNegativeRawPoint m hm).prodMk
      ((positiveUnitNormal_continuous m hm).comp continuous_snd)
  have hneg : Continuous (fun v : E4 => -v) := continuous_neg
  simpa only [rawNegativeD, Function.comp_def] using!
    hneg.comp (hA.comp hpair)

private theorem rawNegativeN_hasDerivAt (m : ℕ) (hm : 0 < m)
    (p : PositiveCarrier m hm) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rawNegativeN m hm (s, p))
      (rawNegativeD m hm (t, p)) t := by
  have hr : HasDerivAt
      (fun s : ℝ => TargetSeifertPairing.rawNormalOffset m hm (-s) p)
      (-positiveUnitNormal m hm p) t := by
    simpa [TargetSeifertPairing.rawNormalOffset] using
      (((hasDerivAt_id t).neg).smul_const
        (positiveUnitNormal m hm p)).const_add (p : Space)
  have hA : HasFDerivAt OrientedSphereChart.ambientMap
      (fderiv ℝ OrientedSphereChart.ambientMap
        (TargetSeifertPairing.rawNormalOffset m hm (-t) p))
      (TargetSeifertPairing.rawNormalOffset m hm (-t) p) :=
    (OrientedSphereChart.ambientMap_contDiff.differentiable (by simp)
      (TargetSeifertPairing.rawNormalOffset m hm (-t) p)).hasFDerivAt
  simpa only [rawNegativeN, rawNegativeD, map_neg, Function.comp_def] using!
    hA.comp_hasDerivAt t hr

private theorem rawNegativeD_zero
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    rawNegativeD m hm (0, (p : PositiveCarrier m hm)) = rawV P p := by
  simp only [rawNegativeD, rawV, TargetSeifertPairing.rawNormalOffset,
    neg_zero, zero_smul, add_zero]

private theorem rawV_continuous
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w) : Continuous (rawV P) := by
  change Continuous (fun p : PositiveCarrier m hm =>
    -fderiv ℝ OrientedSphereChart.ambientMap p.val (positiveUnitNormal m hm p))
  have hA : Continuous (fun q : OrientedSphereChart.R3 × OrientedSphereChart.R3 =>
      fderiv ℝ OrientedSphereChart.ambientMap q.1 q.2) :=
    OrientedSphereChart.ambientMap_contDiff.continuous_fderiv_apply (by simp)
  have hneg : Continuous (fun v : E4 => -v) := continuous_neg
  simpa only [Function.comp_def] using!
    hneg.comp (hA.comp (continuous_subtype_val.prodMk (positiveUnitNormal_continuous m hm)))

/-- The exact physical-carrier time data used for the raw C1 remainder.
The source domain and topology reduce to the original PositiveCarrier.
This statement asserts no smoothness of a later continuous loop parameter. -/
private theorem rawNegative_time_bundle
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w) :
    Continuous (fun q : ℝ × P.SF.core.carrier => rawNegativeN m hm q) ∧
      Continuous (fun q : ℝ × P.SF.core.carrier => rawNegativeD m hm q) ∧
      (∀ (t : ℝ) (p : P.SF.core.carrier),
        HasDerivAt (fun s : ℝ => rawNegativeN m hm (s, p))
          (rawNegativeD m hm (t, p)) t) ∧
      (∀ p : P.SF.core.carrier, rawNegativeD m hm (0, p) = rawV P p) ∧
      Continuous (rawV P) := by
  refine ⟨?_, ?_, ?_, ?_, rawV_continuous P⟩
  · exact continuous_rawNegativeN m hm
  · exact continuous_rawNegativeD m hm
  · intro t p
    exact rawNegativeN_hasDerivAt m hm p t
  · intro p
    exact rawNegativeD_zero P p

private abbrev LoopCircle := AddCircle (1 : ℝ)

/-- A jointly continuous time derivative gives a uniform first-order remainder
on the actual compact loop circle. Only positive time is claimed here. -/
private theorem uniform_time_remainder
    (F D : ℝ × LoopCircle → E4)
    (hD : Continuous D)
    (hderiv : ∀ (t : ℝ) (θ : LoopCircle),
      HasDerivAt (fun r : ℝ => F (r, θ)) (D (t, θ)) t) :
    ∀ η > 0, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∀ θ : LoopCircle,
        ‖F (t, θ) - F (0, θ) - t • D (0, θ)‖ ≤ η * t := by
  intro η hη
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hQ : Continuous
      (fun p : ℝ × LoopCircle => D p - D (0, p.2)) :=
    hD.sub (hD.comp (continuous_const.prodMk continuous_snd))
  have hlocal :
      ∀ θ ∈ (Set.univ : Set LoopCircle),
        ∀ᶠ p : ℝ × LoopCircle in 𝓝 ((0 : ℝ), θ),
          ‖D p - D (0, p.2)‖ < η := by
    intro θ _
    have hc : ContinuousAt
        (fun p : ℝ × LoopCircle => ‖D p - D (0, p.2)‖)
        ((0 : ℝ), θ) :=
      hQ.norm.continuousAt
    have hn : Set.Iio η ∈ 𝓝 (‖D (0, θ) - D (0, θ)‖) := by
      simpa only [sub_self, norm_zero] using
        (Iio_mem_nhds hη : Set.Iio η ∈ 𝓝 (0 : ℝ))
    exact hc.eventually hn
  have hcompact : IsCompact (Set.univ : Set LoopCircle) := isCompact_univ
  have huniform :
      ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
        ∀ θ : LoopCircle, ‖D (r, θ) - D (0, θ)‖ ≤ η := by
    have h := hcompact.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ))
      (P := fun (r : ℝ) (θ : LoopCircle) => ‖D (r, θ) - D (0, θ)‖ < η) hlocal
    refine h.mono ?_
    intro r hr θ
    exact (hr θ (Set.mem_univ θ)).le
  rcases Metric.eventually_nhds_iff.mp huniform with ⟨δ, hδ, hbound⟩
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ θ
  let R : ℝ → E4 :=
    fun r => F (r, θ) - F (0, θ) - r • D (0, θ)
  have hR : ∀ r : ℝ,
      HasDerivAt R (D (r, θ) - D (0, θ)) r := by
    intro r
    simpa only [R, one_smul, Pi.sub_apply, Function.comp_def, id_eq] using!
      ((hderiv r θ).sub_const (F (0, θ))).sub
        ((hasDerivAt_id r).smul_const (D (0, θ)))
  have hRbound : ∀ r ∈ Metric.ball (0 : ℝ) δ,
      ‖D (r, θ) - D (0, θ)‖ ≤ η := by
    intro r hr
    exact hbound (Metric.mem_ball.mp hr) θ
  have hzero : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    simpa only [Metric.mem_ball, dist_self] using hδ
  have htball : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htδ
  have hmv :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (f' := fun r : ℝ => D (r, θ) - D (0, θ))
      (s := Metric.ball (0 : ℝ) δ) (x := (0 : ℝ)) (y := t)
      (fun r _ => (hR r).hasDerivWithinAt)
      hRbound (convex_ball _ _) hzero htball
  simpa [R, abs_of_pos ht] using hmv

/-- A continuous real function which never vanishes on the actual loop circle
has one constant strict sign. -/
private theorem continuous_nonzero_sign
    (f : LoopCircle → ℝ)
    (hf : Continuous f)
    (hnz : ∀ θ : LoopCircle, f θ ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ θ : LoopCircle, 0 < σ * f θ := by
  rcases lt_or_gt_of_ne (hnz (0 : LoopCircle)) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro θ
    have hθneg : f θ < 0 := by
      by_contra hθ
      have hz : (0 : ℝ) ∈ Set.range f :=
        intermediate_value_univ (0 : LoopCircle) θ hf
          ⟨hneg.le, le_of_not_gt hθ⟩
      rcases hz with ⟨ψ, hψ⟩
      exact hnz ψ hψ
    simpa only [neg_one_mul] using neg_pos.mpr hθneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro θ
    have hθpos : 0 < f θ := by
      by_contra hθ
      have hz : (0 : ℝ) ∈ Set.range f :=
        intermediate_value_univ θ (0 : LoopCircle) hf
          ⟨le_of_not_gt hθ, hpos.le⟩
      rcases hz with ⟨ψ, hψ⟩
      exact hnz ψ hψ
    simpa only [one_mul] using hθpos


private theorem normalized_norm_eq_one (w : E4) (hw : w ≠ 0) :
    ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
  exact norm_smul_inv_norm hw

private theorem normalized_eq_self_of_norm_eq_one (w : E4) (hw : ‖w‖ = 1) :
    (‖w‖⁻¹ : ℝ) • w = w := by
  simp [hw]

private theorem normalized_self_error (w : E4) (hw : w ≠ 0) :
    ‖(‖w‖⁻¹ : ℝ) • w - w‖ = |1 - ‖w‖| := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  calc
    ‖(‖w‖⁻¹ : ℝ) • w - w‖ = ‖((‖w‖⁻¹ : ℝ) - 1) • w‖ := by
      rw [sub_smul, one_smul]
    _ = |‖w‖⁻¹ - 1| * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = |(‖w‖⁻¹ - 1) * ‖w‖| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg w)]
    _ = |1 - ‖w‖| := by
      rw [sub_mul, inv_mul_cancel₀ hnorm, one_mul]

private theorem normalize_sub_bound_of_unit (w b : E4) (hb : ‖b‖ = 1)
    (hw : w ≠ 0) :
    ‖(‖w‖⁻¹ : ℝ) • w - b‖ ≤ 2 * ‖w - b‖ := by
  have hnorm : |1 - ‖w‖| ≤ ‖w - b‖ := by
    calc
      |1 - ‖w‖| = |‖w‖ - ‖b‖| := by rw [hb, abs_sub_comm]
      _ ≤ ‖w - b‖ := abs_norm_sub_norm_le w b
  calc
    ‖(‖w‖⁻¹ : ℝ) • w - b‖ =
        ‖((‖w‖⁻¹ : ℝ) • w - w) + (w - b)‖ := by congr 1; abel
    _ ≤ ‖(‖w‖⁻¹ : ℝ) • w - w‖ + ‖w - b‖ := norm_add_le _ _
    _ = |1 - ‖w‖| + ‖w - b‖ := by rw [normalized_self_error w hw]
    _ ≤ ‖w - b‖ + ‖w - b‖ := add_le_add hnorm le_rfl
    _ = 2 * ‖w - b‖ := by ring

private theorem ne_zero_of_norm_sub_lt_one (w b : E4) (hb : ‖b‖ = 1)
    (h : ‖w - b‖ < 1) : w ≠ 0 := by
  intro hw
  have hbad : (1 : ℝ) < 1 := by simpa [hw, hb] using h
  exact (lt_irrefl (1 : ℝ)) hbad

private theorem normalized_small_perturbation (w b : E4) (L t : ℝ)
    (hb : ‖b‖ = 1) (hL : 0 < L)
    (hclose : ‖w - b‖ ≤ L * t) (hsmall : t < 1 / (2 * L)) :
    w ≠ 0 ∧ ‖(‖w‖⁻¹ : ℝ) • w - b‖ ≤ 2 * L * t := by
  have hsmall' : t * (2 * L) < 1 :=
    (lt_div_iff₀ (show (0 : ℝ) < 2 * L by positivity)).mp hsmall
  have hclose' : ‖w - b‖ < 1 := by nlinarith [hclose, hsmall']
  have hw : w ≠ 0 := ne_zero_of_norm_sub_lt_one w b hb hclose'
  refine ⟨hw, (normalize_sub_bound_of_unit w b hb hw).trans ?_⟩
  nlinarith [hclose]

private theorem unit_chord_norm_sq (x y : E4) (s : unitInterval)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(1 - (s : ℝ)) • x + (s : ℝ) • y‖ ^ 2 =
      1 - (s : ℝ) * (1 - (s : ℝ)) * ‖x - y‖ ^ 2 := by
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property.1
  have h1s : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg h1s, abs_of_nonneg hs0, real_inner_smul_left,
    real_inner_smul_right, norm_sub_sq_real, hx, hy]
  ring

private theorem unit_chord_norm_le_one (x y : E4) (s : unitInterval)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(1 - (s : ℝ)) • x + (s : ℝ) • y‖ ≤ 1 := by
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property.1
  have h1s : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  calc
    ‖(1 - (s : ℝ)) • x + (s : ℝ) • y‖ ≤
        ‖(1 - (s : ℝ)) • x‖ + ‖(s : ℝ) • y‖ := norm_add_le _ _
    _ = 1 := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1s,
        abs_of_nonneg hs0, hx, hy]
      ring

private theorem normalized_unit_chord_quadratic_error (x y : E4) (s : unitInterval)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : (1 - (s : ℝ)) • x + (s : ℝ) • y ≠ 0) :
    ‖(‖(1 - (s : ℝ)) • x + (s : ℝ) • y‖⁻¹ : ℝ) •
        ((1 - (s : ℝ)) • x + (s : ℝ) • y) -
        ((1 - (s : ℝ)) • x + (s : ℝ) • y)‖ ≤ ‖x - y‖ ^ 2 := by
  let U : E4 := (1 - (s : ℝ)) • x + (s : ℝ) • y
  have hUle : ‖U‖ ≤ 1 := unit_chord_norm_le_one x y s hx hy
  have hUsq : ‖U‖ ^ 2 =
      1 - (s : ℝ) * (1 - (s : ℝ)) * ‖x - y‖ ^ 2 :=
    unit_chord_norm_sq x y s hx hy
  have hUsq_le : ‖U‖ ^ 2 ≤ ‖U‖ := by
    nlinarith [mul_nonneg (norm_nonneg U) (sub_nonneg.mpr hUle)]
  have hfac : (s : ℝ) * (1 - (s : ℝ)) ≤ 1 := by
    nlinarith [sq_nonneg ((s : ℝ) - (1 / 2 : ℝ))]
  change ‖(‖U‖⁻¹ : ℝ) • U - U‖ ≤ ‖x - y‖ ^ 2
  calc
    ‖(‖U‖⁻¹ : ℝ) • U - U‖ = |1 - ‖U‖| := normalized_self_error U hu
    _ = 1 - ‖U‖ := abs_of_nonneg (sub_nonneg.mpr hUle)
    _ ≤ 1 - ‖U‖ ^ 2 := sub_le_sub_left hUsq_le 1
    _ = (s : ℝ) * (1 - (s : ℝ)) * ‖x - y‖ ^ 2 := by linarith [hUsq]
    _ ≤ 1 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    _ = ‖x - y‖ ^ 2 := one_mul _

private theorem continuous_normalized_nonzero
    {X : Type*} [TopologicalSpace X] {f : X → E4}
    (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) :
    Continuous (fun x => (‖f x‖⁻¹ : ℝ) • f x) := by
  exact (hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hf0 x))).smul hf

open KnotHolonomy.Unknotting.SphereChart (E4)

private abbrev CollisionCircle := AddCircle (1 : ℝ)
private abbrev CollisionCylinder := unitInterval × CollisionCircle

private def collisionChord (F0 F1 : ℝ × CollisionCircle → E4)
    (t : ℝ) (y : CollisionCylinder) : E4 :=
  (1 - (y.1 : ℝ)) • F0 (t, y.2) + (y.1 : ℝ) • F1 (t, y.2)

private def collisionNormalize (F0 F1 : ℝ × CollisionCircle → E4)
    (t : ℝ) (y : CollisionCylinder) : E4 :=
  ‖collisionChord F0 F1 t y‖⁻¹ • collisionChord F0 F1 t y

/-- The exact geometric conclusion; the maps are the literal chord and its normalization. -/
private def CollisionAnnulusAt {X : Type*} (p : X → E4)
    (F0 F1 : ℝ × CollisionCircle → E4) (t : ℝ) : Prop :=
  Continuous (collisionNormalize F0 F1 t) ∧
  (∀ y, collisionChord F0 F1 t y ≠ 0) ∧
  (∀ θ,
    collisionNormalize F0 F1 t (0, θ) = F0 (t, θ) ∧
    collisionNormalize F0 F1 t (1, θ) = F1 (t, θ)) ∧
  (∀ y, ‖collisionNormalize F0 F1 t y‖ = 1) ∧
  (∀ y, collisionNormalize F0 F1 t y ≠
    Task0304BallHalfSpaceCoordinates.north) ∧
  Disjoint (Set.range (collisionNormalize F0 F1 t)) (Set.range p)

/-- A real-valued continuous linear functional is controlled by any opnorm bound. -/
private theorem collision_abs_apply_le (a : E4 →L[ℝ] ℝ) (w : E4)
    {A : ℝ} (ha : ‖a‖ ≤ A) : |a w| ≤ A * ‖w‖ := by
  calc
    |a w| = ‖a w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖a‖ * ‖w‖ := a.le_opNorm w
    _ ≤ A * ‖w‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)

/-- Quantitative core after compactness has supplied literal uniform constants. -/
private theorem collision_bounded_core
    {X : Type*} (p : X → E4) (b : CollisionCircle → E4)
    (α : CollisionCircle → (E4 →L[ℝ] ℝ))
    (v0 v1 : CollisionCircle → E4)
    (F0 F1 : ℝ × CollisionCircle → E4)
    (hF0 : Continuous F0) (hF1 : Continuous F1)
    (hbunit : ∀ θ, ‖b θ‖ = 1)
    (hF0unit : ∀ t θ, ‖F0 (t, θ)‖ = 1)
    (hF1unit : ∀ t θ, ‖F1 (t, θ)‖ = 1)
    (hrem0 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t, 0 < t → t < r → ∀ θ,
        ‖F0 (t, θ) - b θ - t • v0 θ‖ ≤ η * t)
    (hrem1 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t, 0 < t → t < r → ∀ θ,
        ‖F1 (t, θ) - b θ - t • v1 θ‖ ≤ η * t)
    (hsecant : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ θ x, ‖p x - b θ‖ < d →
        |α θ (p x - b θ)| ≤ η * ‖p x - b θ‖)
    (β A M N : ℝ)
    (hβ : 0 < β) (hA : 1 ≤ A) (hM : 1 ≤ M) (hN : 0 < N)
    (hβ0 : ∀ θ, β ≤ α θ (v0 θ))
    (hβ1 : ∀ θ, β ≤ α θ (v1 θ))
    (hαA : ∀ θ, ‖α θ‖ ≤ A)
    (hv0M : ∀ θ, ‖v0 θ‖ ≤ M)
    (hv1M : ∀ θ, ‖v1 θ‖ ≤ M)
    (hbN : ∀ θ, N ≤ ‖b θ - Task0304BallHalfSpaceCoordinates.north‖) :
    ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
      ∀ t, 0 < t → t < δ → CollisionAnnulusAt p F0 F1 t := by
  let K : ℝ := M + 1
  let B : ℝ := 4 * K ^ 2
  have hK : 0 < K := by dsimp [K]; linarith
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hApos : 0 < A := by linarith
  let η : ℝ := min 1 (β / (8 * A))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηA : A * η ≤ β / 8 := by
    have hh : η * (8 * A) ≤ β :=
      (le_div_iff₀ (by positivity : 0 < 8 * A)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨r0, hr0, hres0⟩ := hrem0 η hη
  obtain ⟨r1, hr1, hres1⟩ := hrem1 η hη
  obtain ⟨d, hd, hsec⟩ := hsecant (β / (8 * K)) (by positivity)
  intro R hR
  let δ : ℝ := min R (min r0 (min r1 (min (1 / K)
    (min (d / (2 * K)) (min (N / (2 * K)) (β / (8 * A * B)))))))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hR (lt_min hr0 (lt_min hr1 (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hδbounds :
      δ ≤ R ∧ δ ≤ r0 ∧ δ ≤ r1 ∧ δ ≤ 1 / K ∧
      δ ≤ d / (2 * K) ∧ δ ≤ N / (2 * K) ∧ δ ≤ β / (8 * A * B) := by
    have hh : δ ≤ min R (min r0 (min r1 (min (1 / K)
      (min (d / (2 * K)) (min (N / (2 * K)) (β / (8 * A * B))))))) :=
      le_rfl
    simpa only [le_min_iff] using hh
  refine ⟨δ, hδ, hδbounds.1, ?_⟩
  intro t ht htδ
  have hβtpos : 0 < β * t := mul_pos hβ ht
  have ht0 : t < r0 := htδ.trans_le hδbounds.2.1
  have ht1 : t < r1 := htδ.trans_le hδbounds.2.2.1
  have htK : K * t < 1 := by
    have hh := (lt_div_iff₀ hK).mp (htδ.trans_le hδbounds.2.2.2.1)
    nlinarith
  have htD : 2 * K * t < d := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp
      (htδ.trans_le hδbounds.2.2.2.2.1)
    nlinarith
  have htN : 2 * K * t < N := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp
      (htδ.trans_le hδbounds.2.2.2.2.2.1)
    nlinarith
  have htB : A * (B * t ^ 2) ≤ β * t / 8 := by
    have hh : t * (8 * A * B) < β :=
      (lt_div_iff₀ (by positivity : 0 < 8 * A * B)).mp
        (htδ.trans_le hδbounds.2.2.2.2.2.2)
    have hh' := mul_le_mul_of_nonneg_right hh.le ht.le
    nlinarith
  have hηt : A * (η * t) ≤ β * t / 8 := by
    have hh := mul_le_mul_of_nonneg_right hηA ht.le
    nlinarith
  have hres0t : ∀ θ, ‖F0 (t, θ) - b θ - t • v0 θ‖ ≤ η * t :=
    hres0 t ht ht0
  have hres1t : ∀ θ, ‖F1 (t, θ) - b θ - t • v1 θ‖ ≤ η * t :=
    hres1 t ht ht1
  have hdist0 : ∀ θ, ‖F0 (t, θ) - b θ‖ ≤ K * t := by
    intro θ
    calc
      ‖F0 (t, θ) - b θ‖ =
          ‖(F0 (t, θ) - b θ - t • v0 θ) + t • v0 θ‖ := by
            congr 1 <;> abel
      _ ≤ ‖F0 (t, θ) - b θ - t • v0 θ‖ + ‖t • v0 θ‖ := norm_add_le _ _
      _ ≤ η * t + t * M := by
        refine add_le_add (hres0t θ) ?_
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
          (mul_le_mul_of_nonneg_left (hv0M θ) ht.le)
      _ ≤ K * t := by
        have hh := mul_le_mul_of_nonneg_right hη1 ht.le
        dsimp [K]
        nlinarith
  have hdist1 : ∀ θ, ‖F1 (t, θ) - b θ‖ ≤ K * t := by
    intro θ
    calc
      ‖F1 (t, θ) - b θ‖ =
          ‖(F1 (t, θ) - b θ - t • v1 θ) + t • v1 θ‖ := by
            congr 1 <;> abel
      _ ≤ ‖F1 (t, θ) - b θ - t • v1 θ‖ + ‖t • v1 θ‖ := norm_add_le _ _
      _ ≤ η * t + t * M := by
        refine add_le_add (hres1t θ) ?_
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
          (mul_le_mul_of_nonneg_left (hv1M θ) ht.le)
      _ ≤ K * t := by
        have hh := mul_le_mul_of_nonneg_right hη1 ht.le
        dsimp [K]
        nlinarith
  have hchordDist : ∀ y, ‖collisionChord F0 F1 t y - b y.2‖ ≤ K * t := by
    intro y
    have hs0 : 0 ≤ (y.1 : ℝ) := y.1.property.1
    have hs1 : (y.1 : ℝ) ≤ 1 := y.1.property.2
    have hq : collisionChord F0 F1 t y - b y.2 =
        (1 - (y.1 : ℝ)) • (F0 (t, y.2) - b y.2) +
        (y.1 : ℝ) • (F1 (t, y.2) - b y.2) := by
      dsimp [collisionChord]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hq]
    calc
      _ ≤ ‖(1 - (y.1 : ℝ)) • (F0 (t, y.2) - b y.2)‖ +
          ‖(y.1 : ℝ) • (F1 (t, y.2) - b y.2)‖ := norm_add_le _ _
      _ = (1 - (y.1 : ℝ)) * ‖F0 (t, y.2) - b y.2‖ +
          (y.1 : ℝ) * ‖F1 (t, y.2) - b y.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
      _ ≤ (1 - (y.1 : ℝ)) * (K * t) + (y.1 : ℝ) * (K * t) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hdist0 y.2) (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left (hdist1 y.2) hs0)
      _ = K * t := by ring
  have hchordNe : ∀ y, collisionChord F0 F1 t y ≠ 0 := by
    intro y
    exact ne_zero_of_norm_sub_lt_one _ _ (hbunit y.2)
      ((hchordDist y).trans_lt htK)
  have hnormalizeDist : ∀ y, ‖collisionNormalize F0 F1 t y - b y.2‖ ≤ 2 * K * t := by
    intro y
    calc
      ‖collisionNormalize F0 F1 t y - b y.2‖ ≤
          2 * ‖collisionChord F0 F1 t y - b y.2‖ := by
        exact normalize_sub_bound_of_unit _ _ (hbunit y.2) (hchordNe y)
      _ ≤ 2 * (K * t) := mul_le_mul_of_nonneg_left (hchordDist y) (by norm_num)
      _ = 2 * K * t := by ring
  have hendpointGap : ∀ θ, ‖F0 (t, θ) - F1 (t, θ)‖ ≤ 2 * K * t := by
    intro θ
    calc
      ‖F0 (t, θ) - F1 (t, θ)‖ =
          ‖(F0 (t, θ) - b θ) + (b θ - F1 (t, θ))‖ := by
            congr 1 <;> abel
      _ ≤ ‖F0 (t, θ) - b θ‖ + ‖b θ - F1 (t, θ)‖ := norm_add_le _ _
      _ = ‖F0 (t, θ) - b θ‖ + ‖F1 (t, θ) - b θ‖ := by rw [norm_sub_rev (b θ)]
      _ ≤ K * t + K * t := add_le_add (hdist0 θ) (hdist1 θ)
      _ = 2 * K * t := by ring
  have hnormalizationError :
      ∀ y, ‖collisionNormalize F0 F1 t y - collisionChord F0 F1 t y‖ ≤ B * t ^ 2 := by
    intro y
    calc
      _ ≤ ‖F0 (t, y.2) - F1 (t, y.2)‖ ^ 2 := by
        exact normalized_unit_chord_quadratic_error
          (F0 (t, y.2)) (F1 (t, y.2)) y.1
          (hF0unit t y.2) (hF1unit t y.2) (hchordNe y)
      _ ≤ (2 * K * t) ^ 2 := by
        simpa only [pow_two] using
          (mul_le_mul (hendpointGap y.2) (hendpointGap y.2)
            (norm_nonneg (F0 (t, y.2) - F1 (t, y.2)))
            (by positivity : 0 ≤ 2 * K * t))
      _ = B * t ^ 2 := by dsimp [B]; ring
  have hαF0 : ∀ θ, β * t - A * (η * t) ≤ α θ (F0 (t, θ) - b θ) := by
    intro θ
    have habs : |α θ (F0 (t, θ) - b θ - t • v0 θ)| ≤ A * (η * t) :=
      (collision_abs_apply_le _ _ (hαA θ)).trans
        (mul_le_mul_of_nonneg_left (hres0t θ) hApos.le)
    have hlow := (abs_le.mp habs).1
    have heq : α θ (F0 (t, θ) - b θ - t • v0 θ) =
        α θ (F0 (t, θ) - b θ) - t * α θ (v0 θ) := by
      simp only [map_sub, map_smul, smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left (hβ0 θ) ht.le
    rw [heq] at hlow
    nlinarith
  have hαF1 : ∀ θ, β * t - A * (η * t) ≤ α θ (F1 (t, θ) - b θ) := by
    intro θ
    have habs : |α θ (F1 (t, θ) - b θ - t • v1 θ)| ≤ A * (η * t) :=
      (collision_abs_apply_le _ _ (hαA θ)).trans
        (mul_le_mul_of_nonneg_left (hres1t θ) hApos.le)
    have hlow := (abs_le.mp habs).1
    have heq : α θ (F1 (t, θ) - b θ - t • v1 θ) =
        α θ (F1 (t, θ) - b θ) - t * α θ (v1 θ) := by
      simp only [map_sub, map_smul, smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left (hβ1 θ) ht.le
    rw [heq] at hlow
    nlinarith
  have hαChord : ∀ y, β * t - A * (η * t) ≤ α y.2 (collisionChord F0 F1 t y - b y.2) := by
    intro y
    have hs0 : 0 ≤ (y.1 : ℝ) := y.1.property.1
    have hs1 : (y.1 : ℝ) ≤ 1 := y.1.property.2
    have heq : α y.2 (collisionChord F0 F1 t y - b y.2) =
        (1 - (y.1 : ℝ)) * α y.2 (F0 (t, y.2) - b y.2) +
        (y.1 : ℝ) * α y.2 (F1 (t, y.2) - b y.2) := by
      have hv : collisionChord F0 F1 t y - b y.2 =
          (1 - (y.1 : ℝ)) • (F0 (t, y.2) - b y.2) +
          (y.1 : ℝ) • (F1 (t, y.2) - b y.2) := by
        dsimp [collisionChord]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [hv]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [heq]
    calc
      β * t - A * (η * t) =
          (1 - (y.1 : ℝ)) * (β * t - A * (η * t)) +
          (y.1 : ℝ) * (β * t - A * (η * t)) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (hαF0 y.2) (sub_nonneg.mpr hs1))
        (mul_le_mul_of_nonneg_left (hαF1 y.2) hs0)
  have hαNormalized : ∀ y, β * t / 2 ≤ α y.2 (collisionNormalize F0 F1 t y - b y.2) := by
    intro y
    have habs :
        |α y.2 (collisionNormalize F0 F1 t y - collisionChord F0 F1 t y)| ≤
          A * (B * t ^ 2) :=
      (collision_abs_apply_le _ _ (hαA y.2)).trans
        (mul_le_mul_of_nonneg_left (hnormalizationError y) hApos.le)
    have hlow := (abs_le.mp habs).1
    have heq :
        α y.2 (collisionNormalize F0 F1 t y - b y.2) =
        α y.2 (collisionChord F0 F1 t y - b y.2) +
        α y.2 (collisionNormalize F0 F1 t y - collisionChord F0 F1 t y) := by
      rw [← map_add]
      congr 1 <;> abel
    rw [heq]
    have hh := hαChord y
    nlinarith
  unfold CollisionAnnulusAt
  refine ⟨?_, hchordNe, ?_, ?_, ?_, ?_⟩
  · have hs : Continuous (fun y : CollisionCylinder => (y.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h0 : Continuous (fun y : CollisionCylinder => F0 (t, y.2)) :=
      hF0.comp (continuous_const.prodMk continuous_snd)
    have h1 : Continuous (fun y : CollisionCylinder => F1 (t, y.2)) :=
      hF1.comp (continuous_const.prodMk continuous_snd)
    have hU : Continuous (collisionChord F0 F1 t) :=
      ((continuous_const.sub hs).smul h0).add (hs.smul h1)
    exact (hU.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (hchordNe y))).smul hU
  · intro θ
    constructor
    · simp [collisionNormalize, collisionChord, hF0unit t θ]
    · simp [collisionNormalize, collisionChord, hF1unit t θ]
  · intro y
    exact normalized_norm_eq_one _ (hchordNe y)
  · intro y hy
    have hfar := hbN y.2
    have hclose := hnormalizeDist y
    rw [hy] at hclose
    rw [norm_sub_rev Task0304BallHalfSpaceCoordinates.north] at hclose
    linarith
  · apply Set.disjoint_left.mpr
    intro q hqA hqp
    rcases hqA with ⟨y, rfl⟩
    rcases hqp with ⟨x, hx⟩
    have hnear : ‖p x - b y.2‖ < d := by
      rw [hx]
      exact (hnormalizeDist y).trans_lt htD
    have hupper := hsec y.2 x hnear
    rw [hx] at hupper
    have hupper' :
        |α y.2 (collisionNormalize F0 F1 t y - b y.2)| ≤ β * t / 4 := by
      calc
        _ ≤ (β / (8 * K)) * ‖collisionNormalize F0 F1 t y - b y.2‖ := hupper
        _ ≤ (β / (8 * K)) * (2 * K * t) :=
          mul_le_mul_of_nonneg_left (hnormalizeDist y) (by positivity)
        _ = β * t / 4 := by field_simp [ne_of_gt hK] <;> ring
    have hlow := (hαNormalized y).trans
      (le_abs_self (α y.2 (collisionNormalize F0 F1 t y - b y.2)))
    have hβt : 0 < β * t := mul_pos hβ ht
    linarith

/--
The compact-loop supplier for the quantitative core. No radial derivative of the
normalized two-parameter map is assumed: only literal endpoint residuals and the
actual all-carrier secant estimate occur in the hypotheses.
-/
private theorem collision_normalized_annulus
    {X : Type*} (p : X → E4) (z : CollisionCircle → X)
    (α : CollisionCircle → (E4 →L[ℝ] ℝ))
    (v0 v1 : CollisionCircle → E4)
    (F0 F1 : ℝ × CollisionCircle → E4)
    (hb : Continuous (fun θ => p (z θ)))
    (hα : Continuous α) (hv0 : Continuous v0) (hv1 : Continuous v1)
    (hF0 : Continuous F0) (hF1 : Continuous F1)
    (hbunit : ∀ θ, ‖p (z θ)‖ = 1)
    (hbnorth : ∀ θ, p (z θ) ≠ Task0304BallHalfSpaceCoordinates.north)
    (hαv0 : ∀ θ, 0 < α θ (v0 θ))
    (hαv1 : ∀ θ, 0 < α θ (v1 θ))
    (hF00 : ∀ θ, F0 (0, θ) = p (z θ))
    (hF10 : ∀ θ, F1 (0, θ) = p (z θ))
    (hF0unit : ∀ t θ, ‖F0 (t, θ)‖ = 1)
    (hF1unit : ∀ t θ, ‖F1 (t, θ)‖ = 1)
    (hrem0 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t, 0 < t → t < r → ∀ θ,
        ‖F0 (t, θ) - p (z θ) - t • v0 θ‖ ≤ η * t)
    (hrem1 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t, 0 < t → t < r → ∀ θ,
        ‖F1 (t, θ) - p (z θ) - t • v1 θ‖ ≤ η * t)
    (hsecant : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ θ x, ‖p x - p (z θ)‖ < d →
        |α θ (p x - p (z θ))| ≤ η * ‖p x - p (z θ)‖) :
    ∀ R : ℝ, 0 < R → ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
      ∀ t, 0 < t → t < δ → CollisionAnnulusAt p F0 F1 t := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let b : CollisionCircle → E4 := fun θ => p (z θ)
  have hC : IsCompact (Set.univ : Set CollisionCircle) := isCompact_univ
  have hmin :
      Continuous (fun θ => min (α θ (v0 θ)) (α θ (v1 θ))) :=
    (hα.clm_apply hv0).min (hα.clm_apply hv1)
  obtain ⟨β, hβ, hβall⟩ :=
    hC.exists_forall_le' hmin.continuousOn (a := (0 : ℝ))
      (by intro θ _; exact lt_min (hαv0 θ) (hαv1 θ))
  have hβ0 : ∀ θ, β ≤ α θ (v0 θ) := by
    intro θ
    exact (le_min_iff.mp (hβall θ (Set.mem_univ θ))).1
  have hβ1 : ∀ θ, β ≤ α θ (v1 θ) := by
    intro θ
    exact (le_min_iff.mp (hβall θ (Set.mem_univ θ))).2
  obtain ⟨a, ha⟩ := hC.exists_bound_of_continuousOn hα.continuousOn
  let A : ℝ := max 1 a
  have hA : 1 ≤ A := le_max_left _ _
  have hαA : ∀ θ, ‖α θ‖ ≤ A := by
    intro θ
    exact (ha θ (Set.mem_univ θ)).trans (le_max_right _ _)
  obtain ⟨m0, hm0⟩ := hC.exists_bound_of_continuousOn hv0.continuousOn
  obtain ⟨m1, hm1⟩ := hC.exists_bound_of_continuousOn hv1.continuousOn
  let M : ℝ := max 1 (max m0 m1)
  have hM : 1 ≤ M := le_max_left _ _
  have hv0M : ∀ θ, ‖v0 θ‖ ≤ M := by
    intro θ
    exact (hm0 θ (Set.mem_univ θ)).trans
      ((le_max_left m0 m1).trans (le_max_right 1 (max m0 m1)))
  have hv1M : ∀ θ, ‖v1 θ‖ ≤ M := by
    intro θ
    exact (hm1 θ (Set.mem_univ θ)).trans
      ((le_max_right m0 m1).trans (le_max_right 1 (max m0 m1)))
  have hdist : Continuous
      (fun θ => ‖b θ - Task0304BallHalfSpaceCoordinates.north‖) :=
    (hb.sub continuous_const).norm
  obtain ⟨N, hN, hNall⟩ :=
    hC.exists_forall_le' hdist.continuousOn (a := (0 : ℝ))
      (by
        intro θ _
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hbnorth θ)))
  have hbN : ∀ θ, N ≤ ‖b θ - Task0304BallHalfSpaceCoordinates.north‖ := by
    intro θ
    exact hNall θ (Set.mem_univ θ)
  -- The zero-time identities are retained as original model inputs. The
  -- small-positive-time estimate follows directly from the residual contracts.
  clear hF00 hF10
  exact collision_bounded_core p b α v0 v1 F0 F1 hF0 hF1 hbunit
    hF0unit hF1unit hrem0 hrem1 hsecant β A M N hβ hA hM hN
    hβ0 hβ1 hαA hv0M hv1M hbN

/-- Reuse the pinned literal H quadratic estimate; no derivative of Wvec is used. -/
private theorem normalized_signed_remainder
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (p v : X → E4) (hp : ∀ x, ‖p x‖ ≤ 1) (hv : Continuous v)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, 0 < t → t < r → ∀ x : X,
        ‖(Real.sqrt (1 + (σ * t) ^ 2 * ‖v x‖ ^ 2))⁻¹ •
            (p x + (σ * t) • v x) - p x - t • (σ • v x)‖ ≤ η * t := by
  obtain ⟨M0, hM0⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).exists_bound_of_continuousOn
      hv.continuousOn
  let M : ℝ := max 1 M0
  have hM : 1 ≤ M := le_max_left _ _
  have hMv : ∀ x : X, ‖v x‖ ≤ M := by
    intro x
    exact (hM0 x (Set.mem_univ x)).trans (le_max_right _ _)
  let C : ℝ := M ^ 2 * (1 + M)
  have hC : 0 < C := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    dsimp only [C]
    positivity
  have hσabs : |σ| = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  intro η hη
  refine ⟨min 1 (η / C), lt_min zero_lt_one (div_pos hη hC), ?_⟩
  intro t ht htr x
  have ht1 : t ≤ 1 := (lt_of_lt_of_le htr (min_le_left _ _)).le
  have htη : t * C < η :=
    (lt_div_iff₀ hC).mp (lt_of_lt_of_le htr (min_le_right _ _))
  have htime : |σ * t| ≤ 1 := by
    rw [abs_mul, hσabs, one_mul, abs_of_pos ht]
    exact ht1
  have htime2 : (σ * t) ^ 2 = t ^ 2 := by
    rcases hσ with rfl | rfl <;> ring
  have hlin : t • (σ • v x) = (σ * t) • v x := by
    simp only [smul_smul, mul_comm]
  have hbound := normalized_remainder_bound (p x) (v x) M (σ * t)
    (hp x) hM (hMv x) htime
  rw [htime2] at hbound
  rw [hlin, htime2]
  refine hbound.trans ?_
  change C * t ^ 2 ≤ η * t
  have hmul := mul_le_mul_of_nonneg_right htη.le ht.le
  nlinarith

/-- Literal actual physical endpoint, used without choosing another family. -/
private theorem rf_physical_map_defeq
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    P.iF p = OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val := rfl

/-- The raw ONE family is selected first. Later north and property-level Gauss
helpers must consume exactly this returned tuple; no other existential tuple is identified. -/
theorem ball_safe_packet_actual_original_rf_negative_annulus :
  ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w),
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Function.Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,E4) P.iSigma p)) ∧
        ∃ (nu : P.Sigma → E4) (J : P.Sigma → (E4 →L[ℝ] E4))
          (PsiReg : C(ULift.{u} {x : E4 // x ∉ P.K}, Circle)),
          Continuous J ∧
          ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ nu ∧
          (∀ p : P.Sigma,
            nu p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nu p‖ = 1) ∧
          (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 →
            ⟪P.iSigma p,nu p⟫_ℝ < 0) ∧
          ∃ hClosedK : IsClosed P.K,
            let O : TopologicalSpace.Opens E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
            ContMDiff 𝓘(ℝ,E4) (𝓡 1) ∞
              (fun x : O => PsiReg (ULift.up x)) ∧
            (∀ x : O,
              1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
            let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
              PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
            let W : Type u := ULift.{u} ↥S
            let incl : W → E4 := fun z => z.down.val
            ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
              letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
              ∃ hMW : IsManifold (𝓡∂ 3) ∞ W,
                letI : IsManifold (𝓡∂ 3) ∞ W := hMW
                ∃ (C0 : Set W) (hC0 : IsClopen C0),
                  let W0 : Type u := ↥C0
                  let incl0 : W0 → E4 := fun z => incl z.val
                  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                  ∃ hM0 : IsManifold (𝓡∂ 3) ∞ W0,
                    letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                    CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                    Topology.IsEmbedding incl0 ∧ (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                    ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0 ∧
                    (∀ z : W0, Function.Injective
                      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z)) ∧
                    ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                      {z : W0 | incl0 z ∈ P.K} ∧
                    ∃ bC : P.Sigma ≃ₜ
                        ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                      (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                      ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                    ∃ alpha0 : W0 → (E4 →L[ℝ] ℝ),
                      Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                      (∀ z : W0, (alpha0 z).comp
                        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0) ∧
                      (∀ p : P.Sigma, alpha0 (bC p).val (nu p) = 0) ∧
                      (∀ p : P.Sigma, 0 < alpha0 (bC p).val (J p (nu p))) ∧
                      (∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF) ∧
                      let n : W0 → E4 := fun z =>
                        (InnerProductSpace.toDual ℝ E4).symm (alpha0 z)
                      let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
                      let V : W0 → E4 := fun z => n z - a z • incl0 z
                      let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
                      let Wvec : W0 → E4 := fun z => kappa z • V z
                      let H : ℝ × W0 → E4 := fun q =>
                        (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
                          (incl0 q.2 + q.1 • Wvec q.2)
                      Continuous Wvec ∧ Continuous H ∧
                      (∀ z : W0, 0 < kappa z) ∧
                      (∀ z : W0, 0 < alpha0 z (Wvec z)) ∧
                      (∀ z : W0, H (0,z) = incl0 z) ∧
                      (∀ (t : ℝ) (z : W0), |t| ≤ 1 → ‖H (t,z)‖ ≤ 1) ∧
                      (∀ (t : ℝ) (z : W0), ‖incl0 z‖ = 1 → ‖H (t,z)‖ = 1) ∧
                      (∀ (t : ℝ) (z : W0), |t| ≤ 1 →
                        ‖incl0 z‖ < 1 → ‖H (t,z)‖ < 1) ∧
                      (∀ z : W0, HasDerivAt (fun t : ℝ => H (t,z)) (Wvec z) 0) ∧
                      ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
                        (∀ t : ℝ, 0 < |t| → |t| < eps →
                          Disjoint (Set.range (fun z : W0 => H (t,z)))
                            (Set.range incl0)) ∧
                        (∀ p : ↥P.RF,
                          HasDerivAt
                            (fun t : ℝ => OrientedSphereChart.ambientMap
                              (TargetSeifertPairing.rawNormalOffset m hm (-t) p.val))
                            (rawV P p.val) 0 ∧
                          alpha0 (bC (P.jF (ULift.up p))).val (rawV P p.val) ≠ 0) ∧
                        (∀ (p0 : ↥P.RF) (γ : Path p0 p0) (R : ℝ), 0 < R →
                          let g : C(AddCircle (1 : ℝ), ↥P.RF) :=
                            KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.closedLoopMap γ
                          let zγ : AddCircle (1 : ℝ) → W0 := fun θ =>
                            (bC (P.jF (ULift.up (g θ)))).val
                          let N : ℝ × AddCircle (1 : ℝ) → E4 := fun q =>
                            OrientedSphereChart.ambientMap
                              (TargetSeifertPairing.rawNormalOffset m hm (-q.1) (g q.2).val)
                          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
                            (∀ θ : AddCircle (1 : ℝ),
                              0 < σ * alpha0 (zγ θ) (rawV P (g θ).val)) ∧
                            ∃ δ : ℝ, 0 < δ ∧ δ ≤ eps ∧
                              δ ≤ R ∧
                              ∀ t : ℝ, 0 < t → t < δ →
                                let U : unitInterval × AddCircle (1 : ℝ) → E4 := fun q =>
                                  (1 - (q.1 : ℝ)) • H (σ * t, zγ q.2) +
                                    (q.1 : ℝ) • N (t, q.2)
                                let A : unitInterval × AddCircle (1 : ℝ) → E4 := fun q =>
                                  ‖U q‖⁻¹ • U q
                                Continuous A ∧ (∀ q, U q ≠ 0) ∧
                                (∀ θ, A (0, θ) = H (σ * t, zγ θ)) ∧
                                (∀ θ, A (1, θ) = N (t, θ)) ∧
                                (∀ q, ‖A q‖ = 1 ∧ A q ≠
                                  KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates.north) ∧
                                Disjoint (Set.range A) (Set.range incl0)) := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate,hRaw⟩ :=
      ball_safe_packet_actual_original_rf_raw_transversality e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
    PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
  let W : Type u := ULift.{u} ↥S
  let incl : W → E4 := fun z => z.down.val
  letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
  letI : IsManifold (𝓡∂ 3) ∞ W := hMW
  let W0 : Type u := ↥C0
  let incl0 : W0 → E4 := fun z => incl z.val
  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
  letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
  letI : CompactSpace W0 := hCompact
  let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha z)
  let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
  let V : W0 → E4 := fun z => n z - a z • incl0 z
  let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
  let Wvec : W0 → E4 := fun z => kappa z • V z
  let H : ℝ × W0 → E4 := fun q =>
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
      (incl0 q.2 + q.1 • Wvec q.2)
  have hActualSecant := compact_transverse_secant incl0 hSmooth hEmbedding hRank
    alpha hAlphaCont hAlphaAnn
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  refine ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate,hRaw,?_⟩
  intro p0 γ R hR
  intro g zγ N
  have hPhys : ∀ θ : LoopCircle, incl0 (zγ θ) = P.iF (g θ).val := by
    intro θ
    exact hPhysical (P.jF (ULift.up (g θ)))
  have hiLoop : Continuous (fun θ : LoopCircle => P.iF (g θ).val) := by
    have hc : Continuous (fun θ : LoopCircle =>
        ((g θ).val : PositiveCarrier m hm).val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous)
    simpa only [rf_physical_map_defeq, Function.comp_def] using!
      OrientedSphereChart.ambientMap_contDiff.continuous.comp hc
  have hbCont : Continuous (fun θ : LoopCircle => incl0 (zγ θ)) := by
    simpa only [hPhys] using hiLoop
  have hzCont : Continuous zγ := hEmbedding.continuous_iff.mpr (by
    simpa only [Function.comp_def] using hbCont)
  have hRawCont : Continuous (fun θ : LoopCircle => rawV P (g θ).val) :=
    (rawV_continuous P).comp (continuous_subtype_val.comp g.continuous)
  have hScalarCont : Continuous (fun θ : LoopCircle =>
      alpha (zγ θ) (rawV P (g θ).val)) :=
    (hAlphaCont.comp hzCont).clm_apply hRawCont
  have hScalarNZ : ∀ θ : LoopCircle,
      alpha (zγ θ) (rawV P (g θ).val) ≠ 0 := by
    intro θ
    exact (hRaw (g θ)).2
  obtain ⟨σ,hσ,hSign⟩ := continuous_nonzero_sign
    (fun θ : LoopCircle => alpha (zγ θ) (rawV P (g θ).val))
    hScalarCont hScalarNZ
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let beta : LoopCircle → (E4 →L[ℝ] ℝ) := fun θ => σ • alpha (zγ θ)
  let v0 : LoopCircle → E4 := fun θ => σ • Wvec (zγ θ)
  let v1 : LoopCircle → E4 := fun θ => rawV P (g θ).val
  let F0 : ℝ × LoopCircle → E4 := fun q => H (σ * q.1, zγ q.2)
  let D : ℝ × LoopCircle → E4 := fun q =>
    rawNegativeD m hm (q.1, (g q.2).val)
  have hBetaCont : Continuous beta := by
    change Continuous (fun θ : LoopCircle => σ • alpha (zγ θ))
    simpa only [Function.comp_def, Pi.smul_apply] using!
      (continuous_const : Continuous (fun _ : LoopCircle => σ)).smul
        (hAlphaCont.comp hzCont)
  have hv0Cont : Continuous v0 := by
    change Continuous (fun θ : LoopCircle => σ • Wvec (zγ θ))
    simpa only [Function.comp_def, Pi.smul_apply] using!
      (continuous_const : Continuous (fun _ : LoopCircle => σ)).smul
        (hWvec.comp hzCont)
  have hv1Cont : Continuous v1 := hRawCont
  have hF0Cont : Continuous F0 :=
    hH.comp ((continuous_const.mul continuous_fst).prodMk
      (hzCont.comp continuous_snd))
  have hRawPoint : Continuous (fun q : ℝ × LoopCircle => (g q.2).val) :=
    continuous_subtype_val.comp (g.continuous.comp continuous_snd)
  have hNCont : Continuous N := by
    simpa only [rawNegativeN, Function.comp_def] using
      (continuous_rawNegativeN m hm).comp (continuous_fst.prodMk hRawPoint)
  have hDCont : Continuous D :=
    (continuous_rawNegativeD m hm).comp (continuous_fst.prodMk hRawPoint)
  have hNDeriv : ∀ (t : ℝ) (θ : LoopCircle),
      HasDerivAt (fun r : ℝ => N (r, θ)) (D (t, θ)) t := by
    intro t θ
    simpa only [rawNegativeN, D] using
      rawNegativeN_hasDerivAt m hm ((g θ).val : PositiveCarrier m hm) t
  have hDZero : ∀ θ : LoopCircle, D (0, θ) = v1 θ := by
    intro θ
    exact rawNegativeD_zero P (g θ).val
  have hNZero : ∀ θ : LoopCircle, N (0, θ) = incl0 (zγ θ) := by
    intro θ
    calc
      N (0, θ) = OrientedSphereChart.ambientMap
          ((g θ).val : PositiveCarrier m hm).val := by
        simp only [N, neg_zero, TargetSeifertPairing.rawNormalOffset_zero]
      _ = P.iF (g θ).val := (rf_physical_map_defeq P (g θ).val).symm
      _ = incl0 (zγ θ) := (hPhys θ).symm
  have hBaseUnit : ∀ θ : LoopCircle, ‖incl0 (zγ θ)‖ = 1 := by
    intro θ
    rw [hPhys θ]
    exact _root_.mem_sphere_zero_iff_norm.mp (P.FF.embedding (g θ).val).property
  have hBaseNorth : ∀ θ : LoopCircle, incl0 (zγ θ) ≠
      Task0304BallHalfSpaceCoordinates.north := by
    intro θ
    rw [hPhys θ, rf_physical_map_defeq]
    exact Task0304BallHalfSpaceCoordinates.embedding_ne_north
      ((g θ).val : PositiveCarrier m hm).val
  have hPos0 : ∀ θ : LoopCircle, 0 < beta θ (v0 θ) := by
    intro θ
    simp only [beta, v0, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [← mul_assoc, hσσ, one_mul]
    exact hAlphaW (zγ θ)
  have hPos1 : ∀ θ : LoopCircle, 0 < beta θ (v1 θ) := by
    intro θ
    simpa only [beta, v1, ContinuousLinearMap.smul_apply, smul_eq_mul] using hSign θ
  have hF0Zero : ∀ θ : LoopCircle, F0 (0, θ) = incl0 (zγ θ) := by
    intro θ
    simpa only [F0, mul_zero] using hHZero (zγ θ)
  have hF0Unit : ∀ (t : ℝ) (θ : LoopCircle), ‖F0 (t, θ)‖ = 1 := by
    intro t θ
    exact hHSphere (σ * t) (zγ θ) (hBaseUnit θ)
  have hNUnit : ∀ (t : ℝ) (θ : LoopCircle), ‖N (t, θ)‖ = 1 := by
    intro t θ
    exact _root_.mem_sphere_zero_iff_norm.mp
      (OrientedSphereChart.embedding
        (TargetSeifertPairing.rawNormalOffset m hm (-t) (g θ).val)).property
  have hRem0 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, 0 < t → t < r → ∀ θ : LoopCircle,
        ‖F0 (t, θ) - incl0 (zγ θ) - t • v0 θ‖ ≤ η * t := by
    intro η hη
    obtain ⟨r,hr,hbound⟩ :=
      normalized_signed_remainder incl0 Wvec hBall hWvec σ hσ η hη
    refine ⟨r,hr,?_⟩
    intro t ht htr θ
    simpa only [F0, H, v0] using hbound t ht htr (zγ θ)
  have hRem1 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, 0 < t → t < r → ∀ θ : LoopCircle,
        ‖N (t, θ) - incl0 (zγ θ) - t • v1 θ‖ ≤ η * t := by
    intro η hη
    obtain ⟨r,hr,hbound⟩ := uniform_time_remainder N D hDCont hNDeriv η hη
    refine ⟨r,hr,?_⟩
    intro t ht htr θ
    simpa only [hNZero, hDZero] using hbound t ht htr θ
  have hSignedSecant : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ (θ : LoopCircle) (x : W0), ‖incl0 x - incl0 (zγ θ)‖ < d →
        |beta θ (incl0 x - incl0 (zγ θ))| ≤
          η * ‖incl0 x - incl0 (zγ θ)‖ := by
    intro η hη
    obtain ⟨d,hd,hbound⟩ := hActualSecant η hη
    refine ⟨d,hd,?_⟩
    intro θ x hx
    simpa only [beta, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
      hσabs, one_mul] using hbound (zγ θ) x hx
  obtain ⟨δ,hδ,hδMin,hAnnulus⟩ := collision_normalized_annulus
    incl0 zγ beta v0 v1 F0 N hbCont hBetaCont hv0Cont hv1Cont hF0Cont hNCont
    hBaseUnit hBaseNorth hPos0 hPos1 hF0Zero hNZero hF0Unit hNUnit
    hRem0 hRem1 hSignedSecant (min eps R) (lt_min heps hR)
  refine ⟨σ,hσ,hSign,δ,hδ,hδMin.trans (min_le_left eps R),
    hδMin.trans (min_le_right eps R),?_⟩
  intro t ht htδ
  intro U A
  rcases hAnnulus t ht htδ with ⟨hACont,hUNe,hEnds,hNorm,hNorth,hDisjoint⟩
  exact ⟨hACont,hUNe,(fun θ => (hEnds θ).1),(fun θ => (hEnds θ).2),
    (fun q => ⟨hNorm q,hNorth q⟩),hDisjoint⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalRFNegativeAnnulus
