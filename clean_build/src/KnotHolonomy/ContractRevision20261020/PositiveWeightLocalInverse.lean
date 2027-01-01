import KnotHolonomy.ContractRevision20261020.PositiveWeights
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Local calculus for the SAME positive scalar lifts used in the revised 03.06
contract. No global positive lower bound, bounded reciprocal, different tensor
carrier, Sobolev-domain identification or Fredholm conclusion is assumed.

The tensor multiplier statements below use the original cover differential,
fiber isometries and isotropy action literally. They concern orbifold smoothness;
finite jet norms and extension to the completed graph remain separate duties.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.ASDDomains
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)

/-- Reciprocal of the very same positive lift. The source includes its axis. -/
theorem positiveOrbifoldScalar_inv
    {phi : ASDGeometry.Complement G → ℝ}
    (h : PositiveOrbifoldScalar E atlas phi) :
    PositiveOrbifoldScalar E atlas (fun q => (phi q)⁻¹) := by
  intro s
  obtain ⟨f, hsmooth, hmatch, hdeck, hpositive⟩ := h s
  refine ⟨fun z => (f z)⁻¹, hsmooth.inv (fun z hz => (hpositive z hz).ne'),
    ?_, ?_, ?_⟩
  · intro z
    exact congrArg (fun x : ℝ => x⁻¹) (hmatch z)
  · intro k z hz
    exact congrArg (fun x : ℝ => x⁻¹) (hdeck k z hz)
  · intro z hz
    exact inv_pos.mpr (hpositive z hz)

/-- The logarithm uses the same smooth lift and the same deck action.
Its value need not be positive, so the conclusion is the original scalar predicate. -/
theorem positiveOrbifoldScalar_log
    {phi : ASDGeometry.Complement G → ℝ}
    (h : PositiveOrbifoldScalar E atlas phi) :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar
      E atlas (fun q => Real.log (phi q)) := by
  intro s
  obtain ⟨f, hsmooth, hmatch, hdeck, hpositive⟩ := h s
  refine ⟨fun z => Real.log (f z),
    hsmooth.log (fun z hz => (hpositive z hz).ne'), ?_, ?_⟩
  · intro z
    exact congrArg Real.log (hmatch z)
  · intro k z hz
    exact congrArg Real.log (hdeck k z hz)

/-- Point-dependent neighborhood bounds, derived from continuity and positivity.
The constants and neighborhood may depend on the chart, lift and point. -/
theorem positive_contDiffOn_local_bounds
    {U : Set (Model 4)} (hU : IsOpen U) {f : Model 4 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hp : ∀ z ∈ U, 0 < f z)
    {z : Model 4} (hz : z ∈ U) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 z, y ∈ U ∧ c ≤ f y ∧ f y ≤ C ∧ ‖(f y)⁻¹‖ ≤ c⁻¹ := by
  have hzpos : 0 < f z := hp z hz
  have hc : 0 < f z / 2 := half_pos hzpos
  have hC : 0 < 2 * f z := mul_pos (by norm_num) hzpos
  have hcont : ContinuousAt f z := hf.continuousOn.continuousAt (hU.mem_nhds hz)
  have hlo : ∀ᶠ y in 𝓝 z, f z / 2 < f y :=
    continuousAt_const.eventually_lt hcont (half_lt_self hzpos)
  have hhi : ∀ᶠ y in 𝓝 z, f y < 2 * f z :=
    hcont.eventually_lt continuousAt_const (by linarith)
  refine ⟨f z / 2, 2 * f z, hc, hC, ?_⟩
  filter_upwards [hU.mem_nhds hz, hlo, hhi] with y hy hylo hyhi
  have hypos : 0 < f y := lt_trans hc hylo
  refine ⟨hy, hylo.le, hyhi.le, ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos)]
  simpa only [one_div] using one_div_le_one_div_of_le hc hylo.le

/-- All local conclusions concern one original witness f, including at axis points. -/
theorem positiveOrbifoldScalar_localInverseData
    {phi : ASDGeometry.Complement G → ℝ}
    (h : PositiveOrbifoldScalar E atlas phi) :
    ∀ s : Completion.Surface d, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource G ν (atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (atlas.charts s).chart,
        f z.val = phi (ASDAdjoint.coverPoint ν (atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart, 0 < f z) ∧
      ContDiffOn ℝ ∞ (fun z => (f z)⁻¹)
        (ASDGeometry.uniformizingSource G ν (atlas.charts s).chart) ∧
      ContDiffOn ℝ ∞ (fun z => Real.log (f z))
        (ASDGeometry.uniformizingSource G ν (atlas.charts s).chart) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart,
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ y in 𝓝 z,
            y ∈ ASDGeometry.uniformizingSource G ν (atlas.charts s).chart ∧
            c ≤ f y ∧ f y ≤ C ∧ ‖(f y)⁻¹‖ ≤ c⁻¹) := by
  intro s
  obtain ⟨f, hsmooth, hmatch, hdeck, hpositive⟩ := h s
  refine ⟨f, hsmooth, hmatch, hdeck, hpositive,
    hsmooth.inv (fun z hz => (hpositive z hz).ne'),
    hsmooth.log (fun z hz => (hpositive z hz).ne'), ?_⟩
  intro z hz
  exact positive_contDiffOn_local_bounds
    (ASDGeometry.uniformizingSource_isOpen G ν (atlas.charts s).chart)
    hsmooth hpositive hz

/-- Pointwise two-sided norm comparison, to be applied with the local constants.
This lemma does not assert one choice of constants for the noncompact ends. -/
theorem positive_smul_norm_bounds
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {c C t : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) (htC : t ≤ C) (v : V) :
    c * ‖v‖ ≤ ‖t • v‖ ∧ ‖t • v‖ ≤ C * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.trans hct)]
  exact ⟨mul_le_mul_of_nonneg_right hct (norm_nonneg v),
    mul_le_mul_of_nonneg_right htC (norm_nonneg v)⟩

/-- Multiplication preserves the actual orbifold tensor lift, its differential
on every covariant slot and its genuine isotropy representation. -/
theorem orbifoldSmoothTensor_smul
    {phi : ASDGeometry.Complement G → ℝ}
    (hphi : KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar E atlas phi)
    {degree : ℕ} (T : ASDAdjoint.CovariantTensor E degree)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas degree T) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (fun q => phi q • T q) := by
  intro s
  obtain ⟨f, hfsmooth, hfmatch, hfdeck⟩ := hphi s
  obtain ⟨a, hasmooth, hamatch, hadeck⟩ := hT s
  refine ⟨fun z => f z • a z, hfsmooth.smul hasmooth, ?_, ?_⟩
  · intro z v
    simp only [ContinuousMultilinearMap.smul_apply, map_smul, hfmatch z, hamatch z v]
  · intro k z hz v
    simp only [ContinuousMultilinearMap.smul_apply, map_smul,
      hfdeck k z hz, hadeck k z hz v]

/-- Actual pointwise inverse on the original covariant tensor carrier.
Complement positivity is already a conjunct of the original end condition. -/
theorem regularEndRescaling_tensor_left_inverse
    {phi : ASDGeometry.Complement G → ℝ} {reducible : Bool → Prop}
    {delta : Bool → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi)
    {degree : ℕ} (T : ASDAdjoint.CovariantTensor E degree) :
    (fun q => (phi q)⁻¹ • (phi q • T q)) = T := by
  funext q
  have hq : phi q ≠ 0 := (h.1.2.1 q).1.ne'
  exact inv_smul_smul₀ hq (T q)

theorem regularEndRescaling_tensor_right_inverse
    {phi : ASDGeometry.Complement G → ℝ} {reducible : Bool → Prop}
    {delta : Bool → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi)
    {degree : ℕ} (T : ASDAdjoint.CovariantTensor E degree) :
    (fun q => phi q • ((phi q)⁻¹ • T q)) = T := by
  funext q
  have hq : phi q ≠ 0 := (h.1.2.1 q).1.ne'
  exact smul_inv_smul₀ hq (T q)

/-- Reversible multiplication for orbifold smoothness on the original tensor.
This is not a bounded inverse on the unweighted global Sobolev completion. -/
theorem regularEndRescaling_orbifoldSmoothTensor_iff
    {phi : ASDGeometry.Complement G → ℝ} {reducible : Bool → Prop}
    {delta : Bool → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi)
    {degree : ℕ} (T : ASDAdjoint.CovariantTensor E degree) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (fun q => phi q • T q) ↔
      ASDAdjoint.OrbifoldSmoothTensor E atlas degree T := by
  constructor
  · intro hT
    have hinv := positiveOrbifoldScalar_to_original E atlas
      (positiveOrbifoldScalar_inv E atlas h.2)
    have hback := orbifoldSmoothTensor_smul E atlas hinv (fun q => phi q • T q) hT
    rw [regularEndRescaling_tensor_left_inverse E atlas h T] at hback
    exact hback
  · exact orbifoldSmoothTensor_smul E atlas
      (positiveOrbifoldScalar_to_original E atlas h.2) T

/-- The reciprocal has the exact growing exponential tail on a reducible end.
It is not admitted as another weight satisfying the original upper bound one. -/
theorem regularEndRescaling_inv_exact_tail
    {phi : ASDGeometry.Complement G → ℝ} {reducible : Bool → Prop}
    {delta : Bool → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    (reducible side → (phi (ASDGeometry.endPoint G side p hp))⁻¹ =
      Real.exp (delta side * p.2.val)) ∧
    (¬ reducible side → (phi (ASDGeometry.endPoint G side p hp))⁻¹ = 1) := by
  classical
  constructor
  · intro hred
    rw [h.1.2.2.2 side p ht hp, if_pos hred]
    simp [neg_mul, Real.exp_neg]
  · intro hred
    rw [h.1.2.2.2 side p ht hp, if_neg hred]
    simp

/-- Logarithm keeps the exact original tail and both reducibility branches. -/
theorem regularEndRescaling_log_exact_tail
    {phi : ASDGeometry.Complement G → ℝ} {reducible : Bool → Prop}
    {delta : Bool → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    (reducible side → Real.log (phi (ASDGeometry.endPoint G side p hp)) =
      -(delta side) * p.2.val) ∧
    (¬ reducible side → Real.log (phi (ASDGeometry.endPoint G side p hp)) = 0) := by
  classical
  constructor
  · intro hred
    rw [h.1.2.2.2 side p ht hp, if_pos hred]
    simp
  · intro hred
    rw [h.1.2.2.2 side p ht hp, if_neg hred]
    simp

end KnotHolonomy.ContractRevision20261020.ASDDomains
