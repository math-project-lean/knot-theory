import KnotHolonomy.ContractRevision20261020.PositiveWeightComplementDifferential

/-!
Exact native logarithmic derivative of every admitted original end weight.
No selected weight is constructed here.  The same universally quantified phi
has its prescribed derivative on every literal t > 1 point, including the
outward-time sign on each actual original endVector.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

def actualEndLogRate (reducible : Bool → Prop) (delta : Bool → ℝ) (side : Bool) : ℝ := by
  classical
  exact if reducible side then -delta side else 0

theorem regularEndRescaling_log_exact_tail
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    Real.log (phi (ASDGeometry.endPoint G side p hp)) =
      actualEndLogRate reducible delta side * p.2.val := by
  classical
  rw [h.1.2.2.2 side p ht hp]
  by_cases hr : reducible side
  · simp only [if_pos hr, Real.log_exp, actualEndLogRate]
  · simp only [if_neg hr, Real.log_one, actualEndLogRate]
    simp only [if_neg hr, zero_mul]

/-- The exact tail is an equality on an actual open neighborhood of each
literal t > 1 point, so differentiating it requires no extension assumption. -/
theorem regularEndRescaling_log_eventually_tail
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    (fun q => Real.log (phi q)) =ᶠ[𝓝 (ASDGeometry.endPoint G side p hp)]
      (fun q => actualEndLogRate reducible delta side * actualComplementTime G q) := by
  let q := ASDGeometry.endPoint G side p hp
  have hqr : q.val ∈ actualEndOpen G side := ⟨p, rfl⟩
  have hrange : ∀ᶠ r : ASDGeometry.Complement G in 𝓝 q, r.val ∈ actualEndOpen G side :=
    continuous_subtype_val.continuousAt.eventually ((actualEndOpen G side).isOpen.mem_nhds hqr)
  have htq : 1 < actualComplementTime G q := by
    rw [actualComplementTime_endPoint]
    exact ht
  have htime : ∀ᶠ r in 𝓝 q, 1 < actualComplementTime G r :=
    (actualComplementTime_continuous G).continuousAt.eventually (isOpen_Ioi.mem_nhds htq)
  filter_upwards [hrange, htime] with r hr hrt
  obtain ⟨p', hp'⟩ := hr
  have hoff : ASDGeometry.openEndMap (d := d) side p' ∉ range (Completion.surfaceMap d) := by
    rw [hp']
    exact r.property
  have hpoint : ASDGeometry.endPoint G side p' hoff = r := Subtype.ext hp'
  have htr : actualComplementTime G r = p'.2.val := by
    rw [← hpoint, actualComplementTime_endPoint]
  have ht' : 1 < p'.2.val := by rw [← htr]; exact hrt
  have hh := regularEndRescaling_log_exact_tail G E atlas h side p' ht' hoff
  rw [hpoint] at hh
  rw [htr]
  exact hh

theorem actualComplementTime_const_mul_mvfderiv
    (c : ℝ) (q : ASDGeometry.Complement G) (ht : 0 < actualComplementTime G q)
    (X : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun r => c * actualComplementTime G r) q X =
      c * mvfderiv (𝓡 4) (actualComplementTime G) q X := by
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  change mvfderiv (𝓡 4) (L ∘ actualComplementTime G) q X = _
  rw [mvfderiv_comp q L.differentiableAt.mdifferentiableAt
    ((actualComplementTime_contMDiffAt G ht).mdifferentiableAt (by simp))]
  change mvfderiv 𝓘(ℝ, ℝ) L (actualComplementTime G q)
    (mvfderiv (𝓡 4) (actualComplementTime G) q X) = _
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- Equality of genuine native covectors on the original complement. -/
theorem regularEndRescaling_log_native_derivative_tail
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :
    mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (ASDGeometry.endPoint G side p hp) X =
      actualEndLogRate reducible delta side *
        mvfderiv (𝓡 4) (actualComplementTime G) (ASDGeometry.endPoint G side p hp) X := by
  have he := regularEndRescaling_log_eventually_tail G E atlas h side p ht hp
  have hd : mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (ASDGeometry.endPoint G side p hp) =
      mvfderiv (𝓡 4) (fun q => actualEndLogRate reducible delta side * actualComplementTime G q)
        (ASDGeometry.endPoint G side p hp) := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext v
    rfl
  rw [hd]
  apply actualComplementTime_const_mul_mvfderiv G
  rw [actualComplementTime_endPoint]
  exact lt_trans zero_lt_one ht

/-- The prescribed small rate enters the original end operator as precisely
the constant logarithmic coefficient (zero on the irreducible branch). -/
theorem regularEndRescaling_log_endVector
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    mvfderiv (𝓡 4) (fun q => Real.log (phi q)) (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp u) = actualEndLogRate reducible delta side * u.2 := by
  rw [regularEndRescaling_log_native_derivative_tail G E atlas h side p ht hp,
    actualComplementTime_endVector]

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
