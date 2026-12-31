import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs

noncomputable section
open Set Function Filter MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherFreeze
universe u

private def bodyProfile (t : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2))

private theorem bodyProfile_bounds (t : ℝ) : 0 ≤ bodyProfile t ∧ bodyProfile t ≤ 1 := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have h0 := Real.smoothTransition.nonneg (t - 2)
  have h1 := Real.smoothTransition.le_one (t - 2)
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, Real.cos_le_one _⟩
  · exact (neg_nonpos.mpr hpi).trans (mul_nonneg hpi h0)
  · exact mul_le_of_le_one_right hpi h1

private theorem bodyProfile_one {t : ℝ} (ht : t ≤ 2) : bodyProfile t = 1 := by
  unfold bodyProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - 2 ≤ 0)]
  simp

private theorem bodyProfile_zero {t : ℝ} (ht : 3 ≤ t) : bodyProfile t = 0 := by
  unfold bodyProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 2)]
  simpa using Real.cos_pi_div_two

/-- The contract's original end sets and coordinates, with an ambient compactly
supported witness for the same physical freeze. No condition on the weight is
used. The threshold is the literal value `2`. -/
def SameOriginalFreezeExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    S.GeometryConditions →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∃ (bodyWeight : Completion.Ambient disk → ℝ) (freeze : P → ℝ),
      freeze = (fun p => bodyWeight p.val) ∧
      HasCompactSupport bodyWeight ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze ∧
      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧
      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, r e p ≤ 2 → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, 3 ≤ r e p → freeze p = 0)

theorem same_original_geometry_has_the_actual_contract_freeze
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : SameOriginalFreezeExpected S := by
  unfold SameOriginalFreezeExpected
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hGeom endRegion r hRegion hR
  obtain ⟨_, endWeight, bodyWeight, localCut, hEndSmooth, hBodySmooth,
      hBodyCompact, hEnds, hOutside, _⟩ :=
    OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hGeom
  let freeze : P → ℝ := fun p => bodyWeight p.val
  have hProfile (e : Bool) (z : UnitS3 × Completion.PositiveTime) :
      bodyWeight (ASDGeometry.openEndMap (d := disk) e z) = bodyProfile z.2.val :=
    (hEnds e z).2.2
  have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze :=
    hBodySmooth.comp contMDiff_subtype_val
  refine ⟨bodyWeight, freeze, rfl, hBodyCompact, hSmooth, ?_, ?_, ?_, ?_⟩
  · intro p
    change 0 ≤ bodyWeight p.val ∧ bodyWeight p.val ≤ 1
    by_cases hp : p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) false) ∪
        Set.range (ASDGeometry.openEndMap (d := disk) true)
    · rcases hp with ⟨z, hz⟩ | ⟨z, hz⟩
      · rw [← hz, hProfile false z]
        exact bodyProfile_bounds z.2.val
      · rw [← hz, hProfile true z]
        exact bodyProfile_bounds z.2.val
    · rw [(hOutside p.val hp).1]
      norm_num
  · intro p hp
    have hpNot (e : Bool) : p ∉ endRegion e := by
      intro he
      cases e with
      | false => exact hp (Or.inl he)
      | true => exact hp (Or.inr he)
    have hOnEnd (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z = p.val) : freeze p = 1 := by
      have hzSurface : ASDGeometry.openEndMap (d := disk) e z ∉
          Set.range (Completion.surfaceMap disk) := by
        rw [hz]
        exact p.property
      have hpEnd : ASDGeometry.endPoint S.completion e z hzSurface = p :=
        Subtype.ext hz
      have ht : z.2.val ≤ 1 := le_of_not_gt fun hgt =>
        hpNot e ((hRegion e p).2 ⟨z, hzSurface, hgt, hpEnd⟩)
      change bodyWeight p.val = 1
      rw [← hz, hProfile e z]
      exact bodyProfile_one (by linarith)
    by_cases hEnd : p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) false) ∪
        Set.range (ASDGeometry.openEndMap (d := disk) true)
    · rcases hEnd with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact hOnEnd false z hz
      · exact hOnEnd true z hz
    · exact (hOutside p.val hEnd).1
  · intro e p hp hle
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e p).1 hp
    have hzle : z.2.val ≤ 2 := by simpa only [hR e z hz ht] using hle
    change bodyWeight (ASDGeometry.openEndMap (d := disk) e z) = 1
    rw [hProfile e z]
    exact bodyProfile_one hzle
  · intro e p hp hle
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e p).1 hp
    have hzle : 3 ≤ z.2.val := by simpa only [hR e z hz ht] using hle
    change bodyWeight (ASDGeometry.openEndMap (d := disk) e z) = 0
    rw [hProfile e z]
    exact bodyProfile_zero hzle

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherFreeze
