import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherFreeze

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
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002EarlierFreeze
universe u

open private ambient_end_transition_profiles from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

/-- The actual original ambient end-step construction supplies a freeze
already zero at time2.  It therefore separates from the retained end square
cutoff, whose nonzero values occur after time2.  No boundedness or smoothness
of the rough connection increment is imposed. -/
theorem same_actual_end_maps_supply_the_contract_freeze_at_one
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ freeze : P → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze ∧
        (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧
        (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧
        (∀ e, ∀ p ∈ endRegion e, r e p ≤ 1 → freeze p = 1) ∧
        (∀ e, ∀ p ∈ endRegion e, 2 ≤ r e p → freeze p = 0) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro endRegion r hRegion hR
  let p0 : UnitS3 × Completion.PositiveTime :=
    ⟨⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [UnitS3]⟩,
      ⟨1,by norm_num [Completion.PositiveTime,Completion.positiveTimeOpen]⟩⟩
  have data := ambient_end_transition_profiles G p0
  let Λ := Classical.choose data
  have hBounds := (Classical.choose_spec data).1
  have hProfiles := (Classical.choose_spec data).2
  have hSmooth (e : Bool) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Λ e 1 p.val) :=
    ((hProfiles e 1 zero_lt_one).1).comp contMDiff_subtype_val
  have hNonzero (e : Bool) (p : P) (hne : Λ e 1 p.val ≠ 0) : p ∈ endRegion e := by
    have hs : p.val ∈ tsupport (Λ e 1) := subset_closure hne
    obtain ⟨z,hzge,hzp⟩ := (hProfiles e 1 zero_lt_one).2.2 hs
    have hz : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hzp]
      exact p.property
    have hPoint : ASDGeometry.endPoint G e z hz = p := Subtype.ext hzp
    have ht : 1 < z.2.val := by
      by_contra hnot
      have hle : z.2.val ≤ 1 := le_of_not_gt hnot
      have hRead := (hProfiles e 1 zero_lt_one).2.1 z
      rw [hzp,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hle)] at hRead
      exact hne hRead
    exact (hRegion e p).2 ⟨z,hz,ht,hPoint⟩
  let freeze : P → ℝ := fun p => (1-Λ false 1 p.val)*(1-Λ true 1 p.val)
  refine ⟨freeze,(contMDiff_const.sub (hSmooth false)).mul
    (contMDiff_const.sub (hSmooth true)),?_,?_,?_,?_⟩
  · intro p
    have hf := hBounds false 1 p.val
    have ht := hBounds true 1 p.val
    dsimp only [freeze]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr ht.2)
    · nlinarith [mul_nonneg hf.1 (sub_nonneg.mpr ht.2)]
  · intro p hp
    have hf : Λ false 1 p.val = 0 := by
      by_contra hn
      exact hp (Or.inl (hNonzero false p hn))
    have ht : Λ true 1 p.val = 0 := by
      by_contra hn
      exact hp (Or.inr (hNonzero true p hn))
    simp only [freeze,hf,ht,sub_zero,mul_one]
  · intro e p hp hle
    obtain ⟨z,hz,ht,hPoint⟩ := (hRegion e p).1 hp
    have hr : r e p = z.2.val := by rw [← hPoint]; exact hR e z hz ht
    exfalso
    linarith
  · intro e p hp hle
    obtain ⟨z,hz,ht,hPoint⟩ := (hRegion e p).1 hp
    have hr : r e p = z.2.val := by rw [← hPoint]; exact hR e z hz ht
    have hStep : Λ e 1 p.val = 1 := by
      have hRead := (hProfiles e 1 zero_lt_one).2.1 z
      have hval : ASDGeometry.openEndMap (d := disk) e z = p.val :=
        congrArg Subtype.val hPoint
      rw [hval,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ z.2.val-1)] at hRead
      exact hRead
    cases e <;> simp only [freeze,hStep,sub_self,zero_mul,mul_zero]

/-- The retained end cutoff and the earlier freeze have disjoint nonzero
regions; this is the exact cancellation needed by the original end model. -/
theorem earlier_freeze_kills_the_same_end_cutoff
    {P : Type*} (freeze : P → ℝ) (χ : Bool → P → ℝ)
    (endRegion : Bool → Set P) (r : Bool → P → ℝ)
    (hFar : ∀ e, ∀ p ∈ endRegion e, 2 ≤ r e p → freeze p = 0)
    (hCut : ∀ e p, χ e p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) :
    ∀ e p, freeze p * χ e p = 0 := by
  intro e p
  by_cases hχ : χ e p = 0
  · rw [hχ,mul_zero]
  · rw [hFar e p (hCut e p hχ).1 (hCut e p hχ).2,zero_mul]

#print axioms same_actual_end_maps_supply_the_contract_freeze_at_one

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002EarlierFreeze
