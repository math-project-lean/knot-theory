import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 922--1081; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open private strip_overlap from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound

namespace Pro002V004.OriginalEndRetainedStripPartition
universe u v

/-- The retained end profile identifies the same cutoff globally, including
the overlap-free complement of the physical ends. Its literal strip family
therefore sums to the square of that retained cutoff. -/
theorem same_retained_end_profile_has_the_literal_linear_strip_partition
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Time := ↥Completion.PositiveTime
    let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side
    let cut := fun t : ℝ => Real.sin ((Real.pi/2)*Real.smoothTransition (t-2))
    ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
      (∀ side q, q ∈ region side ↔
        ∃ (z : ImmersedCobordism.UnitS3 × Time)
          (hz : E side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
      (∀ side (z : ImmersedCobordism.UnitS3 × Time)
        (hz : E side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r side (ASDGeometry.endPoint G side z hz) = z.2.val) →
    ∀ (chi : Bool → P → ℝ),
      (∀ side, tsupport (chi side) ⊆ region side) →
      (∀ side q, q ∈ region side → chi side q = cut (r side q)) →
    ∀ (endWeight : Bool → Completion.Ambient disk → ℝ)
      (localCut : Bool → Fin 2 → ℕ → Completion.Ambient disk → ℝ),
      (∀ side (z : ImmersedCobordism.UnitS3 × Time),
        endWeight side (E side z) = cut z.2.val ∧ endWeight (!side) (E side z) = 0) →
      (∀ q, q ∉ Set.range (E false) ∪ Set.range (E true) →
        ∀ side, endWeight side q = 0) →
      (∀ side p q, HasSum (fun n => localCut side p n q) (endWeight side q ^ (p.val+1))) →
      (∀ side q, chi side q = endWeight side q.val) ∧
      (∀ side q, HasSum (fun n => localCut side (1 : Fin 2) n q.val) (chi side q ^ 2)) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Time E cut region r hRegion hR chi hSupport hProfile
    endWeight localCut hEnd hOff hSum
  have hSame (side : Bool) (q : P) : chi side q = endWeight side q.val := by
    by_cases hq : q ∈ region side
    · obtain ⟨z,hz,ht,hPoint⟩ := (hRegion side q).1 hq
      rw [hProfile side q hq,← hPoint,hR side z hz ht]
      exact (hEnd side z).1.symm
    · have hChi : chi side q = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => hq (hSupport side ht))
      rw [hChi]
      symm
      by_cases hOwn : q.val ∈ Set.range (E side)
      · obtain ⟨z,hzVal⟩ := hOwn
        have hz : E side z ∉ Set.range (Completion.surfaceMap disk) := by
          rw [hzVal]
          exact q.property
        have hPoint : ASDGeometry.endPoint G side z hz = q := Subtype.ext hzVal
        have ht : z.2.val ≤ 1 := by
          by_contra hn
          exact hq ((hRegion side q).2 ⟨z,hz,lt_of_not_ge hn,hPoint⟩)
        rw [← hzVal,(hEnd side z).1]
        dsimp [cut]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,Real.sin_zero]
      · by_cases hOther : q.val ∈ Set.range (E (!side))
        · obtain ⟨z,hzVal⟩ := hOther
          rw [← hzVal]
          simpa only [Bool.not_not] using (hEnd (!side) z).2
        · apply hOff q.val _ side
          cases side with
          | false => simpa using And.intro hOwn hOther
          | true => simpa using And.intro hOther hOwn
  refine ⟨hSame,?_⟩
  intro side q
  have h := hSum side (1 : Fin 2) q.val
  change HasSum (fun n => localCut side (1 : Fin 2) n q.val)
    (endWeight side q.val ^ 2) at h
  simpa only [hSame side q] using h

/-- The original physical slab and its native time read define the same
open strip. No replacement set is used in the local native energy. -/
theorem same_physical_open_end_strip_is_the_original_time_strip
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let Time := ↥Completion.PositiveTime
    ∀ (side : Bool) (region : Set P) (r : P → ℝ),
      (∀ q, q ∈ region ↔
        ∃ (z : ImmersedCobordism.UnitS3 × Time)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
      (∀ (z : ImmersedCobordism.UnitS3 × Time)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r (ASDGeometry.endPoint G side z hz) = z.2.val) →
    ∀ n : ℕ,
      (Subtype.val ⁻¹' ((ASDGeometry.openEndMap (d := disk) side) ''
        {z : ImmersedCobordism.UnitS3 × Time |
          z.2.val ∈ Set.Ioo (5/4+(n:ℝ)) (13/4+n)})) =
        {q : P | q ∈ region ∧ r q ∈ Set.Ioo (5/4+(n:ℝ)) (13/4+n)} := by
  intro G P Time side region r hRegion hR n
  ext q
  constructor
  · rintro ⟨z,ht,hzVal⟩
    have hz : ASDGeometry.openEndMap (d := disk) side z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hzVal]
      exact q.property
    have hPoint : ASDGeometry.endPoint G side z hz = q := Subtype.ext hzVal
    have ht1 : 1 < z.2.val := by linarith [ht.1,Nat.cast_nonneg (α := ℝ) n]
    refine ⟨(hRegion q).2 ⟨z,hz,ht1,hPoint⟩,?_⟩
    rw [← hPoint,hR z hz ht1]
    exact ht
  · rintro ⟨hq,ht⟩
    obtain ⟨z,hz,ht1,hPoint⟩ := (hRegion q).1 hq
    refine ⟨z,?_,congrArg Subtype.val hPoint⟩
    rwa [← hPoint,hR z hz ht1] at ht

/-- Each one-ended translated strip family has overlap two. The other
physical end is unnecessary for this pointwise counting statement. -/
theorem same_one_end_open_time_strips_have_overlap_two
    {P : Type v} (region : Set P) (r : P → ℝ)
    (q : P) (indices : Finset ℕ)
    (h : ∀ n ∈ indices,
      q ∈ region ∧ r q ∈ Set.Ioo (5/4+(n:ℝ)) (13/4+n)) :
    indices.card ≤ 2 := by
  classical
  let reg : Bool → Set P := fun side => if side then ∅ else region
  have hDisjoint : Disjoint (reg false) (reg true) := by simp [reg]
  have hBound := strip_overlap reg (fun _ => r) hDisjoint q
    (indices.image (fun n : ℕ => (false,n))) (by
      intro s hs
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hs
      simpa [reg] using h n hn)
  simpa only [Finset.card_image_of_injective indices (Prod.mk_right_injective false)]
    using hBound

end Pro002V004.OriginalEndRetainedStripPartition
end

