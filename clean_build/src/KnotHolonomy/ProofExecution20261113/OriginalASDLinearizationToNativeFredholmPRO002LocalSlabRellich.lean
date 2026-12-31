import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002Tail

noncomputable section
open Set Filter Function MeasureTheory Manifold ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalSlabRellich

universe u v

/-- The actual completed ambient end slab, including its axis. -/
def ambientEndSlab {K : Representative} (disk : ImmersedDisk K)
    (e : Bool) (a b : ℝ) : Set (Completion.Ambient disk) :=
  ASDGeometry.openEndMap (d := disk) e ''
    {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val ∧ z.2.val ≤ b}

private theorem positive_time_interval_isCompact (a b : ℝ) (ha : 0 < a) :
    IsCompact {t : Completion.PositiveTime | a ≤ t.val ∧ t.val ≤ b} := by
  let f : Set.Icc a b → Completion.PositiveTime := fun t =>
    ⟨t.val, ha.trans_le t.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hImage : f '' (Set.univ : Set (Set.Icc a b)) =
      {t : Completion.PositiveTime | a ≤ t.val ∧ t.val ≤ b} := by
    ext t
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro ht
      refine ⟨⟨t.val, ht⟩, Set.mem_univ _, ?_⟩
      apply Subtype.ext
      rfl
  rw [← hImage]
  exact isCompact_univ.image hf

/-- Compactness is supplied by the two actual open end embeddings of the same
completion, without any condition on the rescaling weight. -/
theorem actual_ambient_end_slab_isCompact
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (a b : ℝ) (ha : 0 < a) :
    IsCompact (ambientEndSlab disk e a b) := by
  have hc : Continuous (ASDGeometry.openEndMap (d := disk) e) := by
    cases e <;>
      first
      | exact G.outerOpenEnd_openEmbedding.continuous
      | exact G.innerOpenEnd_openEmbedding.continuous
  have hD : (Set.univ : Set UnitS3) ×ˢ
      {t : Completion.PositiveTime | a ≤ t.val ∧ t.val ≤ b} =
      {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val ∧ z.2.val ≤ b} := by
    ext z
    simp
  unfold ambientEndSlab
  rw [← hD]
  exact (isCompact_univ.prod (positive_time_interval_isCompact a b ha)).image hc

/-- The original contract's end region and radial coordinate identify the same
physical slab as the preimage of the actual completed ambient slab. -/
theorem original_end_slab_eq_ambient_preimage
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk)
    (endRegion : Bool → Set (ASDGeometry.Complement G))
    (r : Bool → ASDGeometry.Complement G → ℝ)
    (hRegion : ∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)
    (hRadial : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val)
    (e : Bool) (a b : ℝ) (ha : 1 < a) :
    {p : ASDGeometry.Complement G | p ∈ endRegion e ∧ a ≤ r e p ∧ r e p ≤ b} =
      (fun p : ASDGeometry.Complement G => p.val) ⁻¹' ambientEndSlab disk e a b := by
  ext p
  constructor
  · rintro ⟨hp, ha', hb'⟩
    obtain ⟨z, hz, ht, hzp⟩ := (hRegion e p).mp hp
    have hr : r e p = z.2.val := by
      rw [← hzp]
      exact hRadial e z hz ht
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · simpa only [hr] using ha'
    · simpa only [hr] using hb'
    · exact congrArg Subtype.val hzp
  · rintro ⟨z, ⟨ha', hb'⟩, hzp⟩
    have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hzp]
      exact p.property
    have heq : ASDGeometry.endPoint G e z hz = p := Subtype.ext hzp
    have ht : 1 < z.2.val := ha.trans_le ha'
    have hr : r e p = z.2.val := by
      rw [← heq]
      exact hRadial e z hz ht
    exact ⟨(hRegion e p).mpr ⟨z, hz, ht, heq⟩, by simpa only [hr] using ha',
      by simpa only [hr] using hb'⟩

/-- An actual compact majorant for the entire bounded signed-height slab.
The body part is the support of the parent's literal smooth body cutoff; the
two remaining parts are the actual ambient end slabs. -/
theorem whole_original_signed_slab_has_actual_ambient_compact_majorant
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (signedR : ASDGeometry.Complement S.completion → ℝ)
    (endRegion : Bool → Set (ASDGeometry.Complement S.completion))
    (r : Bool → ASDGeometry.Complement S.completion → ℝ)
    (hSigned : ∀ e p, p ∈ endRegion e → signedR p = ASDGeometry.endTimeSign e * r e p)
    (hRegion : ∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p)
    (hRadial : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val)
    (R : ℝ) :
    ∃ A : Set (Completion.Ambient disk), IsCompact A ∧
      ∀ p : ASDGeometry.Complement S.completion, |signedR p| ≤ R → p.val ∈ A := by
  classical
  have hCuts :=
    OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hGeom
  obtain ⟨ew, bw, lc, _he, _hb, hbc, hEnds, hOutside, _⟩ := hCuts.2
  have hBodyEnd (e : Bool) (z : UnitS3 × Completion.PositiveTime) :
      bw (ASDGeometry.openEndMap (d := disk) e z) =
        Real.cos (Real.pi / 2 * Real.smoothTransition (z.2.val - 2)) :=
    (hEnds e z).2.2
  have hmemBody {q : Completion.Ambient disk} (hq : bw q = 1) : q ∈ tsupport bw := by
    apply subset_closure
    change bw q ≠ 0
    rw [hq]
    exact one_ne_zero
  let A : Set (Completion.Ambient disk) := tsupport bw ∪
    (ambientEndSlab disk false 2 (max R 2) ∪ ambientEndSlab disk true 2 (max R 2))
  have hA : IsCompact A := hbc.union
    ((actual_ambient_end_slab_isCompact S.completion false 2 (max R 2) (by norm_num)).union
      (actual_ambient_end_slab_isCompact S.completion true 2 (max R 2) (by norm_num)))
  refine ⟨A, hA, ?_⟩
  intro p hp
  have hEndCover (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hzp : ASDGeometry.openEndMap (d := disk) e z = p.val) : p.val ∈ A := by
    by_cases ht : z.2.val ≤ 2
    · apply Or.inl
      apply hmemBody
      rw [← hzp, hBodyEnd, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
      simp
    · have ht2 : 2 < z.2.val := lt_of_not_ge ht
      have ht1 : 1 < z.2.val := lt_trans (by norm_num) ht2
      have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hzp]
        exact p.property
      have heq : ASDGeometry.endPoint S.completion e z hz = p := Subtype.ext hzp
      have hreg : p ∈ endRegion e := (hRegion e p).mpr ⟨z, hz, ht1, heq⟩
      have hr : r e p = z.2.val := by
        rw [← heq]
        exact hRadial e z hz ht1
      have hsig : |ASDGeometry.endTimeSign e| = 1 := by
        cases e <;> norm_num [ASDGeometry.endTimeSign]
      have hAbs : |signedR p| = z.2.val := by
        rw [hSigned e p hreg, hr, abs_mul, hsig, one_mul, abs_of_pos z.2.property]
      have htR : z.2.val ≤ R := by simpa only [hAbs] using hp
      have hslab : p.val ∈ ambientEndSlab disk e 2 (max R 2) :=
        ⟨z, ⟨ht2.le, htR.trans (le_max_left _ _)⟩, hzp⟩
      apply Or.inr
      cases e with
      | false => exact Or.inl hslab
      | true => exact Or.inr hslab
  by_cases hm : p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) false) ∪
      Set.range (ASDGeometry.openEndMap (d := disk) true)
  · rcases hm with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact hEndCover false z hz
    · exact hEndCover true z hz
  · exact Or.inl (hmemBody (hOutside p.val hm).1)

open private cutLp cutLp_value cutLp_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

/-- Sharp native zero reads remain compact on every measurable subset of an
actual physical compact. Both the source and the coefficients are unchanged. -/
theorem sharp_native_zero_read_below_actual_physical_compact :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
    let L := Lp F 2 S.measure;
    0 < (ν : ℝ) → S.GeometryConditions →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (A : Set (Completion.Ambient disk)), IsCompact A →
    ∀ (B : Set P), MeasurableSet B → B ⊆ (fun q : P => q.val) ⁻¹' A →
      ∃ JB : SX →L[ℝ] L,
        ‖JB‖ ≤ 1 ∧ IsCompactOperator (JB : SX → L) ∧
        ∀ x : SX, (fun q : P => JB x q) =ᵐ[S.measure]
          B.indicator (fun q => x.val.ofLp (0 : Fin 2) q) := by
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro F L hν hGeom SX hSX A hA B hB hBA
  have hνNat : 0 < ν := by exact_mod_cast hν
  obtain ⟨JA, hNorm, hCompact, hValue⟩ :=
    OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich.the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compact
      S hνNat hGeom SX hSX A hA
  let C : L →L[ℝ] L := cutLp S.measure B hB
  let JB : SX →L[ℝ] L := C.comp JA
  have hC : ‖C‖ ≤ 1 := cutLp_norm_le S.measure B hB
  refine ⟨JB, ?_, hCompact.clm_comp C, ?_⟩
  · calc
      ‖JB‖ ≤ ‖C‖ * ‖JA‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖JA‖ := mul_le_mul_of_nonneg_right hC (ContinuousLinearMap.opNorm_nonneg JA)
      _ ≤ 1 := by simpa only [one_mul] using hNorm
  · intro x
    filter_upwards [cutLp_value S.measure B hB (JA x), hValue x] with q hc hv
    change C (JA x) q = _
    rw [hc]
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq, hv, Set.indicator_of_mem (hBA hq), Set.indicator_of_mem hq]
    · simp only [Set.indicator_of_notMem hq]

/-- The complete bounded signed-height slab, including the body and both ends,
has the exact sharp compact native zero read under the original V002 inputs. -/
theorem whole_original_signed_slab_has_compact_native_zero_read :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
    let L := Lp F 2 S.measure;
    0 < (ν : ℝ) → S.GeometryConditions →
    ∀ (signedR : P → ℝ), Measurable signedR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p, p ∈ endRegion e → signedR p = ASDGeometry.endTimeSign e * r e p) →
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ R : ℝ, ∃ JR : SX →L[ℝ] L,
      ‖JR‖ ≤ 1 ∧ IsCompactOperator (JR : SX → L) ∧
      ∀ x : SX, (fun q : P => JR x q) =ᵐ[S.measure]
        {q : P | |signedR q| ≤ R}.indicator (fun q => x.val.ofLp (0 : Fin 2) q) := by
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro F L hν hGeom signedR hMeas endRegion r hSigned hRegion hRadial SX hSX R
  obtain ⟨A, hA, hMajorant⟩ :=
    whole_original_signed_slab_has_actual_ambient_compact_majorant
      S hGeom signedR endRegion r hSigned hRegion hRadial R
  have hB : MeasurableSet {q : P | |signedR q| ≤ R} :=
    measurableSet_le ((continuous_abs : Continuous (fun t : ℝ => |t|)).measurable.comp hMeas) measurable_const
  exact sharp_native_zero_read_below_actual_physical_compact S hν hGeom SX hSX A hA
    {q : P | |signedR q| ≤ R} hB (fun q hq => hMajorant q hq)

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalSlabRellich
