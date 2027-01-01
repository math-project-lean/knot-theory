import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetEnergy

/-!
Actual almost-everywhere transfer for the SAME translated normal map.
Original geometry supplies both its local measurability and domination
of its pushed-forward full-cover volume by the original physical measure.
This is the measure-class input for the genuine original weak core limit.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalAEPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeTranslatedCoverPatch NativeTranslatedNormalMeasure
open NativeNormalCoverAlmostEverywhere

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hQ hsub hend

theorem actualTranslatedNormalBase_aemeasurable (c : ℝ) (hc : 0 ≤ c) :
    AEMeasurable (nativeTranslatedCoverBase S side anchor c hc q₀ s) (volume.restrict Q) := by
  let F := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let O := Q ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hO : MeasurableSet O := hQ.measurableSet.inter (S.atlas.charts s).offAxis_open.measurableSet
  have hcont : ContinuousOn F O := by
    intro z hz
    exact (nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s ⟨z,hz.2⟩
      (hend ⟨z,hz.2⟩ hz.1)).continuousAt.continuousWithinAt
  have hae : ∀ᵐ z ∂volume.restrict Q, z ∈ O := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    exact ⟨hz,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz) hn⟩
  have hm : AEMeasurable F ((volume.restrict Q).restrict O) := hcont.aemeasurable hO
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hm

include hS ht in
/-- A single finite volume factor is chosen before every outward shift.
The map is the literal translated physical parameter, including the
original harmless totalizations; its full-cover volume is dominated by
the SAME original physical volume. -/
theorem actualTranslatedNormalBase_map_le_uniform :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c),
      (volume.restrict Q).map (nativeTranslatedCoverBase S side anchor c hc q₀ s) ≤ L • S.measure := by
  obtain ⟨L,hL,hbound⟩ := nativeTranslatedCoverPatch_lintegral_le S hS S.measure hS.volume
    side anchor q₀ s Q hQ hsub hend ht
  refine ⟨L,hL,?_⟩
  intro c hc
  have hF := actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc
  apply Measure.le_iff.2
  intro A hA
  let H : ASDGeometry.Complement S.completion → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hH : Measurable H := measurable_const.indicator hA
  calc
    _ = ∫⁻ q, H q ∂(volume.restrict Q).map
        (nativeTranslatedCoverBase S side anchor c hc q₀ s) := (lintegral_indicator_one hA).symm
    _ = ∫⁻ z in Q, H (nativeTranslatedCoverBase S side anchor c hc q₀ s z) :=
      lintegral_map' hH.aemeasurable hF
    _ ≤ L * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s Q, H q ∂S.measure := hbound c hc H hH
    _ ≤ L * ∫⁻ q, H q ∂S.measure := _root_.mul_le_mul_right (setLIntegral_le_lintegral _ _) L
    _ = _ := by
      change L * (∫⁻ q, A.indicator 1 q ∂S.measure) = _
      rw [lintegral_indicator_one hA,Measure.smul_apply,smul_eq_mul]

include hS ht in
theorem actualTranslatedNormalBase_absolutelyContinuous (c : ℝ) (hc : 0 ≤ c) :
    (volume.restrict Q).map (nativeTranslatedCoverBase S side anchor c hc q₀ s) ≪ S.measure := by
  obtain ⟨L,hL,hbound⟩ := actualTranslatedNormalBase_map_le_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  exact Measure.absolutelyContinuous_of_le_smul (hbound c hc)

include hS ht in
/-- Every original physical AE relation is transported, in particular
the actual AE convergence of an original core subsequence. -/
theorem actualTranslatedNormalBase_ae_comp (c : ℝ) (hc : 0 ≤ c)
    (P : ASDGeometry.Complement S.completion → Prop) (hP : ∀ᵐ q ∂S.measure, P q) :
    ∀ᵐ z ∂volume.restrict Q, P (nativeTranslatedCoverBase S side anchor c hc q₀ s z) := by
  exact ae_of_ae_map
    (actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc)
    ((actualTranslatedNormalBase_absolutelyContinuous S hS side anchor q₀ s Q hQ hsub hend ht c hc).ae_le hP)

include hS ht in
theorem actualTranslatedNormalBase_aestronglyMeasurable_comp
    {W : Type*} [TopologicalSpace W] (c : ℝ) (hc : 0 ≤ c)
    (f : ASDGeometry.Complement S.completion → W) (hf : AEStronglyMeasurable f S.measure) :
    AEStronglyMeasurable (f ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s) (volume.restrict Q) :=
  (hf.mono_ac (actualTranslatedNormalBase_absolutelyContinuous S hS
    side anchor q₀ s Q hQ hsub hend ht c hc)).comp_aemeasurable
      (actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc)

include hS ht in
/-- The same volume factor works for arbitrary original AE measurable
nonnegative scalar functions. No smoothness or separately chosen
measurable representative becomes a contract input. -/
theorem actualTranslatedNormalBase_lintegral_ae_uniform :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (f : ASDGeometry.Complement S.completion → ℝ≥0∞), AEMeasurable f S.measure →
      (∫⁻ z in Q, f (nativeTranslatedCoverBase S side anchor c hc q₀ s z)) ≤
        L * ∫⁻ q, f q ∂S.measure := by
  obtain ⟨L,hL,hbound⟩ := actualTranslatedNormalBase_map_le_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  refine ⟨L,hL,?_⟩
  intro c hc f hf
  have hF := actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc
  have hac := Measure.absolutelyContinuous_of_le_smul (hbound c hc)
  rw [← lintegral_map' (hf.mono_ac hac) hF]
  exact (lintegral_mono' (hbound c hc) le_rfl).trans_eq (lintegral_smul_measure L f)

#print axioms actualTranslatedNormalBase_aemeasurable
#print axioms actualTranslatedNormalBase_map_le_uniform
#print axioms actualTranslatedNormalBase_ae_comp
#print axioms actualTranslatedNormalBase_aestronglyMeasurable_comp
#print axioms actualTranslatedNormalBase_lintegral_ae_uniform

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalAEPullback
end
