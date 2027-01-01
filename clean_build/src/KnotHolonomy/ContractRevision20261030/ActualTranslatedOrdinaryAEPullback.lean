import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryRestrictedEnergy

/-!
SOURCE_ONLY. No Lean/native execution or axiom audit.

The existing actual end-parameter measure comparison transports original
physical AE identities to a fixed compact ordinary baseline patch.  This
is the measure-class edge needed to identify the smooth pair output with
the SAME genuine target tensors after an outward translation.  It does
not build another completed-value readout space or require a stronger
pointwise equality of rough representatives.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryAEPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeOrdinaryEndParameterChart NativeEndTranslationMeasure NativeEndScalarIntegralBounds
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion (OriginalTensorSobolevModule)
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedOrdinaryRestrictedEnergy ActualCanonicalH0PhysicalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (Q : Set (Model 4))
  (hQ : IsCompact Q) (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)

include hQ hsub hend in
private theorem translatedBase_aemeasurable (c : ℝ) (hc : 0 ≤ c) :
    AEMeasurable (actualTranslatedOrdinaryBase S side anchor c hc q) (volume.restrict Q) := by
  have hcont : ContinuousOn (actualTranslatedOrdinaryBase S side anchor c hc q) Q := by
    intro z hz
    exact (actualTranslatedOrdinaryBase_contMDiffAt S side anchor c hc q z
      (hsub hz).1 (hend z hz)).continuousAt.continuousWithinAt
  exact hcont.aemeasurable hQ.measurableSet

include hS hQ hsub hend ht in
private theorem translatedBase_map_le :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c),
      (volume.restrict Q).map (actualTranslatedOrdinaryBase S side anchor c hc q) ≤ L • S.measure := by
  let e := nativeOrdinaryEndParameterChart S.completion side anchor q
  have hQe : Q ⊆ e.source := by
    intro z hz
    apply (nativeOrdinaryEndParameterChart_source_iff S.completion side anchor q z).mpr
    refine ⟨?_,hend z hz⟩
    simpa [extChartAt_target] using (hsub hz).1
  obtain ⟨L,hL,hbound⟩ := nativeTranslatedEndChart_compact_pullback_lintegral_le
    S.completion nu S.metricData hS.metric S.measure hS.volume side anchor e
    (nativeOrdinaryEndParameterChart_contMDiffOn S.completion side anchor q)
    (nativeOrdinaryEndParameterChart_symm_contMDiffOn S.completion side anchor q) Q hQ hQe
  have htime : ∀ z ∈ Q, 1 < (e z).val.2.val := by
    intro z hz
    rw [nativeOrdinaryEndParameterChart_time S.completion side anchor q z (hQe hz)]
    exact ht z hz
  refine ⟨L,hL,?_⟩
  intro c hc
  have hF := translatedBase_aemeasurable S side anchor q Q hQ hsub hend c hc
  apply Measure.le_iff.2
  intro A hA
  let H : ASDGeometry.Complement S.completion → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hH : Measurable H := measurable_const.indicator hA
  have hpull := hbound c hc Q hQ.measurableSet (Subset.rfl) htime H hH
  rw [← actualTranslatedOrdinaryBase_eq_native S side anchor q c hc] at hpull
  calc
    _ = ∫⁻ p, H p ∂(volume.restrict Q).map
        (actualTranslatedOrdinaryBase S side anchor c hc q) := (lintegral_indicator_one hA).symm
    _ = ∫⁻ z in Q, H (actualTranslatedOrdinaryBase S side anchor c hc q z) :=
      lintegral_map' hH.aemeasurable hF
    _ ≤ L * ∫⁻ p in actualTranslatedOrdinaryBase S side anchor c hc q '' Q, H p ∂S.measure := hpull
    _ ≤ L * ∫⁻ p, H p ∂S.measure :=
      _root_.mul_le_mul_right (setLIntegral_le_lintegral _ _) L
    _ = _ := by
      change L * (∫⁻ p, A.indicator 1 p ∂S.measure) = _
      rw [lintegral_indicator_one hA,Measure.smul_apply,smul_eq_mul]

include hS hQ hsub hend ht in
/-- The SAME original physical AE statement is pulled back to the
actual ordinary translated patch.  No stronger pointwise premise is
substituted for the original physical realization. -/
theorem actualTranslatedOrdinaryBase_ae_comp
    (c : ℝ) (hc : 0 ≤ c) (P : ASDGeometry.Complement S.completion → Prop)
    (hP : ∀ᵐ p ∂S.measure, P p) :
    ∀ᵐ z ∂volume.restrict Q, P (actualTranslatedOrdinaryBase S side anchor c hc q z) := by
  obtain ⟨L,hL,hbound⟩ := translatedBase_map_le S hS side anchor q Q hQ hsub hend ht
  have hac := Measure.absolutelyContinuous_of_le_smul (hbound c hc)
  exact ae_of_ae_map
    (translatedBase_aemeasurable S side anchor q Q hQ hsub hend c hc) (hac.ae_le hP)

include hS hQ hsub hend ht in
/-- Two actual physical realizations of the SAME original H0 element
remain AE identical after this actual translation.  The intended pair
output and genuine-core target use this exact common class. -/
theorem actualTranslatedOrdinaryTensor_physical_ae
    (c : ℝ) (hc : 0 ≤ c) (p : ℕ) (v : OriginalTensorSobolevModule S p 0)
    (A B : CovariantTensor S.bundle p)
    (hA : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v A)
    (hB : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v B) :
    actualTranslatedOrdinaryTensor S side anchor c hc q A =ᵐ[volume.restrict Q]
      actualTranslatedOrdinaryTensor S side anchor c hc q B := by
  have hphysical : ∀ᵐ a ∂S.measure, A a = B a := by
    filter_upwards [actualCanonicalH0_eq_physical_ae S hS p v A hA,
      actualCanonicalH0_eq_physical_ae S hS p v B hB] with a ha hb
    exact ha.symm.trans hb
  have he := actualTranslatedOrdinaryBase_ae_comp S hS side anchor q Q hQ hsub hend ht
    c hc (fun a => A a = B a) hphysical
  filter_upwards [he] with z hz
  unfold actualTranslatedOrdinaryTensor
  rw [hz]

#print axioms actualTranslatedOrdinaryBase_ae_comp
#print axioms actualTranslatedOrdinaryTensor_physical_ae
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryAEPullback
end
