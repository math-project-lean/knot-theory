import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalCoreLimit

/-!
The fixed actual end transport acts on the SAME canonical weak tensor
family of the original unweighted completion. All orders use one given
original core sequence, one baseline frame, and the original B/LC.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeNormalCoverAlmostEverywhere
open NativeCovariantCalculus NativeOriginalOrbifoldJetPropagation
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open ActualTranslatedNormalTensorJet ActualTranslatedNormalIteratedJets
open ActualTranslatedNormalCoreLimit ActualTranslatedNormalAEPullback

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

/-- Exactly the already fixed original canonical weak tensor family. -/
def actualCanonicalWeakTensorJet (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)) :
    CovariantTensor S.bundle (tensorRank p j.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k v).val j

theorem actualCanonicalWeakTensorJet_coefficient (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)) :
    nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualCanonicalWeakTensorJet S hS p k v j) =
      (v.val j : ASDGeometry.Complement S.completion → _) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k v j

theorem actualCanonicalWeakTensorJet_core_tendsto (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b N)) atTop (𝓝 v.val))
    (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    Tendsto (fun N => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 (b N).val.val (b N).val.property.1 j.val).val -
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (actualCanonicalWeakTensorJet S hS p k v j)) 2 S.measure) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hconv := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint p k b v.val hb j
  simp only [actualCanonicalWeakTensorJet_coefficient]
  simpa only [nativeTensorCoefficient,
    KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq]
    using hconv

/-- Fixed physical family, then fixed actual end transport; there is no
new weak family or chart-dependent physical representative. -/
def actualTranslatedCanonicalWeakJet
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)) :=
  actualTranslatedNormalTensor S side anchor c hc q₀ s (actualCanonicalWeakTensorJet S hS p k v j)

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hQ hsub hend ht in
theorem actualTranslatedCanonicalWeakJet_aestronglyMeasurable
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)) :
    AEStronglyMeasurable (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j)
      (volume.restrict Q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨b,hb⟩ := sobolev_core_sequence S p k v
  exact actualTranslatedNormalTensor_aestronglyMeasurable_of_limit S hS
    side anchor q₀ s Q hQ hsub hend ht c hc
    (fun N => (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 (b N).val.val (b N).val.property.1 j.val).val)
    (actualCanonicalWeakTensorJet S hS p k v j)
    (fun N => (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 (b N).val.val (b N).val.property.1 j.val).property)
    (actualCanonicalWeakTensorJet_core_tendsto S hS p k v b hb j)

include hQ hsub hend ht in
/-- A genuine original completion supplier: one finite constant is fixed
before the outward shift, before the completed tensor, and before its
jet order j<=k. This includes the SAME H2 family j=0,1,2. -/
theorem actualTranslatedCanonicalWeakJet_L2_uniform (p k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)),
      MemLp (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j)
        2 (volume.restrict Q) ∧
      eLpNorm (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j)
        2 (volume.restrict Q) ≤ C * ‖v.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hb (j : Fin (k+1)) := actualTranslatedNormalTensor_compact_L2_bound S hS
    side anchor q₀ s Q hQ hsub hend ht (tensorRank p j.val)
  choose C hC hbound using hb
  refine ⟨∑ j, C j,ENNReal.sum_lt_top.mpr (fun j _ => hC j),?_⟩
  intro c hc v j
  have hm := actualTranslatedCanonicalWeakJet_aestronglyMeasurable S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v j
  have hphys : MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualCanonicalWeakTensorJet S hS p k v j)) 2 S.measure := by
    rw [actualCanonicalWeakTensorJet_coefficient]
    exact Lp.memLp (v.val j)
  have hbnd := hbound j c hc (actualCanonicalWeakTensorJet S hS p k v j) hm hphys.aestronglyMeasurable
  have hn : eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualCanonicalWeakTensorJet S hS p k v j)) 2 S.measure ≤ ‖v.val‖ₑ := by
    rw [actualCanonicalWeakTensorJet_coefficient,← Lp.enorm_def]
    exact PiLp.enorm_apply_le v.val j
  exact ⟨hbnd.trans_lt (ENNReal.mul_lt_top (hC j) hphys),
    hbnd.trans (mul_le_mul (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
      hn bot_le bot_le)⟩

include hQ hsub hend ht in
/-- All compact translated jet limits use ONE specified original whole
jet core sequence. No subsequence, chart or shift changes that sequence. -/
theorem actualTranslatedCanonicalWeakJet_core_L2_tendsto
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b N)) atTop (𝓝 v.val))
    (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    Tendsto (fun N => eLpNorm
      (actualTranslatedNormalTensor S side anchor c hc q₀ s
        (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 (b N).val.val (b N).val.property.1 j.val).val -
      actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j)
      2 (volume.restrict Q)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply actualTranslatedNormalTensor_tendsto_eLpNorm S hS
    side anchor q₀ s Q hQ hsub hend ht c hc _ _
    (fun N => (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 (b N).val.val (b N).val.property.1 j.val).property)
    _ _ (actualCanonicalWeakTensorJet_core_tendsto S hS p k v b hb j)
  · intro N
    simp only [nativeTensorCoefficient,
      KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq]
    exact (b N).val.property.2 j
  · rw [actualCanonicalWeakTensorJet_coefficient]
    exact Lp.memLp (v.val j)

include hQ hsub hend ht in
/-- The zero member is the SAME transported given physical tensor AE
on the full compact normal patch. The canonical family does not replace
the physical object or choose a new normal representative. -/
theorem actualTranslatedCanonicalWeakJet_zero_ae
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v T) :
    actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v 0 =ᵐ[volume.restrict Q]
      actualTranslatedNormalTensor S side anchor c hc q₀ s T := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hp : ∀ᵐ q ∂S.measure, actualCanonicalWeakTensorJet S hS p k v 0 q = T q := by
    filter_upwards [hT] with q hq
    apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric coefficientBasis
      (fun _ => 1) q (by norm_num) (actualCanonicalWeakTensorJet S hS p k v 0) T
    have hw := congrFun (actualCanonicalWeakTensorJet_coefficient S hS p k v 0) q
    have hq' : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q = v.val 0 q := by
      simpa only [nativeTensorCoefficient,zeroJet,one_smul] using hq
    exact hw.trans hq'.symm
  filter_upwards [actualTranslatedNormalBase_ae_comp S hS
    side anchor q₀ s Q hQ hsub hend ht c hc _ hp] with z hz
  dsimp only [actualTranslatedCanonicalWeakJet,actualTranslatedNormalTensor]
  rw [hz]

include hQ hsub hend ht in
theorem actualTranslatedNormalTensor_core_jet_ae
    (c : ℝ) (hc : 0 ≤ c) (p : ℕ) (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ),
    actualReferenceCoverTensorJet S hS s (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j
      =ᵐ[volume.restrict Q] actualTranslatedNormalTensor S side anchor c hc q₀ s
        (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j
  filter_upwards [ae_restrict_mem hQ.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz) hn⟩
  exact (actualTranslatedNormalTensor_jet_germ S hS side anchor c hc q₀ s
    T zz (hend zz hz) (ht zz hz) hT j).eq_of_nhds

include hQ hsub hend ht in
/-- The canonical weak family is the L2 limit of the literal iterated
normal covariant jets of ONE original core sequence, using the fixed
baseline B and LC. This is not merely convergence of unrelated tensors. -/
theorem actualTranslatedCanonicalWeakJet_actual_core_recursion_L2_tendsto
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b N)) atTop (𝓝 v.val))
    (j : Fin (k+1)) :
    Tendsto (fun N => eLpNorm
      (actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s (b N).val.val) j.val -
      actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j)
      2 (volume.restrict Q)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hconv := actualTranslatedCanonicalWeakJet_core_L2_tendsto S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v b hb j
  apply hconv.congr
  intro N
  exact eLpNorm_congr_ae ((actualTranslatedNormalTensor_core_jet_ae S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p (b N).val.val (b N).val.property.1 j.val).symm.sub
      Filter.EventuallyEq.rfl)

#print axioms actualTranslatedCanonicalWeakJet_L2_uniform
#print axioms actualTranslatedCanonicalWeakJet_core_L2_tendsto
#print axioms actualTranslatedCanonicalWeakJet_zero_ae
#print axioms actualTranslatedCanonicalWeakJet_actual_core_recursion_L2_tendsto
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakJets
end
