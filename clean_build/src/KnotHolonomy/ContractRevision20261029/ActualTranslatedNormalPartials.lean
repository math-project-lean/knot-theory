import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakJets

/-!
Ordinary partials of the SAME transported original core jets converge to
the literal B/Gamma expression of the SAME canonical adjacent jets. The
bound is supplied by the fixed original baseline B and LC before every
outward shift, original completed tensor, and coordinate index.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeNormalCoverAlmostEverywhere
open NativeCovariantCalculus NativeOriginalOrbifoldJetPropagation
open NativeModelCovariantPartials NativeModelCovariantPartialLp
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open ActualTranslatedNormalTensorJet ActualTranslatedNormalIteratedJets
open ActualTranslatedNormalCoreLimit ActualTranslatedNormalWeakJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

def actualTranslatedCoreJet
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (p k : ℕ)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : ℕ) :=
  actualReferenceCoverTensorJet S hS s
    (actualTranslatedNormalTensor S side anchor c hc q₀ s a.val.val) j

def actualTranslatedCoreJetPartial
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (p k : ℕ)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : ℕ)
    (i : Fin 4) (index : Fin (tensorRank p j) → Fin 4) (z : Model 4) : AdjointModel :=
  fderiv ℝ (actualModelTensorCoefficient
    (actualTranslatedCoreJet S hS side anchor c hc q₀ s p k a j) index) z
      (EuclideanSpace.basisFun (Fin 4) ℝ i)

/-- The expression is completely fixed by the SAME adjacent canonical
jets and SAME original B/LC, rather than a separately chosen derivative. -/
def actualTranslatedCanonicalPartial
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin k)
    (i : Fin 4) (index : Fin (tensorRank p j.val) → Fin 4) : Model 4 → AdjointModel :=
  actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s)
    (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.castSucc)
    (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.succ) i index

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hQ hsub hend ht in
theorem actualTranslatedCoreJet_memLp
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1)) :
    MemLp (actualTranslatedCoreJet S hS side anchor c hc q₀ s p k a j.val)
      2 (volume.restrict Q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let T := nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 a.val.val a.val.property.1 j.val
  have hphys : MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T.val)
      2 S.measure := by
    simp only [T,nativeTensorCoefficient,
      KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq]
    exact a.val.property.2 j
  have hm := actualTranslatedNormalTensor_smooth_aestronglyMeasurable S
    side anchor q₀ s Q hQ hsub hend c hc T.val T.property
  obtain ⟨C,hC,hbound⟩ := actualTranslatedNormalTensor_compact_L2_bound S hS
    side anchor q₀ s Q hQ hsub hend ht (tensorRank p j.val)
  have hmem : MemLp (actualTranslatedNormalTensor S side anchor c hc q₀ s T.val)
      2 (volume.restrict Q) :=
    (hbound c hc T.val hm hphys.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC hphys)
  exact (memLp_congr_ae (actualTranslatedNormalTensor_core_jet_ae S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p a.val.val a.val.property.1 j.val)).mpr hmem

include hQ hsub hend ht in
theorem actualTranslatedCoreJetPartial_ae
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : ℕ)
    (i : Fin 4) (index : Fin (tensorRank p j) → Fin 4) :
    actualTranslatedCoreJetPartial S hS side anchor c hc q₀ s p k a j i index
      =ᵐ[volume.restrict Q]
    actualModelPartialCoefficient (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s)
      (actualTranslatedCoreJet S hS side anchor c hc q₀ s p k a j)
      (actualTranslatedCoreJet S hS side anchor c hc q₀ s p k a (j+1)) i index := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  filter_upwards [ae_restrict_mem hQ.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz) hn⟩
  have hf := actualTranslatedNormalTensor_jet_contDiffAt S hS side anchor c hc q₀ s
    a.val.val zz (hend zz hz) (ht zz hz) a.val.property.1 j
  exact actualModelTensorCoefficient_partial_eq (actualAtlasCoverSmoothMetric S hS s)
    (referenceCoverCoefficients S hS s) _ z (hf.differentiableAt (by simp)) i index

include hQ hsub hend ht in
/-- The ordinary partial formula of each original weak jet is bounded
by the SAME original whole-jet norm. The constant is derived before all
translations, completed values, adjacent orders and coordinate indices. -/
theorem actualTranslatedCanonicalPartial_L2_uniform (p k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
      (j : Fin k) (i : Fin 4) (index : Fin (tensorRank p j.val) → Fin 4),
      MemLp (actualTranslatedCanonicalPartial S hS side anchor c hc q₀ s p k v j i index)
        2 (volume.restrict Q) ∧
      eLpNorm (actualTranslatedCanonicalPartial S hS side anchor c hc q₀ s p k v j i index)
        2 (volume.restrict Q) ≤ C * ‖v.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨A,hA,hjets⟩ := actualTranslatedCanonicalWeakJet_L2_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht p k
  have hb (j : Fin k) := actualModelPartialCoefficient_compact_L2_bound
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ (referenceCoverCoefficients_condition S hS s).1.continuousOn Q hQ hsub
    (tensorRank p j.val)
  choose B hB hbound using hb
  let C : ℝ≥0∞ := ∑ j : Fin k, B j * (A+A)
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr (fun j _ =>
    ENNReal.mul_lt_top (hB j) (ENNReal.add_lt_top.mpr ⟨hA,hA⟩))
  refine ⟨C,hC,?_⟩
  intro c hc v j i index
  have hf := hjets c hc v j.castSucc
  have hd := hjets c hc v j.succ
  have h := hbound j _ _ hf.1.aestronglyMeasurable hd.1.aestronglyMeasurable i index
  refine ⟨h.trans_lt (ENNReal.mul_lt_top (hB j) (ENNReal.add_lt_top.mpr ⟨hd.1,hf.1⟩)),?_⟩
  calc
    _ ≤ B j * (A*‖v.val‖ₑ + A*‖v.val‖ₑ) :=
      h.trans (mul_le_mul' le_rfl (add_le_add hd.2 hf.2))
    _ = (B j*(A+A))*‖v.val‖ₑ := by rw [mul_assoc,add_mul]
    _ ≤ C*‖v.val‖ₑ := mul_le_mul' (show B j*(A+A) ≤ ∑ l : Fin k, B l*(A+A) from
      Finset.single_le_sum (f := fun l : Fin k => B l*(A+A))
        (fun _ _ => bot_le) (Finset.mem_univ j)) le_rfl

include hQ hsub hend ht in
/-- The SAME core's actual Frechet partials converge to the fixed
adjacent-jet formula, including all compact sets crossing the null axis.
The full weak test identity is a separate axis-removal step. -/
theorem actualTranslatedCanonicalPartial_core_L2_tendsto
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (b N)) atTop (𝓝 v.val))
    (j : Fin k) (i : Fin 4) (index : Fin (tensorRank p j.val) → Fin 4) :
    Tendsto (fun N => eLpNorm
      (actualTranslatedCoreJetPartial S hS side anchor c hc q₀ s p k (b N) j.val i index -
        actualTranslatedCanonicalPartial S hS side anchor c hc q₀ s p k v j i index)
      2 (volume.restrict Q)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hzero := actualTranslatedCanonicalWeakJet_actual_core_recursion_L2_tendsto S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v b hb j.castSucc
  have hnext := actualTranslatedCanonicalWeakJet_actual_core_recursion_L2_tendsto S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v b hb j.succ
  have hf := actualTranslatedCanonicalWeakJet_aestronglyMeasurable S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v j.castSucc
  have hdf := actualTranslatedCanonicalWeakJet_aestronglyMeasurable S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k v j.succ
  have hpartial := actualModelPartialCoefficient_tendsto_L2
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ (referenceCoverCoefficients_condition S hS s).1.continuousOn Q hQ hsub
    (fun N => actualTranslatedCoreJet S hS side anchor c hc q₀ s p k (b N) j.val)
    (fun N => actualTranslatedCoreJet S hS side anchor c hc q₀ s p k (b N) (j.val+1))
    (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.castSucc)
    (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.succ)
    (fun N => (actualTranslatedCoreJet_memLp S hS
      side anchor q₀ s Q hQ hsub hend ht c hc p k (b N) j.castSucc).aestronglyMeasurable)
    (fun N => (actualTranslatedCoreJet_memLp S hS
      side anchor q₀ s Q hQ hsub hend ht c hc p k (b N) j.succ).aestronglyMeasurable)
    hf hdf hzero hnext i index
  apply hpartial.congr
  intro N
  exact eLpNorm_congr_ae ((actualTranslatedCoreJetPartial_ae S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k (b N) j.val i index).symm.sub
      Filter.EventuallyEq.rfl)

#print axioms actualTranslatedCanonicalPartial_L2_uniform
#print axioms actualTranslatedCanonicalPartial_core_L2_tendsto
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalPartials
end
