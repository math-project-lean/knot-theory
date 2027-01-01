import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalPartials

/-!
Actual full-source weak partials of the SAME translated canonical weak
jets. The original codimension-two cutoff and its proved vanishing
boundary term remove the original axis from compact tests. No full-axis
smooth extension, extra weak derivative, or independent normal family is
given as input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakPartials
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverAlmostEverywhere
open NativeNormalAxisCutoff NativeNormalAxisBoundary NativeNormalAxisWeakExtension

/-- Local use of the original proved axis cutoff, integral limit and
boundary vanishing. The original function and its derivative are only
required on the actual open patch containing the compact test. -/
theorem actualNormalAxis_local_partial_test_identity
    (U : Set (Model 4)) (hU : IsOpen U) (f g : Model 4 → ℝ) (v : Model 4)
    (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    (hsmooth : ∀ z ∈ U, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hder : ∀ z ∈ U, ASDGeometry.normalProjection z ≠ 0 → g z = fderiv ℝ f z v)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupp : HasCompactSupport test) (hsub : tsupport test ⊆ U) :
    (∫ z, g z * test z) = -(∫ z, f z * fderiv ℝ test z v) := by
  let r : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hr : ∀ n, 0 < r n := fun n => pow_pos (by norm_num) n
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let χ : ℕ → Model 4 → ℝ := fun n => nativeNormalAxisCutoff (r n)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := nativeNormalAxisCutoff_contDiff (r n)
  have htd : Continuous (fun z => fderiv ℝ test z v) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have htdzero : ∀ z, z ∉ tsupport test → fderiv ℝ test z v = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hIg : Integrable (fun z => g z * test z) :=
    nativeLocalL2_testPairing_integrable U g hg (tsupport test) hsupp
      hsub test htest.continuous.continuousOn htestzero
  have hIf : Integrable (fun z => f z * fderiv ℝ test z v) :=
    nativeLocalL2_testPairing_integrable U f hf (tsupport test) hsupp
      hsub (fun z => fderiv ℝ test z v) htd.continuousOn htdzero
  have hIb (n : ℕ) : Integrable (fun z => f z * fderiv ℝ (χ n) z v * test z) := by
    have hd : Continuous (fun z => fderiv ℝ (χ n) z v * test z) :=
      (((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const).mul htest.continuous
    have hi := nativeLocalL2_testPairing_integrable U f hf (tsupport test) hsupp
      hsub (fun z => fderiv ℝ (χ n) z v * test z) hd.continuousOn
      (fun z hz => by rw [htestzero z hz,mul_zero])
    simpa only [mul_assoc] using hi
  have hIm (n : ℕ) : Integrable (fun z => χ n z * f z * fderiv ℝ test z v) := by
    have hd : Continuous (fun z => χ n z * fderiv ℝ test z v) := (hχ n).continuous.mul htd
    have hi := nativeLocalL2_testPairing_integrable U f hf (tsupport test) hsupp
      hsub (fun z => χ n z * fderiv ℝ test z v) hd.continuousOn
      (fun z hz => by rw [htdzero z hz,mul_zero])
    apply hi.congr
    exact Eventually.of_forall (fun z => by ring)
  have hidentity (n : ℕ) :
      (∫ z, χ n z * g z * test z) =
        -(∫ z, f z * fderiv ℝ (χ n) z v * test z) -
          (∫ z, χ n z * f z * fderiv ℝ test z v) := by
    have htχ : ContDiff ℝ ∞ (fun z => χ n z * test z) := (hχ n).mul htest
    have hsχ : HasCompactSupport (fun z => χ n z * test z) := hsupp.mul_left
    let V := U ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0}
    have hV : IsOpen V := hU.inter
      ((isOpen_ne (x := (0 : Model 2))).preimage ASDGeometry.normalProjection.continuous)
    have hfV : ContDiffOn ℝ ∞ f V := fun z hz => (hsmooth z hz.1 hz.2).contDiffWithinAt
    have hsV : tsupport (fun z => χ n z * test z) ⊆ V :=
      subset_inter (tsupport_mul_subset_right.trans hsub)
        (nativeNormalAxisCutoff_test_support (r n) (hr n) test)
    have hIBP := nativeLocalSmooth_partial_test_identity V hV f hfV v
      (fun z => χ n z * test z) htχ hsχ hsV
    have hprod (z : Model 4) : fderiv ℝ (fun y => χ n y * test y) z v =
        fderiv ℝ (χ n) z v * test z + χ n z * fderiv ℝ test z v := by
      rw [fderiv_fun_mul ((hχ n).differentiable (by simp) z)
        (htest.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    calc
      _ = ∫ z, fderiv ℝ f z v * (χ n z * test z) := by
        apply integral_congr_ae
        filter_upwards [actualNormalProjection_ne_zero_ae] with z hz
        by_cases hzU : z ∈ U
        · rw [hder z hzU hz]
          ring
        · have htz : test z = 0 := htestzero z (fun h => hzU (hsub h))
          simp only [htz,mul_zero]
      _ = -(∫ z, f z * fderiv ℝ (fun y => χ n y * test y) z v) := hIBP
      _ = -((∫ z, f z * fderiv ℝ (χ n) z v * test z) +
          (∫ z, χ n z * f z * fderiv ℝ test z v)) := by
        congr 1
        rw [← integral_add (hIb n) (hIm n)]
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by
          dsimp only
          rw [hprod z]
          ring)
      _ = _ := by ring
  have hleft : Tendsto (fun n => ∫ z, χ n z * g z * test z) atTop
      (𝓝 (∫ z, g z * test z)) := by
    simpa only [χ,mul_assoc] using
      nativeNormalAxisCutoff_integral_tendsto (fun z => g z * test z) hIg r hr hlim
  have hmain : Tendsto (fun n => ∫ z, χ n z * f z * fderiv ℝ test z v) atTop
      (𝓝 (∫ z, f z * fderiv ℝ test z v)) := by
    simpa only [χ,mul_assoc] using nativeNormalAxisCutoff_integral_tendsto
      (fun z => f z * fderiv ℝ test z v) hIf r hr hlim
  have hboundary : Tendsto (fun n => ∫ z, f z * fderiv ℝ (χ n) z v * test z)
      atTop (𝓝 0) := nativeNormalAxisCutoff_compact_test_boundary_tendsto_zero
        test htest.continuous hsupp v f (hf _ hsupp hsub) r hr hlim
  have hright : Tendsto (fun n => ∫ z, χ n z * g z * test z) atTop
      (𝓝 (-(∫ z, f z * fderiv ℝ test z v))) := by
    have h := hboundary.neg.sub hmain
    simp only [neg_zero,zero_sub] at h
    exact h.congr' (Eventually.of_forall (fun n => (hidentity n).symm))
  exact tendsto_nhds_unique hleft hright

section Actual
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeModelCovariantPartials NativeModelCovariantPartialLp NativeModelScalarCoordinates
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open ActualTranslatedNormalTensorJet ActualTranslatedNormalIteratedJets
open ActualTranslatedNormalWeakJets ActualTranslatedNormalPartials

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

def actualTranslatedScalarJet
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :=
  nativeModelScalarTensorCoefficient coefficientBasis
    (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j) index out

def actualTranslatedScalarPartial
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualTranslatedCanonicalPartial S hS
    side anchor c hc q₀ s p k v j i index z) out

theorem actualTranslatedCoreJetPartial_memLp
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (a : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
    (j : Fin k) (i : Fin 4) (index : Fin (tensorRank p j.val) → Fin 4) :
    MemLp (actualTranslatedCoreJetPartial S hS side anchor c hc q₀ s p k a j.val i index)
      2 (volume.restrict Q) := by
  have hf := actualTranslatedCoreJet_memLp S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k a j.castSucc
  have hd := actualTranslatedCoreJet_memLp S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k a j.succ
  obtain ⟨C,hC,hbound⟩ := actualModelPartialCoefficient_compact_L2_bound
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    _ (referenceCoverCoefficients_condition S hS s).1.continuousOn Q hQ hsub
    (tensorRank p j.val)
  have hm := (hbound _ _ hf.aestronglyMeasurable hd.aestronglyMeasurable i index).trans_lt
    (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨hd,hf⟩))
  exact (memLp_congr_ae (actualTranslatedCoreJetPartial_ae S hS
    side anchor q₀ s Q hQ hsub hend ht c hc p k a j.val i index)).mpr hm

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ U → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ U → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hsub hend ht in
theorem actualTranslatedScalarJet_locallyL2
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k+1))
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 U (actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j index out) := by
  intro Q hQ hQU
  obtain ⟨C,hC,hbound⟩ := actualTranslatedCanonicalWeakJet_L2_uniform S hS
    side anchor q₀ s Q hQ (hQU.trans hsub)
    (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) p k
  exact nativeModelScalarTensorCoefficient_memLp coefficientBasis (volume.restrict Q)
    _ (hbound c hc v j).1 index out

include hsub hend ht in
theorem actualTranslatedScalarPartial_locallyL2
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    LocallyL2 U (actualTranslatedScalarPartial S hS side anchor c hc q₀ s p k v j i index out) := by
  intro Q hQ hQU
  obtain ⟨C,hC,hbound⟩ := actualTranslatedCanonicalPartial_L2_uniform S hS
    side anchor q₀ s Q hQ (hQU.trans hsub)
    (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) p k
  exact (hbound c hc v j i index).1.continuousLinearMap_comp
    (coefficientBasis.coord out).toContinuousLinearMap

include hU hsub hend ht in
/-- Actual weak differentiation on the FULL original normal patch,
including compact tests meeting the axis. The SAME original completion
and its fixed canonical family supply every value, derivative and limit. -/
theorem actualTranslatedScalarJet_test_identity
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin k) (i : Fin 4)
    (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hcompact : HasCompactSupport test) (hTU : tsupport test ⊆ U) :
    (∫ z, actualTranslatedScalarPartial S hS side anchor c hc q₀ s p k v j i index out z * test z) =
      -(∫ z, actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j.castSucc index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨b,hb⟩ := sobolev_core_sequence S p k v
  let FN := fun N => actualTranslatedCoreJet S hS side anchor c hc q₀ s p k (b N) j.val
  let fN := fun N => nativeModelScalarTensorCoefficient coefficientBasis (FN N) index out
  let gN := fun N z => coefficientBasis.repr
    (actualTranslatedCoreJetPartial S hS side anchor c hc q₀ s p k (b N) j.val i index z) out
  let f := actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j.castSucc index out
  let g := actualTranslatedScalarPartial S hS side anchor c hc q₀ s p k v j i index out
  let ei := EuclideanSpace.basisFun (Fin 4) ℝ i
  have hFN (N : ℕ) (z : Model 4) (hz : z ∈ U) (hn : ASDGeometry.normalProjection z ≠ 0) :
      ContDiffAt ℝ ∞ (FN N) z := by
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    exact actualTranslatedNormalTensor_jet_contDiffAt S hS side anchor c hc q₀ s
      (b N).val.val zz (hend zz hz) (ht zz hz) (b N).val.property.1 j.val
  have hfN (N : ℕ) : LocallyL2 U (fN N) := by
    intro Q hQ hQU
    exact nativeModelScalarTensorCoefficient_memLp coefficientBasis (volume.restrict Q) _
      (actualTranslatedCoreJet_memLp S hS side anchor q₀ s Q hQ (hQU.trans hsub)
        (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz))
        c hc p k (b N) j.castSucc) index out
  have hgN (N : ℕ) : LocallyL2 U (gN N) := by
    intro Q hQ hQU
    exact (actualTranslatedCoreJetPartial_memLp S hS
      side anchor q₀ s Q hQ (hQU.trans hsub)
      (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz))
      c hc p k (b N) j i index).continuousLinearMap_comp
        (coefficientBasis.coord out).toContinuousLinearMap
  have hf : LocallyL2 U f := actualTranslatedScalarJet_locallyL2 S hS
    side anchor q₀ s U hsub hend ht c hc p k v j.castSucc index out
  have hg : LocallyL2 U g := actualTranslatedScalarPartial_locallyL2 S hS
    side anchor q₀ s U hsub hend ht c hc p k v j i index out
  have hconvF (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
      Tendsto (fun N => eLpNorm (fN N-f) 2 (volume.restrict Q)) atTop (𝓝 0) := by
    exact nativeModelScalarTensorCoefficient_tendsto_L2 coefficientBasis (volume.restrict Q)
      FN (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v j.castSucc)
      (fun N => (actualTranslatedCoreJet_memLp S hS side anchor q₀ s Q hQ (hQU.trans hsub)
        (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz))
        c hc p k (b N) j.castSucc).aestronglyMeasurable)
      (actualTranslatedCanonicalWeakJet_aestronglyMeasurable S hS
        side anchor q₀ s Q hQ (hQU.trans hsub)
        (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) c hc p k v j.castSucc)
      (actualTranslatedCanonicalWeakJet_actual_core_recursion_L2_tendsto S hS
        side anchor q₀ s Q hQ (hQU.trans hsub)
        (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) c hc p k v b hb j.castSucc)
      index out
  have hconvG (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
      Tendsto (fun N => eLpNorm (gN N-g) 2 (volume.restrict Q)) atTop (𝓝 0) := by
    obtain ⟨C,hC,hbound⟩ := actualTranslatedCanonicalPartial_L2_uniform S hS
      side anchor q₀ s Q hQ (hQU.trans hsub)
      (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) p k
    exact nativeContinuousLinearMap_Lp_tendsto (volume.restrict Q) 2
      (coefficientBasis.coord out).toContinuousLinearMap atTop
      (fun N => actualTranslatedCoreJetPartial S hS side anchor c hc q₀ s p k (b N) j.val i index)
      (actualTranslatedCanonicalPartial S hS side anchor c hc q₀ s p k v j i index)
      (fun N => (actualTranslatedCoreJetPartial_memLp S hS
        side anchor q₀ s Q hQ (hQU.trans hsub)
        (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz))
        c hc p k (b N) j i index).aestronglyMeasurable)
      (hbound c hc v j i index).1.aestronglyMeasurable
      (actualTranslatedCanonicalPartial_core_L2_tendsto S hS
        side anchor q₀ s Q hQ (hQU.trans hsub)
        (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) c hc p k v b hb j i index)
  have hidentity (N : ℕ) : (∫ z, gN N z*test z) = -(∫ z, fN N z*fderiv ℝ test z ei) := by
    apply actualNormalAxis_local_partial_test_identity U hU (fN N) (gN N) ei (hfN N) (hgN N)
      _ _ test htest hcompact hTU
    · intro z hz hn
      exact (nativeModelScalarTensorProjection coefficientBasis index out).contDiff.contDiffAt.comp z
        (hFN N z hz hn)
    · intro z hz hn
      exact (nativeModelScalarTensorCoefficient_fderiv coefficientBasis (FN N) z
        ((hFN N z hz hn).differentiableAt (by simp)) i index out).symm
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hDtest : Continuous (fun z => fderiv ℝ test z ei) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDzero : ∀ z, z ∉ tsupport test → fderiv ℝ test z ei = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hleft := nativeLocalL2_testPairing_tendsto U gN g hgN hg hconvG
    (tsupport test) hcompact hTU test htest.continuous.continuousOn hzero
  have hright := nativeLocalL2_testPairing_tendsto U fN f hfN hf hconvF
    (tsupport test) hcompact hTU (fun z => fderiv ℝ test z ei) hDtest.continuousOn hDzero
  exact tendsto_nhds_unique hleft
    (hright.neg.congr' (Eventually.of_forall (fun N => (hidentity N).symm)))

#print axioms actualTranslatedScalarJet_locallyL2
#print axioms actualTranslatedScalarPartial_locallyL2
#print axioms actualTranslatedScalarJet_test_identity
end Actual

#print axioms actualNormalAxis_local_partial_test_identity
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakPartials
end
