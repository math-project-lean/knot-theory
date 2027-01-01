import KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverFourierSobolev
import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra

/-! Bounded restriction of each SAME original completed jet to a compact
part of its FULL normal cover. Linearity uses genuine almost-everywhere
Lp identities and the original physical tensor reconstruction. The axis
is included in the compact set; no compactness of the punctured physical
complement, new smoothness, or new norm estimate is assumed. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

abbrev ActualSobolev (degree k : ℕ) :=
  ↥(revisedSobolevSubmodule S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint degree k)

local instance coverTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

variable (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (P : Set (Model 4)) (hP : IsCompact P)
  (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (degree k : ℕ) (j : Fin (k+1))

include q₀ hP hsub

theorem canonicalCoverTensor_add_ae (v w : ActualSobolev S degree k) :
    canonicalCoverTensor S hS s degree k (v+w) j =ᵐ[volume.restrict P]
      canonicalCoverTensor S hS s degree k v j + canonicalCoverTensor S hS s degree k w j := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let W := fun v : ActualSobolev S degree k =>
    (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v).val j
  have hW (v : ActualSobolev S degree k) :
      weightedTensor AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W v) = v.val j :=
    originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v j
  have he : ∀ᵐ q ∂S.measure, W (v+w) q = W v q + W w q := by
    filter_upwards [Lp.coeFn_add (v.val j) (w.val j)] with q hq
    apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) q one_ne_zero (W (v+w)) (W v + W w)
    rw [weightedTensor_add, hW (v+w), hW v, hW w]
    exact hq
  filter_upwards [nativeNormalCover_ae_compact S hS q₀ s P hP hsub _ he] with z hz
  obtain ⟨hz,he⟩ := hz
  apply ContinuousMultilinearMap.ext
  intro b
  change nativeNormalTensorPullback S s (W (v+w)) z b =
    nativeNormalTensorPullback S s (W v) z b + nativeNormalTensorPullback S s (W w) z b
  rw [nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,
    nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,
    nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,he]
  simp only [ContinuousMultilinearMap.add_apply,map_add]

theorem canonicalCoverTensor_smul_ae (c : ℝ) (v : ActualSobolev S degree k) :
    canonicalCoverTensor S hS s degree k (c • v) j =ᵐ[volume.restrict P]
      c • canonicalCoverTensor S hS s degree k v j := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let W := fun v : ActualSobolev S degree k =>
    (originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v).val j
  have hW (v : ActualSobolev S degree k) :
      weightedTensor AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W v) = v.val j :=
    originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v j
  have he : ∀ᵐ q ∂S.measure, W (c • v) q = c • W v q := by
    filter_upwards [Lp.coeFn_smul c (v.val j)] with q hq
    apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) q one_ne_zero (W (c • v)) (c • W v)
    rw [weightedTensor_smul,hW (c • v),hW v]
    exact hq
  filter_upwards [nativeNormalCover_ae_compact S hS q₀ s P hP hsub _ he] with z hz
  obtain ⟨hz,he⟩ := hz
  apply ContinuousMultilinearMap.ext
  intro b
  change nativeNormalTensorPullback S s (W (c • v)) z b =
    c • nativeNormalTensorPullback S s (W v) z b
  rw [nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,
    nativeNormalTensorPullback_offAxis S s _ ⟨z,hz⟩,he]
  simp only [ContinuousMultilinearMap.smul_apply,map_smul]

def actualCoverJetLp (v : ActualSobolev S degree k) :
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4)
      AdjointModel) 2 (volume.restrict P) :=
  (canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k v j).toLp
    (canonicalCoverTensor S hS s degree k v j)

theorem actualCoverJetLp_ae (v : ActualSobolev S degree k) :
    (actualCoverJetLp S hS q₀ s P hP hsub degree k j v : Model 4 → _) =ᵐ[volume.restrict P]
      canonicalCoverTensor S hS s degree k v j := MemLp.coeFn_toLp _

def actualCoverJetLinear : ActualSobolev S degree k →ₗ[ℝ]
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4)
      AdjointModel) 2 (volume.restrict P) where
  toFun := actualCoverJetLp S hS q₀ s P hP hsub degree k j
  map_add' v w := by
    apply Lp.ext
    filter_upwards [actualCoverJetLp_ae S hS q₀ s P hP hsub degree k j (v+w),
      actualCoverJetLp_ae S hS q₀ s P hP hsub degree k j v,
      actualCoverJetLp_ae S hS q₀ s P hP hsub degree k j w,
      canonicalCoverTensor_add_ae S hS q₀ s P hP hsub degree k j v w,
      Lp.coeFn_add (actualCoverJetLp S hS q₀ s P hP hsub degree k j v)
        (actualCoverJetLp S hS q₀ s P hP hsub degree k j w)] with z hvw hv hw hadd hlp
    simp only [Pi.add_apply] at hadd hlp
    rw [hvw,hlp,hv,hw]
    exact hadd
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [actualCoverJetLp_ae S hS q₀ s P hP hsub degree k j (c • v),
      actualCoverJetLp_ae S hS q₀ s P hP hsub degree k j v,
      canonicalCoverTensor_smul_ae S hS q₀ s P hP hsub degree k j c v,
      Lp.coeFn_smul c (actualCoverJetLp S hS q₀ s P hP hsub degree k j v)]
      with z hcv hv hsmul hlp
    simp only [Pi.smul_apply] at hsmul hlp
    change (actualCoverJetLp S hS q₀ s P hP hsub degree k j (c • v) : Model 4 → _) z = _
    simp only [RingHom.id_apply]
    rw [hcv,hlp,hv]
    exact hsmul

theorem actualCoverJetLinear_exists_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ActualSobolev S degree k,
      ‖actualCoverJetLinear S hS q₀ s P hP hsub degree k j v‖ ≤ C * ‖v‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := actualNormalCoverTensor_compact_L2_bound S hS q₀ s P hP hsub
    (tensorRank degree j.val)
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro v
  let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v
  have hW := originalSobolev_canonicalWeakWitness_weighted S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume degree k v j
  have hb := hbound (W.val j) (canonicalCoverTensor S hS s degree k v j)
    (canonicalCoverTensor_memLp S hS q₀ s P hP hsub degree k v j).aestronglyMeasurable
    (nativeNormalTensorPullback_offAxis S s (W.val j))
    ((W.property.2.2 j).aestronglyMeasurable.restrict)
  have hg := hb.trans (_root_.mul_le_mul_right
    (eLpNorm_mono_measure _ Measure.restrict_le_self) C)
  change _ ≤ C * eLpNorm (weightedTensor AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (W.val j)) 2 S.measure at hg
  rw [hW] at hg
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne (Lp.memLp (v.val j)).ne) hg
  change ‖actualCoverJetLp S hS q₀ s P hP hsub degree k j v‖ ≤ _
  rw [actualCoverJetLp,Lp.norm_toLp]
  calc
    _ ≤ C.toReal * ‖v.val j‖ := by simpa only [ENNReal.toReal_mul,Lp.norm_def] using hr
    _ ≤ C.toReal * ‖v‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v.val j) ENNReal.toReal_nonneg

def actualCoverJetMap : ActualSobolev S degree k →L[ℝ]
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4)
      AdjointModel) 2 (volume.restrict P) :=
  (actualCoverJetLinear S hS q₀ s P hP hsub degree k j).mkContinuous
    (Classical.choose (actualCoverJetLinear_exists_bound S hS q₀ s P hP hsub degree k j))
    (Classical.choose_spec (actualCoverJetLinear_exists_bound S hS q₀ s P hP hsub degree k j)).2

theorem actualCoverJetMap_ae (v : ActualSobolev S degree k) :
    (actualCoverJetMap S hS q₀ s P hP hsub degree k j v : Model 4 → _) =ᵐ[volume.restrict P]
      canonicalCoverTensor S hS s degree k v j :=
  actualCoverJetLp_ae S hS q₀ s P hP hsub degree k j v

#print axioms canonicalCoverTensor_add_ae
#print axioms canonicalCoverTensor_smul_ae
#print axioms actualCoverJetLinear_exists_bound
#print axioms actualCoverJetMap_ae

end KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
end
