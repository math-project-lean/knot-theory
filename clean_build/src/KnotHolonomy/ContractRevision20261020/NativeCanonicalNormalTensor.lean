import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorLp
import KnotHolonomy.ContractRevision20261020.NativeWeakJetClassReconstruction
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-! One literal normal-cover pullback of each original physical tensor.
Its values on the null axis are fixed once at zero. Actual normal-cover
measure transfer and actual tensor norm comparison identify limits with
this same function, before any Lp or regular representative is chosen. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeMetricCoordinates NativeNormalCoverTensorLp
open NativeNormalCoverAEPullback NativeNormalCoverCompactLp NativeNormalCoverAlmostEverywhere
open NativeNormalComplementChart NativeNormalCoverPhysicalIntegration

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeCanonicalNormalMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeCanonicalNormalBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The SAME original tensor, pulled back by the literal differential
and actual fiber isometry, with one fixed value on the null axis. -/
def nativeNormalTensorPullback {p : ℕ} (s : Completion.Surface d)
    (T : CovariantTensor S.bundle p) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  exact fun z => if hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart then
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hz⟩
    ((S.atlas.charts s).fiberIsometry zz).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((T (coverPoint nu (S.atlas.charts s).chart zz)).compContinuousLinearMap
        (fun _ => coverTangent nu (S.atlas.charts s).chart zz))
  else 0

theorem nativeNormalTensorPullback_offAxis {p : ℕ} (s : Completion.Surface d)
    (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin p → Model 4) :
    nativeNormalTensorPullback S s T z.val v = (S.atlas.charts s).fiberIsometry z
      (T (coverPoint nu (S.atlas.charts s).chart z)
        (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  classical
  dsimp only [nativeNormalTensorPullback]
  rw [dif_pos z.property]
  rfl

/-- Every canonical covering jet is fixed by the SAME original u.val
coordinate and the same literal physical coefficient reconstruction. -/
def nativeCanonicalCoverJet (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.JetSpace S.measure degree k) (j : Fin (k+1)) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeNormalTensorPullback S s
    (nativeJetClassTensorFamily AdjointModel (V := Fiber S.bundle) S.metricData.metric
      ASDDomains.coefficientBasis S.measure degree k u j)

theorem nativeCanonicalCoverJet_offAxis (s : Completion.Surface d) (degree k : ℕ)
    (u : ASDDomains.JetSpace S.measure degree k) (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (tensorRank degree j.val) → Model 4),
      nativeCanonicalCoverJet S s degree k u j z.val v = (S.atlas.charts s).fiberIsometry z
        ((nativeJetClassTensorFamily AdjointModel (V := Fiber S.bundle) S.metricData.metric
          ASDDomains.coefficientBasis S.measure degree k u j)
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro z v
  exact nativeNormalTensorPullback_offAxis S s _ z v

include hS in
/-- Pullback of an arbitrary actual physical a.e. predicate to a compact
FULL covering set. Off-axis membership itself is proved almost everywhere. -/
theorem nativeNormalCover_ae_compact
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (R : ASDGeometry.Complement S.completion → Prop) (hR : ∀ᵐ q ∂S.measure, R q) :
    ∀ᵐ z ∂volume.restrict P, ∃ hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      R (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩) := by
  have hchart := hS.atlasReduction.1 s
  have hsub' : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts s) := by
    simpa only [hchart] using hsub
  let C := actualCompactNormalCoordinates S.completion nu (S.metricData.normalCharts s) q₀ P
  have hC : MeasurableSet C :=
    actualCompactNormalCoordinates_measurable S.completion nu (S.metricData.normalCharts s) q₀ P hP
  have hCsub : C ⊆ (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀).source :=
    inter_subset_right
  have hpull := actualNormalCover_ae_comp S.completion nu hS.metric.1 S.metricData hS.metric.2.1
    S.measure hS.volume q₀ s C hC hCsub R (ae_restrict_of_ae hR)
  have hpullP : ∀ᵐ z ∂volume.restrict P,
      R (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀
        (ASDGeometry.normalUniformizingCoordinates nu z)) :=
    ae_mono (actualNormalCover_compact_restrict_le S.completion nu
      (S.metricData.normalCharts s) q₀ P hsub') hpull
  rw [← hchart] at hpullP
  filter_upwards [hpullP,ae_restrict_mem hP.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hzin hn
  let hza := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hsub hzin) hn
  refine ⟨hza,?_⟩
  rwa [actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ ⟨z,hza⟩] at hz

include hS in
/-- Pointwise convergence of the actual weighted tensors forces
convergence of their SAME covering tensors. No covering measurability
or smoothness premise is needed for this pointwise implication. -/
theorem nativeNormalCoverTensor_tendsto_of_weighted {ι : Type*} {l : Filter ι}
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P) (p : ℕ)
    (T : ι → CovariantTensor S.bundle p) (T₀ : CovariantTensor S.bundle p)
    (f : ι → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (f₀ : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ∀ N (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin p → Model 4),
      f N z.val v = (S.atlas.charts s).fiberIsometry z
        (T N (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (hf₀ : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Fin p → Model 4),
      f₀ z.val v = (S.atlas.charts s).fiberIsometry z
        (T₀ (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ P →
      Tendsto (fun N => weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) (T N) (coverPoint nu (S.atlas.charts s).chart z)) l
        (𝓝 (weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T₀ (coverPoint nu (S.atlas.charts s).chart z))) →
      Tendsto (fun N => f N z.val) l (𝓝 (f₀ z.val)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro z hz hconv
  obtain ⟨B,hB,hbound⟩ := actualNormalCoverTensor_compact_norm_bound S hS s P hP p
  have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hconv).const_mul B
  simp only [mul_zero] at hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm (fun _ => norm_nonneg _)
  intro N
  have heq : ∀ (zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), (f N-f₀) zz.val v = (S.atlas.charts s).fiberIsometry zz
        ((T N-T₀) (coverPoint nu (S.atlas.charts s).chart zz)
          (fun j => coverTangent nu (S.atlas.charts s).chart zz (v j))) := by
    intro zz v
    simp only [Pi.sub_apply,ContinuousMultilinearMap.sub_apply,hf N zz v,hf₀ zz v,map_sub]
  have h := hbound (T N-T₀) (f N-f₀) heq z hz
  simpa only [actualWeightedTensor_sub,Pi.sub_apply] using h

end KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
