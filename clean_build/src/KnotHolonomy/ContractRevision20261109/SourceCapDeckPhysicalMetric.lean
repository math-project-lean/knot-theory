import KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckPeriod
import KnotHolonomy.ContractRevision20261109.SourceActualCapGlobalMetric

/-! Literal preservation of the original common collar map and its metric
by every actual positive deck iterate. All derivative equalities here are
on the puncture; no q_n derivative at its zero is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapDeckPhysicalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceCapBranchedCarrier
open SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension SourceCapAmbientSphereMetric
open SourceCapMatchedCollarMetric SourceCapCoherentNativeMetric SourceCapMetricOpenRestriction
open SourceCapAmbientNativeMetric SourceCapBranchedTopology SourceMetricPullbackCalculus

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capFilledPositiveDeck_puncture_iff (z : CapFilledCarrier x d n) :
    capFilledPositiveDeck x d n z∈range (capCoverInclusion x d n) ↔ z∈range (capCoverInclusion x d n) := by
  cases z with
  | inl e => exact ⟨fun _ => ⟨e,rfl⟩,fun _ => ⟨capPositiveDeck x d n e,rfl⟩⟩
  | inr p => rfl

theorem capFilledPositiveDeck_common_iff (z : CapFilledCarrier x d n) :
    capFilledPositiveDeck x d n z∈capPuncturedSphereOpen x d n ↔ z∈capPuncturedSphereOpen x d n := by
  change (_∈range (capCoverInclusion x d n) ∧ _) ↔ (_∈range (capCoverInclusion x d n) ∧ _)
  simp only [Set.mem_setOf_eq,capFilledPositiveDeck_puncture_iff,capFilledPositiveDeck_projection]

theorem capExtendedSphereProduct_positiveDeck (k : Circle) (z : CapFilledCarrier x d n) :
    capExtendedSphereProduct x d n hn k (capFilledPositiveDeck x d n z)=capExtendedSphereProduct x d n hn k z := by
  classical
  by_cases hz : z∈capPuncturedSphereOpen x d n
  · have hD := (capFilledPositiveDeck_common_iff x d n z).mpr hz
    rw [capExtendedSphereProduct,dif_pos hD,capExtendedSphereProduct,dif_pos hz]
    apply Prod.ext
    · apply Subtype.ext
      change ((SourceActualCapSphereCollar.capSphereCollar x d).symm
        (capBranchedProjection x d n (capFilledPositiveDeck x d n z)).val).1=_
      rw [capFilledPositiveDeck_projection]
      rfl
    · apply Subtype.ext
      change 2+((SourceActualCapSphereCollar.capSphereCollar x d).symm
        (capBranchedProjection x d n (capFilledPositiveDeck x d n z)).val).2=_
      rw [capFilledPositiveDeck_projection]
      rfl
  · have hD : capFilledPositiveDeck x d n z∉capPuncturedSphereOpen x d n :=
      fun h => hz ((capFilledPositiveDeck_common_iff x d n z).mp h)
    rw [capExtendedSphereProduct,dif_neg hD,capExtendedSphereProduct,dif_neg hz]

theorem capFilledPositiveDeck_iterate_common_iff (m : ℕ) (z : CapFilledCarrier x d n) :
    (capFilledPositiveDeck x d n)^[m] z∈capPuncturedSphereOpen x d n ↔ z∈capPuncturedSphereOpen x d n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',capFilledPositiveDeck_common_iff,ih]

variable {omega : ℝ} (S : ASDSetup.Raw d.disk n omega)

theorem capExtendedSpherePhysical_iterate (k : Circle) (m : ℕ) (z : CapFilledCarrier x d n) :
    capExtendedSpherePhysical x d n hn S k ((capFilledPositiveDeck x d n)^[m] z)=
      capExtendedSpherePhysical x d n hn S k z := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      change nativeProductEndPoint S.completion true
        (capExtendedSphereProduct x d n hn k (capFilledPositiveDeck x d n _))=_
      rw [capExtendedSphereProduct_positiveDeck]
      exact ih

theorem capMatchedCollar_puncture_common (z : CapFilledCarrier x d n)
    (hz : z∈capMatchedCollarOpen x d n hn) (hc : z∈range (capCoverInclusion x d n)) :
    z∈capPuncturedSphereOpen x d n := by
  rcases hz with hN | hP
  · obtain ⟨i,hi⟩ := (capNativeMetricUnion_mem x d n hn z).mp hN
    let U := capAmbientMetricWindow x d n hn i.1 i.2 ⊓
      (⟨range (capCoverInclusion x d n),capCoverInclusion_range_isOpen x d n⟩ :
        TopologicalSpace.Opens (CapFilledCarrier x d n))
    exact (capOpenToSphere x d n hn i.1 i.2 U (fun a => a.property.1)
      (fun a => a.property.2) ⟨z,hi,hc⟩).property
  · exact hP

theorem capAmbientSphereTensor_iterate (k : Circle) (m : ℕ) (z : CapFilledCarrier x d n)
    (hz : z∈capPuncturedSphereOpen x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ u v : TangentSpace (𝓡∂ 4) z,
    capAmbientSphereTensor x d n hn S k ((capFilledPositiveDeck x d n)^[m] z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[m]) z u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((capFilledPositiveDeck x d n)^[m]) z v)=
      capAmbientSphereTensor x d n hn S k z u v := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro u v
  let D := (capFilledPositiveDeck x d n)^[m]
  let F := capExtendedSpherePhysical x d n hn S k
  have hDz : D z∈capPuncturedSphereOpen x d n :=
    (capFilledPositiveDeck_iterate_common_iff x d n m z).mpr hz
  have hD := (capFilledPositiveDeck_iterate_smooth x d n hn m z).mdifferentiableAt (by simp)
  have hF := ((capExtendedSpherePhysical_smoothOn x d n hn S k (D z) hDz).contMDiffAt
    ((capPuncturedSphereOpen x d n).isOpen.mem_nhds hDz)).mdifferentiableAt (by simp)
  have he : F ∘ D=F := funext (capExtendedSpherePhysical_iterate x d n hn S k m)
  rw [capAmbientSphereTensor_apply,capAmbientSphereTensor_apply]
  exact (metric_pullback_comp (𝓡∂ 4) (𝓡∂ 4) (𝓡 4) D F S.metricData.metric.tensor z hD hF u v).symm.trans
    (metric_pullback_congr (𝓡∂ 4) (𝓡 4) (F ∘ D) F he S.metricData.metric.tensor z u v)

#print axioms capExtendedSpherePhysical_iterate
#print axioms capAmbientSphereTensor_iterate
end KnotHolonomy.ContractRevision20261109.SourceCapDeckPhysicalMetric
