import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFiniteCompatibility
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteContinuousPatch
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- ONE actual uniform positive-time flow on the ENTIRE original compact
boundary. It is constructed from original local native flows and proved
compact-overlap uniqueness, not given as a collar premise. Smooth inverse,
global collar embedding and the doubled atlas remain separate obligations. -/
theorem actualBoundary_global_native_flow (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∃ a : ℝ, 0 < a ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 a) ∧
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 a) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) ∧
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 a,
        actualBoundaryDefiningCandidate x d n hn (γ (b,t)) = t) := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  obtain ⟨P,t,V,L,hVL,hcover⟩ := actualBoundary_finite_native_flow_cover x d n hn
  obtain ⟨a,ha,hat,heq⟩ := actualBoundary_finite_flow_compatible x d n hn P t L
    (fun i => (hVL i).2.2.2.1) (fun i => (hVL i).2.2.2.2.1)
  have htime (i : actualBoundary x d n hn) (hi : i ∈ t) :
      Set.Ico 0 a ⊆ Set.Ico 0 (P i).time :=
    fun s hs => ⟨hs.1,lt_of_lt_of_le hs.2 (hat i hi)⟩
  have hbase (i : actualBoundary x d n hn) :
      actualBoundary x d n hn ∩ L i ⊆ (P i).domain ∩ actualBoundary x d n hn :=
    fun b hb => ⟨(hVL i).2.2.2.2.1 hb.2,hb.1⟩
  obtain ⟨γ,hγ,hread⟩ := finite_continuous_flow_patch
    (actualBoundary x d n hn) t V L a (fun i => (P i).flow) (fun z => z.1)
    (fun i => (hVL i).1) (fun i => (hVL i).2.2.1) hcover
    (fun i hi => (P i).continuous.mono (fun z hz => ⟨hbase i hz.1,htime i hi hz.2⟩)) heq
  have hchoose (b : CapFilledCarrier x d n) (hb : b ∈ actualBoundary x d n hn) :
      ∃ i, i ∈ t ∧ b ∈ actualBoundary x d n hn ∩ L i := by
    rcases mem_iUnion.mp (hcover hb) with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨hit,hbi⟩
    exact ⟨i,hit,hb,(hVL i).2.2.1 hbi⟩
  refine ⟨a,ha,γ,hγ,?_,?_,?_⟩
  · intro b hb
    obtain ⟨i,hi,hbi⟩ := hchoose b hb
    exact (hread i hi b hbi 0 ⟨le_rfl,ha⟩).trans ((P i).initial b (hbase i hbi))
  · intro b hb s hs
    obtain ⟨i,hi,hbi⟩ := hchoose b hb
    have hd := ((P i).derivative b (hbase i hbi) s (htime i hi hs)).mono (htime i hi)
    have he : (fun u => γ (b,u)) =ᶠ[nhdsWithin s (Set.Ico 0 a)] (fun u => (P i).flow (b,u)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hread i hi b hbi u hu
    have hp := hread i hi b hbi s hs
    have hh := hd.congr_of_eventuallyEq he hp
    have hcast : ∀ y z : CapFilledCarrier x d n, y = z →
        (tangentSpaceCast I y z).toContinuousLinearMap.comp
          (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn y)) =
          ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn z) := by
      intro y z hyz
      subst z
      rfl
    exact Eq.mp (congrArg (fun D => HasMFDerivWithinAt
      (modelWithCornersSelf ℝ ℝ) I (fun u => γ (b,u)) (Set.Ico 0 a) s D)
      (hcast _ _ hp.symm)) hh
  · intro b hb s hs
    obtain ⟨i,hi,hbi⟩ := hchoose b hb
    rw [hread i hi b hbi s hs]
    exact (P i).clock b (hbase i hbi) s (htime i hi hs)

#print axioms actualBoundary_global_native_flow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
