import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactClosedShrinking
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

/-- Output data of a constructed native local flow. No global collar,
overlap identity, inverse, or uniform time is a field. -/
structure NativeBoundaryFlowPatch {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] (B : Set M)
    (X : (p : M) → TangentSpace (modelWithCornersEuclideanHalfSpace 4) p) (r : M → ℝ) where
  domain : Set M
  domain_open : IsOpen domain
  time : ℝ
  time_pos : 0 < time
  flow : M × ℝ → M
  continuous : ContinuousOn flow ((domain ∩ B) ×ˢ Set.Ico 0 time)
  initial : ∀ b ∈ domain ∩ B, flow (b,0) = b
  derivative : ∀ b ∈ domain ∩ B, ∀ t ∈ Set.Ico 0 time,
    HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) (modelWithCornersEuclideanHalfSpace 4)
      (fun s => flow (b,s)) (Set.Ico 0 time) t
      (ContinuousLinearMap.toSpanSingleton ℝ (X (flow (b,t))))
  clock : ∀ b ∈ domain ∩ B, ∀ t ∈ Set.Ico 0 time, r (flow (b,t)) = t

/-- Genuine finite local native flow cover of the original compact boundary,
with closed compact pieces subordinate to the produced flow domains.
The original x,d,n,F, vector field and scalar clock remain unchanged. -/
theorem actualBoundary_finite_native_flow_cover (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∃ P : actualBoundary x d n hn →
        NativeBoundaryFlowPatch (actualBoundary x d n hn)
          (actualNormalizedInwardVector x d n hn) (actualBoundaryDefiningCandidate x d n hn),
      ∃ t : Finset (actualBoundary x d n hn),
      ∃ V L : actualBoundary x d n hn → Set (CapFilledCarrier x d n),
      (∀ p, IsOpen (V p) ∧ p.val ∈ V p ∧ V p ⊆ L p ∧ IsClosed (L p) ∧
        L p ⊆ (P p).domain ∧ IsCompact (actualBoundary x d n hn ∩ L p)) ∧
      actualBoundary x d n hn ⊆ ⋃ p ∈ t, V p := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  have hex (p : actualBoundary x d n hn) :
      ∃ P : NativeBoundaryFlowPatch (actualBoundary x d n hn)
        (actualNormalizedInwardVector x d n hn) (actualBoundaryDefiningCandidate x d n hn),
      p.val ∈ P.domain := by
    obtain ⟨U,hU,hpU,a,ha,γ,hc,hi,hd,hr⟩ :=
      actualBoundary_local_native_family x d n hn p.val p.property
    exact ⟨⟨U,hU,a,ha,γ,hc,hi,hd,hr⟩,hpU⟩
  choose P hpP using hex
  obtain ⟨t,V,L,hVL,hcover⟩ := compact_closed_shrinking_cover
    (actualBoundary x d n hn) (actualBoundary_compact x d n hn)
    (fun p => (P p).domain) (fun p => (P p).domain_open) hpP
  exact ⟨P,t,V,L,hVL,hcover⟩

#print axioms actualBoundary_finite_native_flow_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
