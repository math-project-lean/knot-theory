import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OriginalCapSmallPatch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08PatchMetricBudget

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M]
  [LocallyCompactSpace M] [SigmaCompactSpace M] [CompactSpace M]

/-- Finite-chart smoothing on the literal cap interior for a compact source.
The original map can meet many target charts. Every edit fixes the
specified closed source seam where the original map is smooth nearby.
All stages of their concatenated prism stay in the original interior. -/
theorem actualCap_finite_chart_smoothing
    (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (f : C(M,ActualCapInterior x d n hn))
    {S A : Set M} (hS : IsClosed S) (hA : IsOpen A) (hSA : S ⊆ A) :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    ContMDiffOn IM IC ∞ (fun p => (f p).val) A →
    ∃ (g : C(M,ActualCapInterior x d n hn)) (Q : f.Homotopy g),
      ContMDiff IM IC ∞ (fun p => (g p).val) ∧
      IsCompact (range Q) ∧
      (∀ t : I, ∀ p ∈ S, Q (t,p) = f p) := by
  classical
  letI := capMetric x d n hn
  letI := capFilledChartedSpace x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro hf
  choose r ρ h hr hρ hh htar hint hseed using originalCap_robust_patchSeed x d n hn f
  let B : M → Set M := fun p => ball p (h p)
  have hcover : (univ : Set M) ⊆ ⋃ p : M, B p := by
    intro p _
    exact mem_iUnion.mpr ⟨p,mem_ball_self (hh p)⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover B (fun _ => isOpen_ball) hcover
  obtain ⟨D,hD,hDT⟩ := finitePatch_common_buffer T ρ hρ
  obtain ⟨δ,hδ,hbudget⟩ := finitePatch_budget_step T.card hD
  let Good (g : C(M,ActualCapInterior x d n hn)) (U : Set M) :=
    IsOpen U ∧ S ⊆ U ∧ ContMDiffOn IM IC ∞ (fun p => (g p).val) U
  obtain ⟨g,Q,hg,hfix,_⟩ := finitePatchRelativeIteration
    (fun z : ActualCapInterior x d n hn => z.val) f S A B T Good ⟨hA,hSA,hf⟩ D δ hδ hbudget
    (fun i hi g U hU hnear => by
      obtain ⟨k,P,hk,hP,hclose⟩ := originalCap_smooth_small_patch IM x d n hn g (f i).val
        i (r i) (h i) δ (hr i) (hh i) hδ hS hU.2.1 hU.1
        (fun p hp => hseed i p hp (g p).val ((hnear p).trans_le (hDT i hi)))
        (htar i) (hint i) hU.2.2
      refine ⟨k,P,⟨isOpen_ball.union hU.1,hU.2.1.trans subset_union_right,hk⟩,hP,?_⟩
      intro p
      have h1 : P (1,p)=k p := P.map_one_left p
      rw [←h1]
      exact hclose 1 p)
  refine ⟨g,Q,?_,isCompact_range Q.continuous,hfix⟩
  apply contMDiffOn_univ.mp
  exact hg.2.2.mono (hT.trans subset_union_left)

#print axioms actualCap_finite_chart_smoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
