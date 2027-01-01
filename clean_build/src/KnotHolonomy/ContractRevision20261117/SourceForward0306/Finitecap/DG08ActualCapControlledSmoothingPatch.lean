import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CapPatchTransportControlled
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08RelativeCoordinateCutoff
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CoordinateExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [LocallyCompactSpace M] [SigmaCompactSpace M] [T2Space M]

/-- A single local step of finite-chart smoothing on the exact original cap.
Only the selected patch of the map must fit inside one chart. Earlier
smoothness is preserved, a new open plateau becomes smooth, and the whole
prism is stationary on the original closed seam. The bump functions and
the global real-coordinate extension are built, not assumptions. -/
theorem actualCap_smooth_controlled_patch
    (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (p : CapFilledCarrier x d n)
    (f : C(M,ActualCapInterior x d n hn))
    {D U K A B S : Set M}
    (hD : IsOpen D) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hK : IsClosed K) (hKU : K ⊆ U)
    (hA : IsOpen A) (hB : IsOpen B) (hBK : closure B ⊆ interior K)
    (hS : IsClosed S) (hSA : S ⊆ A)
    (c : EuclideanSpace ℝ (Fin 4)) (r₀ r ε : ℝ) (hε : 0 < ε)
    (hr : r₀ + ε ≤ r) (hr₀ : 0 < r₀)
    (J : CapFilledCarrier x d n → CapFilledCarrier x d n → Prop)
    (hJr : ∀ z, J z z) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let e := extChartAt IC p
    (∀ a ∈ D, (f a).val ∈ e.source ∧ e (f a).val ∈ ball c r₀) →
    (ball c r ⊆ e.target) →
    (∀ z ∈ ball c r, e.symm z ∉ actualBoundary x d n hn) →
    (∀ y ∈ ball c r, ∀ z ∈ ball c r, dist y z < ε → J (e.symm y) (e.symm z)) →
    ContMDiffOn IM IC ∞ (fun a => (f a).val) A →
    ∃ (F : C(M,ActualCapInterior x d n hn)) (Q : f.Homotopy F),
      ContMDiffOn IM IC ∞ (fun a => (F a).val) (A ∪ B) ∧
      (∀ t : I, ∀ a : M, a ∉ K ∨ a ∈ S → Q (t,a)=f a) ∧
      (∀ t : I, ∀ a : M, J (Q (t,a)).val (f a).val) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let IC := modelWithCornersEuclideanHalfSpace 4
  let e := extChartAt IC p
  dsimp only
  intro hf htar hint hJ hAold
  obtain ⟨β,hβ₁,_,hβsub,hβrange⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hUc hD hUD
  let k : C(D,EuclideanSpace ℝ (Fin 4)) := ⟨fun a => e (f a.val).val,
    (continuousOn_extChartAt («I» := IC) (x := p)).comp_continuous
      (continuous_subtype_val.comp (f.continuous.comp continuous_subtype_val))
      (fun a => (hf a.val a.property).1)⟩
  have hU' : U ⊆ D := subset_closure.trans hUD
  obtain ⟨q,hqball,hq⟩ := extend_coordinates_in_ball hD isClosed_closure hβsub
    hU' k c r₀ hr₀ (fun a => (hf a.val a.property).2) β hβrange
      (fun a ha => Classical.byContradiction (fun hs => ha (subset_closure hs)))
      (fun a ha => hβ₁ (subset_closure ha))
  have hq' (a : M) (ha : a∈U) : q a = e (f a).val := hq a ha
  have hS' : S ∩ K ⊆ A ∩ U := inter_subset_inter hSA hKU
  have hB' : B ⊆ U := subset_closure.trans (hBK.trans (interior_subset.trans hKU))
  have hdis : Disjoint (interior K)ᶜ (closure B) := Set.disjoint_left.mpr fun a ha hb => ha (hBK hb)
  obtain ⟨b,hb0,hb1,hbr⟩ := exists_contMDiffMap_zero_one_of_isClosed IM (n := ⊤)
    isOpen_interior.isClosed_compl isClosed_closure hdis
  have hqs : ContMDiffOn IM 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) ∞ q (A ∩ U) := by
    apply ((contMDiffOn_extChartAt («I» := IC) (x := p)).comp (hAold.mono inter_subset_left) ?_).congr
    · intro a ha
      exact hq' a ha.2
    · intro a ha
      simpa only [mem_preimage,extChartAt,OpenPartialHomeomorph.extend_source] using (hf a (hU' ha.2)).1
  obtain ⟨g,P,hgs,hPb,hPfix⟩ := relative_coordinate_cutoff_smoothing IM q b b.contMDiff hbr
    c r₀ r ε hε hr (fun a => mem_ball.mp (hqball a))
    (hS.inter hK) (hA.inter hU) ((hA.inter hU).mem_nhdsSet.mpr hS') hqs hB
    (fun a ha => hb1 (subset_closure ha))
  apply capInterior_glue_controlled_coordinate_edit IM x d n hn p f hU hK hKU hA hB hB' q g P J hJr _ _ _ _ hAold hgs
  · intro a ha
    exact ⟨(hf a (hU' ha)).1,hq' a ha⟩
  · intro t a ha
    exact ⟨htar (hPb (t,a)).1,hint _ (hPb (t,a)).1⟩
  · intro t a ha hfix
    by_cases haK : a ∈ K
    · exact hPfix t a (Or.inl ⟨hfix.resolve_left (not_not_intro haK),haK⟩)
    · exact hPfix t a (Or.inr (hb0 (show a∉interior K from fun hz => haK (interior_subset hz))))

  · intro t a ha
    have hA : q a ∈ ball c r := ball_subset_ball (by linarith) (hqball a)
    have h := hJ (P (t,a)) (hPb (t,a)).1 (q a) hA (hPb (t,a)).2
    rwa [hq' a ha,e.left_inv (hf a (hU' ha)).1] at h

#print axioms actualCap_smooth_controlled_patch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
