import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsHaveTheirActualCompactOpenLimits
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
open Set Function Filter TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsHaveTheirActualCompactOpenLimits
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
universe u

open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open private quotEq openOriginalQuot from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

abbrev Ambient := Quot S.Equivalent

abbrev Restricted (Z : Set S.Configuration) :=
  Quot (fun x y : ↥Z => S.Equivalent x.val y.val)

def toAmbient (Z : Set S.Configuration) : Restricted S Z → Ambient S :=
  Quot.lift (fun x : ↥Z => Quot.mk S.Equivalent x.val)
    (fun _ _ h => Quot.sound h)

theorem restricts (hr : Equivalence S.Equivalent) (Z : Set S.Configuration) :
    Continuous (toAmbient S Z) ∧ Injective (toAmbient S Z) := by
  let q : ↥Z → Restricted S Z := Quot.mk _
  have hs : Surjective q := isQuotientMap_quot_mk.surjective
  constructor
  · apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (Quot.mk S.Equivalent ∘ (Subtype.val : ↥Z → S.Configuration))
    exact continuous_quot_mk.comp continuous_subtype_val
  · intro x y h
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    change Quot.mk S.Equivalent a.val = Quot.mk S.Equivalent b.val at h
    exact Quot.sound ((quotEq hr).mp h)

theorem the_same_original_gauge_graph_separates_every_restricted_quotient :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    S.OriginalDomainGaugeAdmissionOutput ∧
    GaugeExtraction S ∧ IsClosed (relation S) ∧
    IsOpenMap (Quot.mk S.Equivalent) ∧ T2Space (Quot S.Equivalent) ∧
    T2Space S.ModuliCoequalizer ∧
    ∀ X : Set S.Configuration,
      T2Space (Quot (fun a b : ↥X => S.Equivalent a.val b.val)) := by
  classical
  intro K disk ν omega S hGeom hM
  obtain ⟨hDom,hJoint,_,_,_,hTest⟩ :=
    the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure S hGeom hM
  have hr : Equivalence S.Equivalent := hDom.original_orbits
  obtain ⟨_,act,_,_,hAct,_,hCont,_⟩ :=
    OriginalASDActualGaugeActionGivesItsLocalQuotientTopology.the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient.{u,0}
      S hGeom hDom.gauge_action
  have hop : IsOpenMap (Quot.mk S.Equivalent) := by
    apply openOriginalQuot hr
    rintro a b ⟨u,hu⟩
    exact ⟨act u,hCont u,(hAct u a b).mp hu,fun x => ⟨u,(hAct u x _).mpr rfl⟩⟩
  have hi := restricts S hr
  have hExtract : GaugeExtraction S := by
    intro un an bn a b he ha hb
    obtain ⟨hδ, f, hf, g, hg⟩ :=
      the_same_original_smooth_arrows_have_their_actual_compact_open_subsequence
        S hGeom hM un an bn a b he ha hb
    obtain ⟨v, hv⟩ := the_same_original_compact_open_arrows_recover_every_positive_jet
      S hGeom hM (un ∘ f) (an ∘ f) (bn ∘ f) a b g (fun n => hδ (f n))
      (ha.comp hf.tendsto_atTop) (hb.comp hf.tendsto_atTop) hg
    exact ⟨f, hf, g, v, hg.prodMk_nhds hv⟩
  have hClosed : IsClosed (relation S) := by
    apply hTest.mpr
    rintro a b ⟨un,an,bn,he,ha,hb⟩
    obtain ⟨f,hf,g,v,hu⟩ := hExtract un an bn a b he ha hb
    have hmem : (g,v) ∈ closure (range (arrowRead S)) :=
      isClosed_closure.mem_of_tendsto hu
        (Eventually.of_forall fun n => subset_closure (mem_range_self (un (f n))))
    let u : S.Gauge := ⟨(g,v),hmem⟩
    exact ⟨u,(hJoint u a b).mpr
      ⟨un ∘ f,an ∘ f,bn ∘ f,fun n => he (f n),hu,ha.comp hf.tendsto_atTop,hb.comp hf.tendsto_atTop⟩⟩
  have hQ : IsOpenQuotientMap (Quot.mk S.Equivalent) :=
    ⟨fun z => Quot.exists_rep z, continuous_quot_mk, hop⟩
  have hT : T2Space (Ambient S) := by
    apply (t2Space_iff_of_isOpenQuotientMap hQ).mpr
    have he : relation S =
        {z : S.Configuration × S.Configuration | Quot.mk S.Equivalent z.1 = Quot.mk S.Equivalent z.2} :=
      Set.ext (fun _ => (quotEq hr).symm)
    rw [← he]
    exact hClosed
  letI : T2Space (Ambient S) := hT
  have hs (X : Set S.Configuration) : T2Space (Restricted S X) :=
    T2Space.of_injective_continuous (hi X).2 (hi X).1
  let X₀ : Set S.Configuration := {a | ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a}
  exact ⟨hDom, hExtract, hClosed, hop, hT, hs X₀, hs⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
