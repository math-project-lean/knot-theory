import KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndsHaveACommonActualParameterAndClosedSpatialSupportsForAllSingleGenerators

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open private endSlice sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDFiniteEndLiftVanishesNearItsActualSurface
open OriginalASDPerturbationHasItsActualSignedEndLift
open OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
open OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open private closedEndCarrier_isClosed closedEndCarrier_disjoint_surface from
  KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxHeartbeats 760000000
set_option maxRecDepth 157000
set_option synthInstance.maxHeartbeats 5710000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalBothTimedEndsHaveACommonActualParameterAndClosedSpatialSupportsForAllSingleGenerators
open private openEndEmbedding from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open scoped Classical
set_option maxHeartbeats 816000000
set_option maxRecDepth 165000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactObservationMeetsOnlyTimeSlicesInOnePriorCompactBothEndCover

universe u

theorem one_prior_closed_support_for_each_true_atom_and_one_compact_cover_for_all_relevant_time_slices :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let M := Completion.Ambient disk
    let Z := fun e => Complement (ASDGeometry.endKnot (K := Knot) e)
    let loc := fun e => endSlice S.completion e
    ∀ P₀ : FamilyAt Knot,
    ∃ (time : M → Bool × ℝ) (H : ℕ → Set M),
      (∀ e r, ∀ y : Z e, time (loc e r y).val = (e, r.val)) ∧
      (∀ i, IsClosed (H i) ∧ Disjoint (H i) (range (Completion.surfaceMap disk)) ∧
        ∀ p ∈ H i, ∃ (e : Bool) (r : Completion.PositiveTime) (y : Z e),
          1 ≤ r.val ∧ p = (loc e r y).val) ∧
      (∀ K : Set M, IsCompact K →
        ∃ C : Set M, IsCompact C ∧ K ⊆ C ∧
          ∀ (e : Bool) (r : Completion.PositiveTime) (y : Z e),
          1 ≤ r.val → (loc e r y).val ∈ K →
          ∀ᶠ t in 𝓝 r, ∀ y' : Z e, (loc e t y').val ∈ C) ∧
      ∀ Q : FamilyAt Knot, (∀ e, (Q e).generator = (P₀ e).generator) →
      ∀ (V : ∀ e, SmoothGradientOutput ν (Q e)) (A : E.NativeConnection)
        (R : EndRestrictionOutput S A),
        ∃ Y : ℕ → ASDClosedGraph.TwoForm E, ∀ i,
          actualTimedLift S Q V (fun e _ => lp.single 1 i ((Q e).weight i)) A R (Y i) ∧
          (∀ p : ASDGeometry.Complement S.completion, p.val ∉ H i → Y i p = 0) := by
  intro K d ν omega S hν E M Z loc P₀
  obtain ⟨time,H,htime,hH,hY⟩ :=
    one_true_time_selector_and_prior_closed_sets_work_for_all_reweighted_actual_singleton_lifts
      S hν P₀
  refine ⟨time,H,htime,hH,?_,hY⟩
  intro B hB
  letI : LocallyCompactSpace Completion.PositiveTime :=
    Completion.positiveTimeOpen.isOpen.locallyCompactSpace
  have slab (e : Bool) : ∃ D : Set M, IsCompact D ∧
      ∀ (r : Completion.PositiveTime) (y : Z e),
        1 ≤ r.val → (loc e r y).val ∈ B →
        ∀ᶠ t in 𝓝 r, ∀ y' : Z e, (loc e t y').val ∈ D := by
    let f := ASDGeometry.openEndMap (d := d) e
    have hf : Topology.IsOpenEmbedding f := openEndEmbedding S.completion e
    let L := B ∩ closedEndCarrier d e univ
    have hL : IsCompact L :=
      hB.inter_right (closedEndCarrier_isClosed d e isCompact_univ)
    have hrange : L ⊆ range f := by
      rintro _ ⟨_,⟨⟨b,t⟩,⟨⟨x,_,hb⟩,ht⟩,rfl⟩⟩
      let r : Completion.PositiveTime := ⟨t.val, by
        change (0 : ℝ) < t.val
        exact zero_lt_one.trans_le ht⟩
      refine ⟨(x,r), ?_⟩
      change (if e then Completion.outerBoundary d else Completion.innerBoundary d) x = b at hb
      subst b
      cases e <;> rfl
    have hp : IsCompact (f ⁻¹' L) :=
      (hf.isEmbedding.isInducing.isCompact_preimage_iff hrange).mpr hL
    obtain ⟨T,hT,hint,_⟩ :=
      exists_compact_between (hp.image continuous_snd) isOpen_univ (subset_univ _)
    refine ⟨f '' ((univ : Set UnitS3) ×ˢ T), (isCompact_univ.prod hT).image hf.continuous, ?_⟩
    intro r y hr hy
    have hmem : (y.val,r) ∈ f ⁻¹' L := by
      refine ⟨hy, ?_⟩
      let b := if e then Completion.outerBoundary d else Completion.innerBoundary d
      exact ⟨(b y.val, Completion.positiveTimeToEndTime r),
        ⟨⟨y.val, mem_univ _, rfl⟩, hr⟩, by cases e <;> rfl⟩
    have hnear : T ∈ 𝓝 r := mem_interior_iff_mem_nhds.mp (hint ⟨(y.val,r),hmem,rfl⟩)
    filter_upwards [hnear] with t ht
    intro y'
    exact ⟨(y'.val,t), ⟨mem_univ _,ht⟩,rfl⟩
  choose D hD hall using slab
  refine ⟨B ∪ (D false ∪ D true), hB.union ((hD false).union (hD true)),
    subset_union_left, ?_⟩
  intro e r y hr hy
  filter_upwards [hall e r y hr hy] with t ht
  intro y'
  apply Or.inr
  cases e
  · exact Or.inl (ht y')
  · exact Or.inr (ht y')

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactObservationMeetsOnlyTimeSlicesInOnePriorCompactBothEndCover
