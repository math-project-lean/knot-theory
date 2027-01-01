import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ContractRevision20261025.NativeNormalMetricConstructionBundle
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedCylinderMetric

/-!
Exact six-body given-completion end-metric construction candidate.
All post-import bytes, public namespaces, original geometric objects, time
domains, signs and statements are retained. Original EOF sections and new
anonymous isolation sections are explicitly closed. No leaf is separately
qualified. The actual global two-end metric is constructed; its original
endVector/endSpatialVector bridge and coherent cone/joint Raw obligations are
still separate. Combined SOURCE and full strict qualification remain pending.
-/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage -/
section

/-!
The actual surface preimage of both complete seam maps, including the original
negative compact-collar time and zero. The ambient/source adjunctions, old
proper transform, original all-sheet collar preimages and literal negated
compact seam time are retained throughout.

This is a set-level carrier result used before transporting a product metric
through the negative seam collar. It supplies no new smooth structure, metric,
orientation choice, cutoff, normal reduction, reference form or joint Raw.
The given Geometry's positive-open-end preimage fields are reused as stated.
Native execution and qualification remain pending.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion

section ActualAdjunction
variable {M N : Type*}

/-- Forget only the attached nonnegative time, retaining its actual boundary
point in the old core. This is an auxiliary set map, not a changed completion. -/
def attachCollapse (A : Set M) : Attach M A → M :=
  Quotient.lift
    (fun x : Pieces M A => match x with
      | Sum.inl m => m
      | Sum.inr p => p.1.val)
    (by
      intro x y h
      induction h with
      | rel x y h => obtain ⟨a, rfl, rfl⟩ := h; rfl
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem attachCollapse_core (A : Set M) (m : M) :
    attachCollapse A (core A m) = m := rfl

theorem attachCollapse_end (A : Set M) (p : A × EndTime) :
    attachCollapse A (endMap A p) = p.1.val := rfl

/-- The actual quotient map commutes with forgetting time, for every original
boundary-preserving map. No injectivity or geometry hypothesis is required. -/
theorem attachCollapse_attachMap {A : Set M} {B : Set N}
    (f : M → N) (hf : MapsTo f A B) (q : Attach M A) :
    attachCollapse B (attachMap f hf q) = f (attachCollapse A q) := by
  refine Quotient.inductionOn q ?_
  intro x
  cases x <;> rfl

theorem core_mem_range_attachMap_iff {A : Set M} {B : Set N}
    (f : M → N) (hf : MapsTo f A B) (m : N) :
    core B m ∈ range (attachMap f hf) ↔ m ∈ range f := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨attachCollapse A q, ?_⟩
    have h := congrArg (attachCollapse B) hq
    rw [attachCollapse_attachMap, attachCollapse_core] at h
    exact h
  · rintro ⟨q, rfl⟩
    exact ⟨core A q, rfl⟩

end ActualAdjunction

variable {K : Representative}

/-- Membership in the actual completed surface on the actual ambient core is
exactly membership in the original proper-transform image. -/
theorem ambientCore_mem_surface_iff (d : ImmersedDisk K) (q : GlobalBlowup d) :
    ambientCore d q ∈ range (surfaceMap d) ↔ q ∈ range (globalProperTransform d) :=
  core_mem_range_attachMap_iff (globalProperTransform d) (properTransform_maps_boundary d) q

/-- All original outer-collar sheets have already been accounted for by the
literal full collar-preimage theorem; an extra interior sheet is not assumed away. -/
theorem globalOuterCollar_mem_properTransform_range_iff (d : ImmersedDisk K)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalOuterCollar d p ∈ range (globalProperTransform d) ↔ p.1 ∈ range K := by
  constructor
  · rintro ⟨q, hq⟩
    have h := congrArg (globalBlowdownToShell d) hq
    rw [globalProperTransform_blowdown, globalOuterCollar_blowdown] at h
    have hqCollar : puncturedMap d q ∈ outerShellNeighborhood d := by
      rw [h]
      exact (outerShellCollarHomeomorph d (globalSphereCollarInclusion d p)).property
    have hqSource : q ∈ outerSourceNeighborhood d := by
      rw [← puncturedMap_outer_collar_preimage]
      exact hqCollar
    rw [← range_outerSourceCollar] at hqSource
    obtain ⟨w, hw⟩ := hqSource
    rw [← hw, puncturedMap_outer_collar] at h
    have hp := (outerShellCollar_isEmbedding d).injective h
    exact ⟨w.1, congrArg Prod.fst hp⟩
  · rintro ⟨c, hc⟩
    refine ⟨restrictedOuterSourceCollar d (c, p.2), ?_⟩
    rw [globalProperTransform_outer_collar, hc]

/-- The original inner all-sheet isolation theorem is used before reading the
fixed unknot factor. The original positive chart and collar time are unchanged. -/
theorem globalInnerCollar_mem_properTransform_range_iff (d : ImmersedDisk K)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalInnerCollar d p ∈ range (globalProperTransform d) ↔
      p.1 ∈ range unknotRepresentative := by
  constructor
  · rintro ⟨q, hq⟩
    have h := congrArg (globalBlowdownToShell d) hq
    rw [globalProperTransform_blowdown, globalInnerCollar_blowdown] at h
    have hqCollar : puncturedMap d q ∈ innerShellNeighborhood d := by
      rw [h]
      exact (innerShellCollarHomeomorph d (globalSphereCollarInclusion d p)).property
    have hqSource : q ∈ innerSourceNeighborhood d := by
      rw [← puncturedMap_inner_collar_preimage]
      exact hqCollar
    rw [← range_innerSourceCollar] at hqSource
    obtain ⟨w, hw⟩ := hqSource
    rw [← hw, puncturedMap_inner_collar] at h
    have hp := (innerShellCollar_isEmbedding d).injective h
    exact ⟨w.1, congrArg Prod.fst hp⟩
  · rintro ⟨c, hc⟩
    refine ⟨restrictedInnerSourceCollar d (c, p.2), ?_⟩
    rw [globalProperTransform_inner_collar, hc]

/-- The actual outer seam has precisely the original knot as its surface
preimage for every original seam time, including all negative times and zero. -/
theorem outerSeam_surface_preimage {d : ImmersedDisk K} (G : Geometry d) :
    outerSeam d ⁻¹' range (surfaceMap d) = {p | p.1 ∈ range K} := by
  ext p
  change (if h : (p.2 : ℝ) ≤ 0 then
      ambientCore d (globalOuterCollar d (p.1, compactSeamTime d p.2 h))
    else outerEnd d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)) ∈
      range (surfaceMap d) ↔ p.1 ∈ range K
  split_ifs with ht
  · rw [ambientCore_mem_surface_iff, globalOuterCollar_mem_properTransform_range_iff]
  · let t : PositiveTime := ⟨(p.2 : ℝ), lt_of_not_ge ht⟩
    change (p.1, t) ∈ outerOpenEnd d ⁻¹' range (surfaceMap d) ↔ p.1 ∈ range K
    rw [G.outerOpenEnd_surface_preimage]
    rfl

/-- The actual inner seam has precisely the unchanged fixed unknot as its
surface preimage on the entire original seam domain. -/
theorem innerSeam_surface_preimage {d : ImmersedDisk K} (G : Geometry d) :
    innerSeam d ⁻¹' range (surfaceMap d) = {p | p.1 ∈ range unknotRepresentative} := by
  ext p
  change (if h : (p.2 : ℝ) ≤ 0 then
      ambientCore d (globalInnerCollar d (p.1, compactSeamTime d p.2 h))
    else innerEndMap d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)) ∈
      range (surfaceMap d) ↔ p.1 ∈ range unknotRepresentative
  split_ifs with ht
  · rw [ambientCore_mem_surface_iff, globalInnerCollar_mem_properTransform_range_iff]
  · let t : PositiveTime := ⟨(p.2 : ℝ), lt_of_not_ge ht⟩
    change (p.1, t) ∈ innerOpenEnd d ⁻¹' range (surfaceMap d) ↔
      p.1 ∈ range unknotRepresentative
    rw [G.innerOpenEnd_surface_preimage]
    rfl

end KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff -/
section

/-!
Smooth metric-gluing weights on the SAME actual completed ambient manifold.
Each weight is one on the entire original positive end and has topological
support in that end's actual full seam image, allowing interpolation only on
the negative compact-collar side. The actual two seam images are disjoint.

Closedness of the nonnegative end is proved from the original adjunction,
the original compact sphere boundary and the continuous set-level collapse.
It is not an added properness or global chart-image assumption.

These scalar weights are not the Raw angular cutoff S.cutoff. This module
does not modify S, eta, its normal reduction or reference connection. No
global compatible cone/end metric or joint Raw is claimed. Native execution,
all-owned qualification and adoption remain pending.
-/
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube

section ActualAdjunction
variable {M P : Type*}

theorem attachCollapse_continuous [TopologicalSpace M] (A : Set M) :
    Continuous (attachCollapse A) := by
  apply (isQuotientMap_quotient_mk' (s := seamSetoid A)).continuous_iff.mpr
  have he : attachCollapse A ∘ (@Quotient.mk' (Pieces M A) (seamSetoid A) : Pieces M A → Attach M A) =
      Sum.elim (id : M → M) (fun p : A × EndTime => p.1.val) := by
    funext x
    cases x <;> rfl
  rw [he]
  exact continuous_id.sumElim (continuous_subtype_val.comp continuous_fst)

/-- The actual nonnegative end over a boundary parametrization is exactly the
collapse preimage of that boundary image, including its original zero seam. -/
theorem attachCollapse_preimage_boundary_range (A : Set M) (b : P → A) :
    attachCollapse A ⁻¹' range (fun p => (b p).val) =
      range (fun p : P × EndTime => endMap A (b p.1, p.2)) := by
  ext q
  constructor
  · refine Quotient.inductionOn q ?_
    intro x
    cases x with
    | inl m =>
        intro hm
        change m ∈ range (fun p => (b p).val) at hm
        obtain ⟨p, hp⟩ := hm
        refine ⟨(p, endTimeZero), ?_⟩
        exact (core_eq_end_zero A (b p)).symm.trans (congrArg (core A) hp)
    | inr a =>
        intro ha
        change a.1.val ∈ range (fun p => (b p).val) at ha
        obtain ⟨p, hp⟩ := ha
        refine ⟨(p, a.2), ?_⟩
        have hb : b p = a.1 := Subtype.ext hp
        exact congrArg (fun c : A => endMap A (c, a.2)) hb
  · rintro ⟨⟨p, t⟩, rfl⟩
    exact ⟨p, rfl⟩

end ActualAdjunction

variable {K : Representative}

def originalEndBoundary (d : ImmersedDisk K) : Bool → UnitS3 → AmbientBoundary d
  | false => innerBoundary d
  | true => outerBoundary d

def originalEndWithZero (d : ImmersedDisk K) (side : Bool)
    (p : UnitS3 × EndTime) : Ambient d :=
  ambientEnd d (originalEndBoundary d side p.1, p.2)

def originalSeamMap (d : ImmersedDisk K) : Bool → UnitS3 × SeamTime d → Ambient d
  | false => innerSeam d
  | true => outerSeam d

def originalCollarMap (d : ImmersedDisk K) :
    Bool → UnitS3 × CollarTime (globalCollarWidth d) → GlobalBlowup d
  | false => globalInnerCollar d
  | true => globalOuterCollar d

theorem originalEndBoundary_continuous (d : ImmersedDisk K) (side : Bool) :
    Continuous (fun p : UnitS3 => (originalEndBoundary d side p).val) := by
  cases side
  · exact (globalInnerCollar_smooth d).continuous.comp
      (continuous_id.prodMk continuous_const)
  · exact (globalOuterCollar_smooth d).continuous.comp
      (continuous_id.prodMk continuous_const)

/-- The original end includes its zero-time boundary and no negative collar. -/
def originalClosedEnd (d : ImmersedDisk K) (side : Bool) : Set (Ambient d) :=
  attachCollapse (AmbientBoundary d) ⁻¹'
    range (fun p : UnitS3 => (originalEndBoundary d side p).val)

theorem originalClosedEnd_eq_range (d : ImmersedDisk K) (side : Bool) :
    originalClosedEnd d side = range (originalEndWithZero d side) :=
  attachCollapse_preimage_boundary_range (AmbientBoundary d) (originalEndBoundary d side)

theorem originalClosedEnd_isClosed (d : ImmersedDisk K) (side : Bool) :
    IsClosed (originalClosedEnd d side) := by
  have hcompact : IsCompact (range (fun p : UnitS3 => (originalEndBoundary d side p).val)) :=
    isCompact_range (originalEndBoundary_continuous d side)
  exact hcompact.isClosed.preimage (attachCollapse_continuous (AmbientBoundary d))

def originalSeamOpen {d : ImmersedDisk K} (G : Geometry d) (side : Bool) :
    TopologicalSpace.Opens (Ambient d) :=
  ⟨range (originalSeamMap d side), by
    cases side
    · exact G.innerSeam_openEmbedding.isOpen_range
    · exact G.outerSeam_openEmbedding.isOpen_range⟩

def seamTimeOfEndTime (d : ImmersedDisk K) (t : EndTime) : SeamTime d :=
  ⟨t.val, by
    have hw := (globalCollarWidth_properties d).1
    have ht := t.property
    change 0 ≤ t.val at ht
    change -globalCollarWidth d < t.val
    linarith⟩

/-- The same nonnegative time embeds into the original seam, including the
literal quotient identity at time zero. No end translation is made. -/
theorem originalSeamMap_nonnegative_time (d : ImmersedDisk K) (side : Bool)
    (p : UnitS3 × EndTime) :
    originalSeamMap d side (p.1, seamTimeOfEndTime d p.2) =
      originalEndWithZero d side p := by
  cases side
  · change (if h : (p.2 : ℝ) ≤ 0 then
        ambientCore d (globalInnerCollar d
          (p.1, compactSeamTime d (seamTimeOfEndTime d p.2) h))
      else innerEndMap d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)) =
        innerEndMap d (p.1, p.2)
    split_ifs with ht
    · have hz : (p.2 : ℝ) = 0 := le_antisymm ht p.2.property
      have hc : compactSeamTime d (seamTimeOfEndTime d p.2) ht =
          globalCollarTimeZero d := by
        apply Subtype.ext
        change -(p.2 : ℝ) = 0
        rw [hz, neg_zero]
      have he : p.2 = endTimeZero := Subtype.ext hz
      rw [hc, he]
      exact core_eq_end_zero (AmbientBoundary d) (innerBoundary d p.1)
    · rfl
  · change (if h : (p.2 : ℝ) ≤ 0 then
        ambientCore d (globalOuterCollar d
          (p.1, compactSeamTime d (seamTimeOfEndTime d p.2) h))
      else outerEnd d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)) =
        outerEnd d (p.1, p.2)
    split_ifs with ht
    · have hz : (p.2 : ℝ) = 0 := le_antisymm ht p.2.property
      have hc : compactSeamTime d (seamTimeOfEndTime d p.2) ht =
          globalCollarTimeZero d := by
        apply Subtype.ext
        change -(p.2 : ℝ) = 0
        rw [hz, neg_zero]
      have he : p.2 = endTimeZero := Subtype.ext hz
      rw [hc, he]
      exact core_eq_end_zero (AmbientBoundary d) (outerBoundary d p.1)
    · rfl

theorem originalClosedEnd_subset_seam {d : ImmersedDisk K}
    (G : Geometry d) (side : Bool) :
    originalClosedEnd d side ⊆ originalSeamOpen G side := by
  rw [originalClosedEnd_eq_range]
  rintro q ⟨p, hp⟩
  exact ⟨(p.1, seamTimeOfEndTime d p.2), (originalSeamMap_nonnegative_time d side p).trans hp⟩

theorem originalOpenEnd_mem_closedEnd (d : ImmersedDisk K) (side : Bool)
    (p : UnitS3 × PositiveTime) :
    openEndMap (d := d) side p ∈ originalClosedEnd d side := by
  rw [originalClosedEnd_eq_range]
  refine ⟨(p.1, positiveTimeToEndTime p.2), ?_⟩
  cases side <;> rfl

theorem collapse_originalSeam_mem_collar (d : ImmersedDisk K) (side : Bool)
    (p : UnitS3 × SeamTime d) :
    attachCollapse (AmbientBoundary d) (originalSeamMap d side p) ∈
      range (originalCollarMap d side) := by
  cases side
  · change attachCollapse (AmbientBoundary d)
      (if h : (p.2 : ℝ) ≤ 0 then
        ambientCore d (globalInnerCollar d (p.1, compactSeamTime d p.2 h))
      else innerEndMap d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)) ∈
        range (globalInnerCollar d)
    split_ifs with ht
    · exact ⟨(p.1, compactSeamTime d p.2 ht), rfl⟩
    · exact ⟨(p.1, globalCollarTimeZero d), rfl⟩
  · change attachCollapse (AmbientBoundary d)
      (if h : (p.2 : ℝ) ≤ 0 then
        ambientCore d (globalOuterCollar d (p.1, compactSeamTime d p.2 h))
      else outerEnd d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)) ∈
        range (globalOuterCollar d)
    split_ifs with ht
    · exact ⟨(p.1, compactSeamTime d p.2 ht), rfl⟩
    · exact ⟨(p.1, globalCollarTimeZero d), rfl⟩

/-- The original disjoint global collars separate the entire actual seam
images, including both infinite positive ends. -/
theorem originalSeam_ranges_disjoint (d : ImmersedDisk K) :
    Disjoint (range (originalSeamMap d true)) (range (originalSeamMap d false)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨p, hp⟩ ⟨z, hz⟩
  have h := congrArg (attachCollapse (AmbientBoundary d)) (hp.trans hz.symm)
  have ho := collapse_originalSeam_mem_collar d true p
  have hi := collapse_originalSeam_mem_collar d false z
  change attachCollapse (AmbientBoundary d) (originalSeamMap d true p) ∈
    range (globalOuterCollar d) at ho
  change attachCollapse (AmbientBoundary d) (originalSeamMap d false z) ∈
    range (globalInnerCollar d) at hi
  rw [h] at ho
  exact Set.disjoint_left.mp (global_collar_ranges_disjoint d) ho hi

/-- Actual smooth weights equal one on EVERY original positive end time.
Their topological support lies in the genuine seam image, so later metric
interpolation need not alter the product metric on any positive collar time. -/
theorem exists_originalEndMetricCutoff {d : ImmersedDisk K}
    (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ chi : Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ chi ∧
      (∀ q, chi q ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : UnitS3 × PositiveTime, chi (openEndMap (d := d) side p) = 1) ∧
      tsupport chi ⊆ originalSeamOpen G side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let U := originalSeamOpen G side
  let A := originalClosedEnd d side
  have hA : IsClosed A := originalClosedEnd_isClosed d side
  have hAU : A ⊆ U := originalClosedEnd_subset_seam G side
  have hd : Disjoint ((U : Set (Ambient d))ᶜ) A := by
    exact Set.disjoint_left.mpr (fun q hq hAq => hq (hAU hAq))
  obtain ⟨f, hzero, hone, hbound⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      U.isOpen.isClosed_compl hA hd (n := (⊤ : ℕ∞))
  refine ⟨f, f.contMDiff, hbound, ?_, ?_⟩
  · intro p
    exact hone.self_of_nhdsSet _ (originalOpenEnd_mem_closedEnd d side p)
  · intro q hq
    by_contra hout
    have hz : (f : Ambient d → ℝ) =ᶠ[𝓝 q] (0 : Ambient d → ℝ) :=
      hzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hq

end KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric -/
section

/-!
The original patched cylinder metric transported to the actual full positive
open-end image in the SAME given completion complement. The actual end map,
its actual smooth local inverse, and its given global open embedding supply
the inverse. No new inverse-function theorem, atlas, end parametrization,
metric equality certificate, tangent norm or orientation choice is an input.

The metric below is local to the actual open end. Its displayed pullback is
the existing patchedCylinderInner, through the genuine positive-time open
inclusion. It does not yet glue this metric to the cone/core metric, construct
a joint Raw, or assert the original global ProductEndNormalForm. Those exact
original compatibility obligations remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor

variable {K : Representative} {d : ImmersedDisk K}

/-- The original surface-preimage equations, with the original Boolean ends. -/
theorem original_openEnd_surface_preimage (G : Completion.Geometry d) (side : Bool) :
    openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) =
      {p | p.1 ∈ range (endKnot (K := K) side)} := by
  cases side
  · exact G.innerOpenEnd_surface_preimage
  · exact G.outerOpenEnd_surface_preimage

/-- The actual whole open end, without any normal-radius or time-one restriction. -/
def originalOpenEndHomeomorph (G : Completion.Geometry d) (side : Bool) :
    OpenPartialHomeomorph (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) := by
  letI : Nonempty (UnitS3 × Completion.PositiveTime) :=
    ⟨(K (Circle.exp 0), (⟨1, by change (0 : ℝ) < 1; exact zero_lt_one⟩ :
      Completion.PositiveTime))⟩
  exact (original_openEnd_openEmbedding G side).toOpenPartialHomeomorph
    (openEndMap (d := d) side)

theorem originalOpenEndHomeomorph_apply (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    originalOpenEndHomeomorph G side p = openEndMap (d := d) side p := rfl

theorem originalOpenEndHomeomorph_source (G : Completion.Geometry d) (side : Bool) :
    (originalOpenEndHomeomorph G side).source = univ := rfl

theorem originalOpenEndHomeomorph_target (G : Completion.Geometry d) (side : Bool) :
    (originalOpenEndHomeomorph G side).target = range (openEndMap (d := d) side) := by
  change openEndMap (d := d) side '' univ = range (openEndMap (d := d) side)
  exact image_univ

/-- Agreement with the ALREADY constructed actual local inverse proves smoothness
of this global inverse on its actual image. The original IFT is not repeated. -/
theorem originalOpenEndHomeomorph_symm_contMDiffOn
    (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞
      (originalOpenEndHomeomorph G side).symm
      (originalOpenEndHomeomorph G side).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y hy
  let H := originalOpenEndHomeomorph G side
  let h := original_openEnd_isLocalDiffeomorphAt G side (H.symm y)
  have hT : openEndMap (d := d) side (H.symm y) = y := H.right_inv hy
  have hi : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ h.localInverse y := by
    exact (congrArg (fun p : Completion.Ambient d =>
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ h.localInverse p)
      hT).mp h.contMDiffAt_localInverse
  have hH : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hn : ∀ᶠ z in 𝓝 y, H.symm z ∈ h.localInverse.target :=
    hH.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have he : H.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hn, H.open_target.mem_nhds hy] with z hz ht
    have hzT : openEndMap (d := d) side (H.symm z) = z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hi.congr_of_eventuallyEq he).contMDiffWithinAt

/-- The actual end image inside the original complement, not a replacement manifold. -/
def originalPositiveEndOpen (G : Completion.Geometry d) (side : Bool) :
    TopologicalSpace.Opens (ASDGeometry.Complement G) :=
  ⟨Subtype.val ⁻¹' (originalOpenEndHomeomorph G side).target,
    (originalOpenEndHomeomorph G side).open_target.preimage continuous_subtype_val⟩

abbrev OriginalEndSource (L : Representative) :=
  Completion.PositiveTime × KnotHolonomy.Family.KnotComplement.Complement L

/-- Actual positive-time and boundary-complement coordinates in time-first order. -/
def originalEndCoordinates (G : Completion.Geometry d) (side : Bool)
    (q : originalPositiveEndOpen G side) : OriginalEndSource (endKnot (K := K) side) :=
  let p := (originalOpenEndHomeomorph G side).symm q.val.val
  (p.2, ⟨p.1, by
    intro hp
    apply q.val.property
    have hsurf : openEndMap (d := d) side p ∈ range (Completion.surfaceMap d) := by
      change p ∈ openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d)
      rw [original_openEnd_surface_preimage G side]
      exact hp
    have hT : openEndMap (d := d) side p = q.val.val :=
      (originalOpenEndHomeomorph G side).right_inv q.property
    exact hT ▸ hsurf⟩)

/-- The actual original map of a positive time and a point in the literal knot complement. -/
def originalEndPoint (G : Completion.Geometry d) (side : Bool)
    (p : OriginalEndSource (endKnot (K := K) side)) : ASDGeometry.Complement G :=
  ⟨openEndMap (d := d) side (p.2.val, p.1), by
    intro hp
    apply p.2.property
    change (p.2.val, p.1) ∈ openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) at hp
    rw [original_openEnd_surface_preimage G side] at hp
    exact hp⟩

def originalEndImagePoint (G : Completion.Geometry d) (side : Bool)
    (p : OriginalEndSource (endKnot (K := K) side)) : originalPositiveEndOpen G side :=
  ⟨originalEndPoint G side p, by
    change openEndMap (d := d) side (p.2.val, p.1) ∈
      (originalOpenEndHomeomorph G side).target
    exact (originalOpenEndHomeomorph G side).map_source (Set.mem_univ _)⟩

theorem originalEndCoordinates_imagePoint (G : Completion.Geometry d) (side : Bool)
    (p : OriginalEndSource (endKnot (K := K) side)) :
    originalEndCoordinates G side (originalEndImagePoint G side p) = p := by
  have h : (originalOpenEndHomeomorph G side).symm
      (openEndMap (d := d) side (p.2.val, p.1)) = (p.2.val, p.1) :=
    (originalOpenEndHomeomorph G side).left_inv (Set.mem_univ _)
  apply Prod.ext
  · exact congrArg Prod.snd h
  · apply Subtype.ext
    exact congrArg Prod.fst h

theorem originalEndImagePoint_coordinates (G : Completion.Geometry d) (side : Bool)
    (q : originalPositiveEndOpen G side) :
    originalEndImagePoint G side (originalEndCoordinates G side q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  exact (originalOpenEndHomeomorph G side).right_inv q.property

theorem originalEndImagePoint_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff coneCylinderModel (𝓡 4) ∞ (originalEndImagePoint G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs : ContMDiff coneCylinderModel (𝓡 3) ∞
      (fun p : OriginalEndSource (endKnot (K := K) side) => p.2.val) :=
    (contMDiff_subtype_val (I := 𝓡 3)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen (endKnot (K := K) side))
      (n := ∞)).comp contMDiff_snd
  have ht : ContMDiff coneCylinderModel 𝓘(ℝ, ℝ) ∞
      (Prod.fst : OriginalEndSource (endKnot (K := K) side) → Completion.PositiveTime) :=
    contMDiff_fst
  have ha : ContMDiff coneCylinderModel (𝓡 4) ∞
      (fun p : OriginalEndSource (endKnot (K := K) side) =>
        openEndMap (d := d) side (p.2.val, p.1)) :=
    (original_openEnd_immersion G side).contMDiff.comp (hs.prodMk ht)
  have hp : ContMDiff coneCylinderModel (𝓡 4) ∞ (originalEndPoint G side) :=
    (ContMDiff.subtypeVal_comp_iff (I := coneCylinderModel) (I' := 𝓡 4)
      G.complementOpen (originalEndPoint G side)).mp ha
  exact (ContMDiff.subtypeVal_comp_iff (I := coneCylinderModel) (I' := 𝓡 4)
    (originalPositiveEndOpen G side)
    (originalEndImagePoint G side)).mp hp

theorem originalEndCoordinates_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff (𝓡 4) coneCylinderModel ∞ (originalEndCoordinates G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hinc : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : originalPositiveEndOpen G side => q.val.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).comp
      (contMDiff_subtype_val (I := 𝓡 4) (U := originalPositiveEndOpen G side) (n := ∞))
  have hi : ContMDiff (𝓡 4) Completion.ambientEndModel ∞
      (fun q : originalPositiveEndOpen G side =>
        (originalOpenEndHomeomorph G side).symm q.val.val) :=
    (originalOpenEndHomeomorph_symm_contMDiffOn G side).comp_contMDiff hinc
      (fun q => q.property)
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : originalPositiveEndOpen G side => (originalEndCoordinates G side q).1) :=
    contMDiff_snd.comp hi
  have hs : ContMDiff (𝓡 4) (𝓡 3) ∞
      (fun q : originalPositiveEndOpen G side => (originalEndCoordinates G side q).2) :=
    (ContMDiff.subtypeVal_comp_iff (I := 𝓡 4) (I' := 𝓡 3)
      (KnotHolonomy.Family.KnotComplement.complementOpen (endKnot (K := K) side))
      (fun q : originalPositiveEndOpen G side => (originalEndCoordinates G side q).2)).mp
      (contMDiff_fst.comp hi)
  exact ht.prodMk hs

/-- A genuine diffeomorphism onto the full actual positive punctured end image. -/
def originalPuncturedEndDiffeomorph (G : Completion.Geometry d) (side : Bool) :
    Diffeomorph coneCylinderModel (𝓡 4)
      (OriginalEndSource (endKnot (K := K) side)) (originalPositiveEndOpen G side) ∞ where
  toFun := originalEndImagePoint G side
  invFun := originalEndCoordinates G side
  left_inv := originalEndCoordinates_imagePoint G side
  right_inv := originalEndImagePoint_coordinates G side
  contMDiff_toFun := originalEndImagePoint_contMDiff G side
  contMDiff_invFun := originalEndCoordinates_contMDiff G side

/-- The ordinary positive-time open inclusion, with the original knot complement. -/
def positiveCylinderInclusion (L : Representative) :
    OriginalEndSource L → ℝ × KnotHolonomy.Family.KnotComplement.Complement L :=
  fun p => (p.1.val, p.2)

theorem positiveCylinderInclusion_contMDiff (L : Representative) :
    ContMDiff coneCylinderModel coneCylinderModel ∞ (positiveCylinderInclusion L) :=
  ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := Completion.positiveTimeOpen)
    (n := ∞)).comp contMDiff_fst).prodMk contMDiff_snd

theorem positiveCylinderInclusion_immersion (L : Representative) :
    IsImmersion coneCylinderModel coneCylinderModel ∞ (positiveCylinderInclusion L) := by
  have ht : IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : Completion.PositiveTime → ℝ) :=
    IsImmersion.of_opens Completion.positiveTimeOpen
  have hs : IsImmersion (𝓡 3) (𝓡 3) ∞
      (id : KnotHolonomy.Family.KnotComplement.Complement L →
        KnotHolonomy.Family.KnotComplement.Complement L) := IsImmersion.id
  exact ht.prodMap hs

def originalEndRealCoordinates (G : Completion.Geometry d) (side : Bool) :
    originalPositiveEndOpen G side →
      ℝ × KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) :=
  positiveCylinderInclusion (endKnot (K := K) side) ∘ originalEndCoordinates G side

theorem originalEndRealCoordinates_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff (𝓡 4) coneCylinderModel ∞ (originalEndRealCoordinates G side) :=
  (positiveCylinderInclusion_contMDiff _).comp (originalEndCoordinates_contMDiff G side)

theorem originalEndRealCoordinates_mfderiv_injective
    (G : Completion.Geometry d) (side : Bool) (q : originalPositiveEndOpen G side) :
    Injective (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q) := by
  have hc := (originalEndCoordinates_contMDiff G side q).mdifferentiableAt (by simp)
  have hi := (positiveCylinderInclusion_contMDiff (endKnot (K := K) side)
    (originalEndCoordinates G side q)).mdifferentiableAt (by simp)
  rw [originalEndRealCoordinates, mfderiv_comp q hi hc]
  exact ((positiveCylinderInclusion_immersion (endKnot (K := K) side)).mfderiv_injective
    (by simp) _).comp
    (((originalPuncturedEndDiffeomorph G side).symm.isLocalDiffeomorph q).isInvertible_mfderiv
      (by simp)).injective

/-- Bundle the already constructed patchedCylinderInner without a tangent norm. -/
def patchedCylinderTensor (L : Representative) (nu : ℝ)
    (p : ℝ × KnotHolonomy.Family.KnotComplement.Complement L) :
    TangentSpace coneCylinderModel p →L[ℝ] TangentSpace coneCylinderModel p →L[ℝ] ℝ :=
  let B : TangentSpace coneCylinderModel p →ₗ[ℝ]
      TangentSpace coneCylinderModel p →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (patchedCylinderInner L nu p)
      (patchedCylinderInner_add_left L nu p)
      (by intro c u v; exact patchedCylinderInner_smul_left L nu c p u v)
      (by
        intro u v w
        rw [patchedCylinderInner_symmetric L nu p u (v + w),
          patchedCylinderInner_add_left L nu p v w u,
          patchedCylinderInner_symmetric L nu p v u,
          patchedCylinderInner_symmetric L nu p w u])
      (by
        intro c u v
        rw [patchedCylinderInner_symmetric L nu p u (c • v),
          patchedCylinderInner_smul_left L nu c p v u,
          patchedCylinderInner_symmetric L nu p v u]
        simp only [smul_eq_mul])
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

theorem patchedCylinderTensor_apply (L : Representative) (nu : ℝ)
    (p : ℝ × KnotHolonomy.Family.KnotComplement.Complement L)
    (u v : TangentSpace coneCylinderModel p) :
    patchedCylinderTensor L nu p u v = patchedCylinderInner L nu p u v := rfl

/-- Pull back by the actual inverse-coordinate differential on this given end. -/
def originalEndMetricTensor (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPositiveEndOpen G side) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback
    (patchedCylinderTensor (endKnot (K := K) side) (nu : ℝ)
      (originalEndRealCoordinates G side q))
    (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q)

theorem originalEndMetricTensor_apply (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPositiveEndOpen G side) (u v : TangentSpace (𝓡 4) q) :
    originalEndMetricTensor G side nu q u v =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (originalEndRealCoordinates G side q)
        (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q u)
        (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q v) := rfl

theorem originalEndMetricTensor_symmetric (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPositiveEndOpen G side) (u v : TangentSpace (𝓡 4) q) :
    originalEndMetricTensor G side nu q u v = originalEndMetricTensor G side nu q v u :=
  patchedCylinderInner_symmetric _ _ _ _ _

theorem originalEndMetricTensor_positive (G : Completion.Geometry d) (side : Bool)
    (nu : ℕ) (hnu : 0 < nu) (q : originalPositiveEndOpen G side)
    (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0) :
    0 < originalEndMetricTensor G side nu q v v := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  change 0 < patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
    (originalEndRealCoordinates G side q)
    (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q v)
    (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q v)
  apply patchedCylinderInner_self_pos (endKnot (K := K) side) hn
    (originalEndRealCoordinates G side q)
    (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q v)
  intro hzero
  apply hv
  apply originalEndRealCoordinates_mfderiv_injective G side q
  simpa only [map_zero] using hzero

theorem originalEndMetricTensor_quadratic_contMDiff
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun w : TangentBundle (𝓡 4) (originalPositiveEndOpen G side) =>
        originalEndMetricTensor G side nu w.proj w.2 w.2) := by
  have h := (patchedCylinderInner_quadratic_contMDiff (endKnot (K := K) side) (nu : ℝ)).comp
    ((originalEndRealCoordinates_contMDiff G side).contMDiff_tangentMap (by simp))
  exact h

theorem originalEndMetricTensor_polarization
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPositiveEndOpen G side) (u v : TangentSpace (𝓡 4) q) :
    originalEndMetricTensor G side nu q u v =
      (originalEndMetricTensor G side nu q (u + v) (u + v) -
        originalEndMetricTensor G side nu q u u - originalEndMetricTensor G side nu q v v) / 2 := by
  have hs := originalEndMetricTensor_symmetric G side nu q u v
  simp only [map_add, add_apply]
  linarith

theorem originalEndMetricTensor_coefficients_smooth
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (a : originalPositiveEndOpen G side) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x : Model 4 => originalEndMetricTensor G side nu ((extChartAt (𝓡 4) a).symm x)
        (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 4) a).target := by
  have hc (w : Model 4) : ContDiffOn ℝ ∞
      (fun x : Model 4 => originalEndMetricTensor G side nu ((extChartAt (𝓡 4) a).symm x)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 4) a).target :=
    ((originalEndMetricTensor_quadratic_contMDiff G side nu).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i +
      EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (originalEndMetricTensor_polarization G side nu ((extChartAt (𝓡 4) a).symm x)
      (chartFrame a x i) (chartFrame a x j))

/-- A constructed metric on the actual full positive end image of the same G.
It is not a proposed global metric with an unproved compatibility field. -/
def originalPositiveEndMetric (G : Completion.Geometry d) (side : Bool)
    (nu : ℕ) (hnu : 0 < nu) : SmoothMetric (n := 4) (originalPositiveEndOpen G side) where
  tensor := originalEndMetricTensor G side nu
  symmetric := originalEndMetricTensor_symmetric G side nu
  positive := originalEndMetricTensor_positive G side nu hnu
  coefficients_smooth := originalEndMetricTensor_coefficients_smooth G side nu

theorem originalPositiveEndMetric_tensor_apply
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) (hnu : 0 < nu)
    (q : originalPositiveEndOpen G side) (u v : TangentSpace (𝓡 4) q) :
    (originalPositiveEndMetric G side nu hnu).tensor q u v =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (originalEndRealCoordinates G side q)
        (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q u)
        (mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side) q v) := rfl

/-- The actual end parametrization pulls this constructed end-image metric
back to the literal patched cylinder pairing through the genuine positive-time
inclusion. No time scaling or independent end metric is chosen. -/
theorem originalPositiveEndMetric_pullback
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) (hnu : 0 < nu)
    (p : OriginalEndSource (endKnot (K := K) side))
    (u v : TangentSpace coneCylinderModel p) :
    (originalPositiveEndMetric G side nu hnu).tensor (originalEndImagePoint G side p)
      (mfderiv coneCylinderModel (𝓡 4) (originalEndImagePoint G side) p u)
      (mfderiv coneCylinderModel (𝓡 4) (originalEndImagePoint G side) p v) =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (positiveCylinderInclusion (endKnot (K := K) side) p)
        (mfderiv coneCylinderModel coneCylinderModel
          (positiveCylinderInclusion (endKnot (K := K) side)) p u)
        (mfderiv coneCylinderModel coneCylinderModel
          (positiveCylinderInclusion (endKnot (K := K) side)) p v) := by
  have hmap : originalEndRealCoordinates G side ∘ originalEndImagePoint G side =
      positiveCylinderInclusion (endKnot (K := K) side) := by
    funext q
    exact congrArg (positiveCylinderInclusion (endKnot (K := K) side))
      (originalEndCoordinates_imagePoint G side q)
  have hpoint : originalEndRealCoordinates G side (originalEndImagePoint G side p) =
      positiveCylinderInclusion (endKnot (K := K) side) p := congrFun hmap p
  have hd := mfderiv_comp p
    ((originalEndRealCoordinates_contMDiff G side
      (originalEndImagePoint G side p)).mdifferentiableAt (by simp))
    ((originalEndImagePoint_contMDiff G side p).mdifferentiableAt (by simp))
  rw [hmap] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change mfderiv coneCylinderModel coneCylinderModel
      (positiveCylinderInclusion (endKnot (K := K) side)) p u =
    mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side)
      (originalEndImagePoint G side p)
      (mfderiv coneCylinderModel (𝓡 4) (originalEndImagePoint G side) p u) at hu
  change mfderiv coneCylinderModel coneCylinderModel
      (positiveCylinderInclusion (endKnot (K := K) side)) p v =
    mfderiv (𝓡 4) coneCylinderModel (originalEndRealCoordinates G side)
      (originalEndImagePoint G side p)
      (mfderiv coneCylinderModel (𝓡 4) (originalEndImagePoint G side) p v) at hv
  rw [originalPositiveEndMetric_tensor_apply, ← hu, ← hv]
  rw [hpoint]

end KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric -/
section

/-!
Transport the literal patched cylinder pairing to the entire actual punctured
seam of the same given completion. The original seam domain is retained:
negative compact-collar time, zero and every positive time. Its genuine
immersion and open embedding, together with the proved full surface preimage,
supply the actual inverse; the qualified local inverse theorem is reused.

The time is not translated, compressed or reflected. On the compact branch,
the original map itself already uses compactSeamTime = -t. No metric is imposed
on G as a new assumption. This constructs only an actual seam metric; global
background interpolation, compatible cone charts/connections and a joint Raw
remain separate obligations. No full original contract completion is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor
open KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual seam immersion supplied by the original completion. -/
theorem original_seam_immersion (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (originalSeamMap d side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  cases side
  · exact G.innerSeam_immersion
  · exact G.outerSeam_immersion

theorem original_seam_openEmbedding (G : Completion.Geometry d) (side : Bool) :
    IsOpenEmbedding (originalSeamMap d side) := by
  cases side
  · exact G.innerSeam_openEmbedding
  · exact G.outerSeam_openEmbedding

/-- Bijectivity of the same actual seam derivative follows from its given
immersion and the literal equal four-dimensional tangent models. -/
theorem original_seam_mfderiv_bijective (G : Completion.Geometry d)
    (side : Bool) (p : UnitS3 × Completion.SeamTime d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Bijective (mfderiv Completion.ambientEndModel (𝓡 4) (originalSeamMap d side) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hi := (original_seam_immersion G side).mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (originalSeamMap d side p)) := by
    change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
    simp [Model, Module.finrank_prod]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- Invoke the existing actual-manifold local-inverse theorem on the actual
seam. No inverse-function theorem or replacement atlas is supplied anew. -/
theorem original_seam_isLocalDiffeomorphAt (G : Completion.Geometry d)
    (side : Bool) (p : UnitS3 × Completion.SeamTime d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsLocalDiffeomorphAt Completion.ambientEndModel (𝓡 4) ∞ (originalSeamMap d side) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ChartedSpace (Model 3 × ℝ) (UnitS3 × Completion.SeamTime d) :=
    inferInstanceAs (ChartedSpace (ModelProd (Model 3) ℝ)
      (UnitS3 × Completion.SeamTime d))
  letI nativeSeamManifold :
      IsManifold Completion.ambientEndModel ∞ (UnitS3 × Completion.SeamTime d) :=
    IsManifold.prod UnitS3 (Completion.SeamTime d)
  have hmodel : Completion.ambientEndModel = 𝓘(ℝ, Model 3 × ℝ) :=
    modelWithCornersSelf_prod.symm
  letI : IsManifold 𝓘(ℝ, Model 3 × ℝ) ∞ (UnitS3 × Completion.SeamTime d) := by
    rw [← hmodel]
    exact nativeSeamManifold
  have hs : ContMDiff 𝓘(ℝ, Model 3 × ℝ) (𝓡 4) ∞ (originalSeamMap d side) := by
    simpa only [hmodel] using (original_seam_immersion G side).contMDiff
  have hb : Bijective (mfderiv 𝓘(ℝ, Model 3 × ℝ) (𝓡 4) (originalSeamMap d side) p) := by
    have h := original_seam_mfderiv_bijective G side p
    rw [hmodel] at h
    exact h
  rw [hmodel]
  exact local_inverse_of_actual_derivative _ hs p hb

/-- The proved actual whole-seam surface-preimage equations, with the original Boolean ends. -/
theorem original_seam_surface_preimage (G : Completion.Geometry d) (side : Bool) :
    originalSeamMap d side ⁻¹' range (Completion.surfaceMap d) =
      {p | p.1 ∈ range (endKnot (K := K) side)} := by
  cases side
  · exact innerSeam_surface_preimage G
  · exact outerSeam_surface_preimage G

/-- The actual whole seam, retaining negative compact-collar time, zero and every positive time. -/
def originalSeamHomeomorph (G : Completion.Geometry d) (side : Bool) :
    OpenPartialHomeomorph (UnitS3 × Completion.SeamTime d) (Completion.Ambient d) := by
  letI : Nonempty (UnitS3 × Completion.SeamTime d) :=
    ⟨(K (Circle.exp 0), seamTimeOfEndTime d Completion.endTimeZero)⟩
  exact (original_seam_openEmbedding G side).toOpenPartialHomeomorph
    (originalSeamMap d side)

theorem originalSeamHomeomorph_apply (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.SeamTime d) :
    originalSeamHomeomorph G side p = originalSeamMap d side p := rfl

theorem originalSeamHomeomorph_source (G : Completion.Geometry d) (side : Bool) :
    (originalSeamHomeomorph G side).source = univ := rfl

theorem originalSeamHomeomorph_target (G : Completion.Geometry d) (side : Bool) :
    (originalSeamHomeomorph G side).target = range (originalSeamMap d side) := by
  change originalSeamMap d side '' univ = range (originalSeamMap d side)
  exact image_univ

/-- Agreement with the ALREADY constructed actual local inverse proves smoothness
of this global inverse on its actual image. The original IFT is not repeated. -/
theorem originalSeamHomeomorph_symm_contMDiffOn
    (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞
      (originalSeamHomeomorph G side).symm
      (originalSeamHomeomorph G side).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y hy
  let H := originalSeamHomeomorph G side
  let h := original_seam_isLocalDiffeomorphAt G side (H.symm y)
  have hT : originalSeamMap d side (H.symm y) = y := H.right_inv hy
  have hi : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ h.localInverse y := by
    exact (congrArg (fun p : Completion.Ambient d =>
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ h.localInverse p)
      hT).mp h.contMDiffAt_localInverse
  have hH : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hn : ∀ᶠ z in 𝓝 y, H.symm z ∈ h.localInverse.target :=
    hH.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have he : H.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hn, H.open_target.mem_nhds hy] with z hz ht
    have hzT : originalSeamMap d side (H.symm z) = z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hi.congr_of_eventuallyEq he).contMDiffWithinAt

/-- The actual punctured seam image inside the original complement. -/
def originalPuncturedSeamOpen (G : Completion.Geometry d) (side : Bool) :
    TopologicalSpace.Opens (ASDGeometry.Complement G) :=
  ⟨Subtype.val ⁻¹' (originalSeamHomeomorph G side).target,
    (originalSeamHomeomorph G side).open_target.preimage continuous_subtype_val⟩

abbrev OriginalSeamSource (d : ImmersedDisk K) (L : Representative) :=
  Completion.SeamTime d × KnotHolonomy.Family.KnotComplement.Complement L

/-- Actual entire-seam-time and boundary-complement coordinates in time-first order. -/
def originalSeamCoordinates (G : Completion.Geometry d) (side : Bool)
    (q : originalPuncturedSeamOpen G side) : OriginalSeamSource d (endKnot (K := K) side) :=
  let p := (originalSeamHomeomorph G side).symm q.val.val
  (p.2, ⟨p.1, by
    intro hp
    apply q.val.property
    have hsurf : originalSeamMap d side p ∈ range (Completion.surfaceMap d) := by
      change p ∈ originalSeamMap d side ⁻¹' range (Completion.surfaceMap d)
      rw [original_seam_surface_preimage G side]
      exact hp
    have hT : originalSeamMap d side p = q.val.val :=
      (originalSeamHomeomorph G side).right_inv q.property
    exact hT ▸ hsurf⟩)

/-- The actual original seam map of a seam time and a point in the literal knot complement. -/
def originalSeamPoint (G : Completion.Geometry d) (side : Bool)
    (p : OriginalSeamSource d (endKnot (K := K) side)) : ASDGeometry.Complement G :=
  ⟨originalSeamMap d side (p.2.val, p.1), by
    intro hp
    apply p.2.property
    change (p.2.val, p.1) ∈ originalSeamMap d side ⁻¹' range (Completion.surfaceMap d) at hp
    rw [original_seam_surface_preimage G side] at hp
    exact hp⟩

def originalSeamImagePoint (G : Completion.Geometry d) (side : Bool)
    (p : OriginalSeamSource d (endKnot (K := K) side)) : originalPuncturedSeamOpen G side :=
  ⟨originalSeamPoint G side p, by
    change originalSeamMap d side (p.2.val, p.1) ∈
      (originalSeamHomeomorph G side).target
    exact (originalSeamHomeomorph G side).map_source (Set.mem_univ _)⟩

theorem originalSeamCoordinates_imagePoint (G : Completion.Geometry d) (side : Bool)
    (p : OriginalSeamSource d (endKnot (K := K) side)) :
    originalSeamCoordinates G side (originalSeamImagePoint G side p) = p := by
  have h : (originalSeamHomeomorph G side).symm
      (originalSeamMap d side (p.2.val, p.1)) = (p.2.val, p.1) :=
    (originalSeamHomeomorph G side).left_inv (Set.mem_univ _)
  apply Prod.ext
  · exact congrArg Prod.snd h
  · apply Subtype.ext
    exact congrArg Prod.fst h

theorem originalSeamImagePoint_coordinates (G : Completion.Geometry d) (side : Bool)
    (q : originalPuncturedSeamOpen G side) :
    originalSeamImagePoint G side (originalSeamCoordinates G side q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  exact (originalSeamHomeomorph G side).right_inv q.property

theorem originalSeamImagePoint_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff coneCylinderModel (𝓡 4) ∞ (originalSeamImagePoint G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs : ContMDiff coneCylinderModel (𝓡 3) ∞
      (fun p : OriginalSeamSource d (endKnot (K := K) side) => p.2.val) :=
    (contMDiff_subtype_val (I := 𝓡 3)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen (endKnot (K := K) side))
      (n := ∞)).comp contMDiff_snd
  have ht : ContMDiff coneCylinderModel 𝓘(ℝ, ℝ) ∞
      (Prod.fst : OriginalSeamSource d (endKnot (K := K) side) → Completion.SeamTime d) :=
    contMDiff_fst
  have ha : ContMDiff coneCylinderModel (𝓡 4) ∞
      (fun p : OriginalSeamSource d (endKnot (K := K) side) =>
        originalSeamMap d side (p.2.val, p.1)) :=
    (original_seam_immersion G side).contMDiff.comp (hs.prodMk ht)
  have hp : ContMDiff coneCylinderModel (𝓡 4) ∞ (originalSeamPoint G side) :=
    (ContMDiff.subtypeVal_comp_iff (I := coneCylinderModel) (I' := 𝓡 4)
      G.complementOpen (originalSeamPoint G side)).mp ha
  exact (ContMDiff.subtypeVal_comp_iff (I := coneCylinderModel) (I' := 𝓡 4)
    (originalPuncturedSeamOpen G side)
    (originalSeamImagePoint G side)).mp hp

theorem originalSeamCoordinates_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff (𝓡 4) coneCylinderModel ∞ (originalSeamCoordinates G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hinc : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : originalPuncturedSeamOpen G side => q.val.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).comp
      (contMDiff_subtype_val (I := 𝓡 4) (U := originalPuncturedSeamOpen G side) (n := ∞))
  have hi : ContMDiff (𝓡 4) Completion.ambientEndModel ∞
      (fun q : originalPuncturedSeamOpen G side =>
        (originalSeamHomeomorph G side).symm q.val.val) :=
    (originalSeamHomeomorph_symm_contMDiffOn G side).comp_contMDiff hinc
      (fun q => q.property)
  have ht : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q : originalPuncturedSeamOpen G side => (originalSeamCoordinates G side q).1) :=
    contMDiff_snd.comp hi
  have hs : ContMDiff (𝓡 4) (𝓡 3) ∞
      (fun q : originalPuncturedSeamOpen G side => (originalSeamCoordinates G side q).2) :=
    (ContMDiff.subtypeVal_comp_iff (I := 𝓡 4) (I' := 𝓡 3)
      (KnotHolonomy.Family.KnotComplement.complementOpen (endKnot (K := K) side))
      (fun q : originalPuncturedSeamOpen G side => (originalSeamCoordinates G side q).2)).mp
      (contMDiff_fst.comp hi)
  exact ht.prodMk hs

/-- A genuine diffeomorphism onto the full actual punctured seam image. -/
def originalPuncturedSeamDiffeomorph (G : Completion.Geometry d) (side : Bool) :
    Diffeomorph coneCylinderModel (𝓡 4)
      (OriginalSeamSource d (endKnot (K := K) side)) (originalPuncturedSeamOpen G side) ∞ where
  toFun := originalSeamImagePoint G side
  invFun := originalSeamCoordinates G side
  left_inv := originalSeamCoordinates_imagePoint G side
  right_inv := originalSeamImagePoint_coordinates G side
  contMDiff_toFun := originalSeamImagePoint_contMDiff G side
  contMDiff_invFun := originalSeamCoordinates_contMDiff G side

/-- The literal original seam-time open inclusion, with the same knot complement. -/
def seamCylinderInclusion (L : Representative) :
    OriginalSeamSource d L → ℝ × KnotHolonomy.Family.KnotComplement.Complement L :=
  fun p => (p.1.val, p.2)

theorem seamCylinderInclusion_contMDiff (L : Representative) :
    ContMDiff coneCylinderModel coneCylinderModel ∞ (seamCylinderInclusion (d := d) L) :=
  ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := (Completion.seamTimeOpen d))
    (n := ∞)).comp contMDiff_fst).prodMk contMDiff_snd

theorem seamCylinderInclusion_immersion (L : Representative) :
    IsImmersion coneCylinderModel coneCylinderModel ∞ (seamCylinderInclusion (d := d) L) := by
  have ht : IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : Completion.SeamTime d → ℝ) :=
    IsImmersion.of_opens (Completion.seamTimeOpen d)
  have hs : IsImmersion (𝓡 3) (𝓡 3) ∞
      (id : KnotHolonomy.Family.KnotComplement.Complement L →
        KnotHolonomy.Family.KnotComplement.Complement L) := IsImmersion.id
  exact ht.prodMap hs

def originalSeamRealCoordinates (G : Completion.Geometry d) (side : Bool) :
    originalPuncturedSeamOpen G side →
      ℝ × KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) :=
  seamCylinderInclusion (d := d) (endKnot (K := K) side) ∘ originalSeamCoordinates G side

theorem originalSeamRealCoordinates_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff (𝓡 4) coneCylinderModel ∞ (originalSeamRealCoordinates G side) :=
  (seamCylinderInclusion_contMDiff (d := d) _).comp (originalSeamCoordinates_contMDiff G side)

theorem originalSeamRealCoordinates_mfderiv_injective
    (G : Completion.Geometry d) (side : Bool) (q : originalPuncturedSeamOpen G side) :
    Injective (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q) := by
  have hc := (originalSeamCoordinates_contMDiff G side q).mdifferentiableAt (by simp)
  have hi := (seamCylinderInclusion_contMDiff (d := d) (endKnot (K := K) side)
    (originalSeamCoordinates G side q)).mdifferentiableAt (by simp)
  rw [originalSeamRealCoordinates, mfderiv_comp q hi hc]
  exact ((seamCylinderInclusion_immersion (d := d) (endKnot (K := K) side)).mfderiv_injective
    (by simp) _).comp
    (((originalPuncturedSeamDiffeomorph G side).symm.isLocalDiffeomorph q).isInvertible_mfderiv
      (by simp)).injective

def originalSeamMetricTensor (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPuncturedSeamOpen G side) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback
    (patchedCylinderTensor (endKnot (K := K) side) (nu : ℝ)
      (originalSeamRealCoordinates G side q))
    (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q)

theorem originalSeamMetricTensor_apply (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPuncturedSeamOpen G side) (u v : TangentSpace (𝓡 4) q) :
    originalSeamMetricTensor G side nu q u v =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (originalSeamRealCoordinates G side q)
        (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q u)
        (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q v) := rfl

theorem originalSeamMetricTensor_symmetric (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPuncturedSeamOpen G side) (u v : TangentSpace (𝓡 4) q) :
    originalSeamMetricTensor G side nu q u v = originalSeamMetricTensor G side nu q v u :=
  patchedCylinderInner_symmetric _ _ _ _ _

theorem originalSeamMetricTensor_positive (G : Completion.Geometry d) (side : Bool)
    (nu : ℕ) (hnu : 0 < nu) (q : originalPuncturedSeamOpen G side)
    (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0) :
    0 < originalSeamMetricTensor G side nu q v v := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  change 0 < patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
    (originalSeamRealCoordinates G side q)
    (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q v)
    (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q v)
  apply patchedCylinderInner_self_pos (endKnot (K := K) side) hn
    (originalSeamRealCoordinates G side q)
    (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q v)
  intro hzero
  apply hv
  apply originalSeamRealCoordinates_mfderiv_injective G side q
  simpa only [map_zero] using hzero

theorem originalSeamMetricTensor_quadratic_contMDiff
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun w : TangentBundle (𝓡 4) (originalPuncturedSeamOpen G side) =>
        originalSeamMetricTensor G side nu w.proj w.2 w.2) := by
  have h := (patchedCylinderInner_quadratic_contMDiff (endKnot (K := K) side) (nu : ℝ)).comp
    ((originalSeamRealCoordinates_contMDiff G side).contMDiff_tangentMap (by simp))
  exact h

theorem originalSeamMetricTensor_polarization
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (q : originalPuncturedSeamOpen G side) (u v : TangentSpace (𝓡 4) q) :
    originalSeamMetricTensor G side nu q u v =
      (originalSeamMetricTensor G side nu q (u + v) (u + v) -
        originalSeamMetricTensor G side nu q u u - originalSeamMetricTensor G side nu q v v) / 2 := by
  have hs := originalSeamMetricTensor_symmetric G side nu q u v
  simp only [map_add, add_apply]
  linarith

theorem originalSeamMetricTensor_coefficients_smooth
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (a : originalPuncturedSeamOpen G side) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x : Model 4 => originalSeamMetricTensor G side nu ((extChartAt (𝓡 4) a).symm x)
        (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 4) a).target := by
  have hc (w : Model 4) : ContDiffOn ℝ ∞
      (fun x : Model 4 => originalSeamMetricTensor G side nu ((extChartAt (𝓡 4) a).symm x)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 4) a).target :=
    ((originalSeamMetricTensor_quadratic_contMDiff G side nu).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i +
      EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (originalSeamMetricTensor_polarization G side nu ((extChartAt (𝓡 4) a).symm x)
      (chartFrame a x i) (chartFrame a x j))

/-- A constructed metric on the actual whole punctured seam image of the same G.
It is not a proposed global metric with an unproved compatibility field. -/
def originalSeamMetric (G : Completion.Geometry d) (side : Bool)
    (nu : ℕ) (hnu : 0 < nu) : SmoothMetric (n := 4) (originalPuncturedSeamOpen G side) where
  tensor := originalSeamMetricTensor G side nu
  symmetric := originalSeamMetricTensor_symmetric G side nu
  positive := originalSeamMetricTensor_positive G side nu hnu
  coefficients_smooth := originalSeamMetricTensor_coefficients_smooth G side nu

theorem originalSeamMetric_tensor_apply
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) (hnu : 0 < nu)
    (q : originalPuncturedSeamOpen G side) (u v : TangentSpace (𝓡 4) q) :
    (originalSeamMetric G side nu hnu).tensor q u v =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (originalSeamRealCoordinates G side q)
        (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q u)
        (mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) q v) := rfl

/-- The actual seam parametrization pulls this constructed seam-image metric
back to the literal patched cylinder pairing through the genuine seam-time
inclusion. No time scaling or independent end metric is chosen. -/
theorem originalSeamMetric_pullback
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) (hnu : 0 < nu)
    (p : OriginalSeamSource d (endKnot (K := K) side))
    (u v : TangentSpace coneCylinderModel p) :
    (originalSeamMetric G side nu hnu).tensor (originalSeamImagePoint G side p)
      (mfderiv coneCylinderModel (𝓡 4) (originalSeamImagePoint G side) p u)
      (mfderiv coneCylinderModel (𝓡 4) (originalSeamImagePoint G side) p v) =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (seamCylinderInclusion (d := d) (endKnot (K := K) side) p)
        (mfderiv coneCylinderModel coneCylinderModel
          (seamCylinderInclusion (d := d) (endKnot (K := K) side)) p u)
        (mfderiv coneCylinderModel coneCylinderModel
          (seamCylinderInclusion (d := d) (endKnot (K := K) side)) p v) := by
  have hmap : originalSeamRealCoordinates G side ∘ originalSeamImagePoint G side =
      seamCylinderInclusion (d := d) (endKnot (K := K) side) := by
    funext q
    exact congrArg (seamCylinderInclusion (d := d) (endKnot (K := K) side))
      (originalSeamCoordinates_imagePoint G side q)
  have hpoint : originalSeamRealCoordinates G side (originalSeamImagePoint G side p) =
      seamCylinderInclusion (d := d) (endKnot (K := K) side) p := congrFun hmap p
  have hd := mfderiv_comp p
    ((originalSeamRealCoordinates_contMDiff G side
      (originalSeamImagePoint G side p)).mdifferentiableAt (by simp))
    ((originalSeamImagePoint_contMDiff G side p).mdifferentiableAt (by simp))
  rw [hmap] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change mfderiv coneCylinderModel coneCylinderModel
      (seamCylinderInclusion (d := d) (endKnot (K := K) side)) p u =
    mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side)
      (originalSeamImagePoint G side p)
      (mfderiv coneCylinderModel (𝓡 4) (originalSeamImagePoint G side) p u) at hu
  change mfderiv coneCylinderModel coneCylinderModel
      (seamCylinderInclusion (d := d) (endKnot (K := K) side)) p v =
    mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side)
      (originalSeamImagePoint G side p)
      (mfderiv coneCylinderModel (𝓡 4) (originalSeamImagePoint G side) p v) at hv
  rw [originalSeamMetric_tensor_apply, ← hu, ← hv]
  rw [hpoint]

/-- The seam image used for the metric is exactly the preimage of the actual
ambient seam open used by the gluing weight. -/
theorem mem_originalPuncturedSeamOpen (G : Completion.Geometry d) (side : Bool)
    (q : ASDGeometry.Complement G) :
    q ∈ originalPuncturedSeamOpen G side ↔ q.val ∈ originalSeamOpen G side := by
  change q.val ∈ (originalSeamHomeomorph G side).target ↔
    q.val ∈ range (originalSeamMap d side)
  rw [originalSeamHomeomorph_target]

/-- The original positive time includes into the actual seam without changing
its real value. This is not a shift to time greater than one. -/
def positiveTimeIntoSeam (d : ImmersedDisk K) (t : Completion.PositiveTime) :
    Completion.SeamTime d :=
  seamTimeOfEndTime d (Completion.positiveTimeToEndTime t)

theorem positiveTimeIntoSeam_contMDiff (d : ImmersedDisk K) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (positiveTimeIntoSeam d) := by
  apply (ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (Completion.seamTimeOpen d) (positiveTimeIntoSeam d)).mp
  exact contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := Completion.positiveTimeOpen)

def positiveEndIntoSeamSource (d : ImmersedDisk K) (L : Representative) :
    OriginalEndSource L → OriginalSeamSource d L :=
  fun p => (positiveTimeIntoSeam d p.1, p.2)

theorem positiveEndIntoSeamSource_contMDiff (d : ImmersedDisk K) (L : Representative) :
    ContMDiff coneCylinderModel coneCylinderModel ∞ (positiveEndIntoSeamSource d L) :=
  ((positiveTimeIntoSeam_contMDiff d).comp contMDiff_fst).prodMk contMDiff_snd

/-- The actual seam map on every positive time is the literal original end
map in the SAME completion complement, with the SAME knot point and time. -/
theorem originalSeamPoint_positive (G : Completion.Geometry d) (side : Bool)
    (p : OriginalEndSource (endKnot (K := K) side)) :
    originalSeamPoint G side (positiveEndIntoSeamSource d (endKnot (K := K) side) p) =
      originalEndPoint G side p := by
  apply Subtype.ext
  change originalSeamMap d side
      (p.2.val, seamTimeOfEndTime d (Completion.positiveTimeToEndTime p.1)) =
    openEndMap (d := d) side (p.2.val, p.1)
  rw [originalSeamMap_nonnegative_time d side
    (p.2.val, Completion.positiveTimeToEndTime p.1)]
  cases side <;> rfl

/-- Exact pullback on every original positive end time. The derivative is of
the actual seam-image parametrization restricted along the unchanged positive
time inclusion. Neither a time-one hypothesis nor metric agreement input is used. -/
theorem originalSeamMetric_positive_pullback
    (G : Completion.Geometry d) (side : Bool) (nu : ℕ) (hnu : 0 < nu)
    (p : OriginalEndSource (endKnot (K := K) side))
    (u v : TangentSpace coneCylinderModel p) :
    let image : OriginalEndSource (endKnot (K := K) side) → originalPuncturedSeamOpen G side :=
      originalSeamImagePoint G side ∘ positiveEndIntoSeamSource d (endKnot (K := K) side)
    (originalSeamMetric G side nu hnu).tensor (image p)
      (mfderiv coneCylinderModel (𝓡 4) image p u)
      (mfderiv coneCylinderModel (𝓡 4) image p v) =
      patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
        (positiveCylinderInclusion (endKnot (K := K) side) p)
        (mfderiv coneCylinderModel coneCylinderModel
          (positiveCylinderInclusion (endKnot (K := K) side)) p u)
        (mfderiv coneCylinderModel coneCylinderModel
          (positiveCylinderInclusion (endKnot (K := K) side)) p v) := by
  let image : OriginalEndSource (endKnot (K := K) side) → originalPuncturedSeamOpen G side :=
    originalSeamImagePoint G side ∘ positiveEndIntoSeamSource d (endKnot (K := K) side)
  change (originalSeamMetric G side nu hnu).tensor (image p)
      (mfderiv coneCylinderModel (𝓡 4) image p u)
      (mfderiv coneCylinderModel (𝓡 4) image p v) = _
  have hs : ContMDiff coneCylinderModel (𝓡 4) ∞ image :=
    (originalSeamImagePoint_contMDiff G side).comp
      (positiveEndIntoSeamSource_contMDiff d (endKnot (K := K) side))
  have hmap : originalSeamRealCoordinates G side ∘ image =
      positiveCylinderInclusion (endKnot (K := K) side) := by
    funext q
    have h := congrArg (seamCylinderInclusion (d := d) (endKnot (K := K) side))
      (originalSeamCoordinates_imagePoint G side
        (positiveEndIntoSeamSource d (endKnot (K := K) side) q))
    exact h
  have hpoint : originalSeamRealCoordinates G side (image p) =
      positiveCylinderInclusion (endKnot (K := K) side) p := congrFun hmap p
  have hd := mfderiv_comp p
    ((originalSeamRealCoordinates_contMDiff G side (image p)).mdifferentiableAt (by simp))
    ((hs p).mdifferentiableAt (by simp))
  rw [hmap] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change mfderiv coneCylinderModel coneCylinderModel
      (positiveCylinderInclusion (endKnot (K := K) side)) p u =
    mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) (image p)
      (mfderiv coneCylinderModel (𝓡 4) image p u) at hu
  change mfderiv coneCylinderModel coneCylinderModel
      (positiveCylinderInclusion (endKnot (K := K) side)) p v =
    mfderiv (𝓡 4) coneCylinderModel (originalSeamRealCoordinates G side) (image p)
      (mfderiv coneCylinderModel (𝓡 4) image p v) at hv
  rw [originalSeamMetric_tensor_apply, ← hu, ← hv]
  rw [hpoint]

end KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOpenMetricPatch -/
section

/-!
Actual smooth metric interpolation across an open submanifold. The local
tensor is transported by the genuine inverse of the open inclusion, multiplied
by a smooth scalar whose ambient topological support lies in that open set,
and extended by zero. Compact support is not required.

This is a gluing lemma for supplied actual metrics and their proved smooth
quadratic forms. In the intended application those forms are supplied by the
qualified background partition construction and the actual seam metric. No
such extra premise is added to the original Geometry or Raw contracts.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOpenMetricPatch
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The real open inclusion and its actual set-theoretic inverse on its image. -/
def openInclusionHomeomorph (U : TopologicalSpace.Opens M) [Nonempty U] :
    OpenPartialHomeomorph U M :=
  U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M)

theorem openInclusionHomeomorph_source (U : TopologicalSpace.Opens M) [Nonempty U] :
    (openInclusionHomeomorph U).source = univ := rfl

theorem openInclusionHomeomorph_target (U : TopologicalSpace.Opens M) [Nonempty U] :
    (openInclusionHomeomorph U).target = U := by
  change (Subtype.val : U → M) '' univ = U
  rw [image_univ, Subtype.range_coe]

/-- The inverse is smooth because its actual inclusion agrees with the
identity on the actual image. No inverse-function theorem is repeated. -/
theorem openInclusionHomeomorph_symm_contMDiffOn
    (U : TopologicalSpace.Opens M) [Nonempty U] :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (openInclusionHomeomorph U).symm
      (openInclusionHomeomorph U).target := by
  intro q hq
  let H := openInclusionHomeomorph U
  have he : (Subtype.val : U → M) ∘ H.symm =ᶠ[𝓝 q] (id : M → M) := by
    filter_upwards [H.open_target.mem_nhds hq] with p hp
    exact H.right_inv hp
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ ((Subtype.val : U → M) ∘ H.symm) q :=
    contMDiffAt_id.congr_of_eventuallyEq he
  exact ((ContMDiffAt.subtypeVal_comp_iff U H.symm q).mp hs).contMDiffWithinAt

theorem openInclusionHomeomorph_symm_mfderiv_injective
    (U : TopologicalSpace.Opens M) [Nonempty U] (q : M) (hq : q ∈ U) :
    Injective (mfderiv (𝓡 n) (𝓡 n) (openInclusionHomeomorph U).symm q) := by
  have hD : (openInclusionHomeomorph U).MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := ∞)).contMDiffOn.mdifferentiableOn
        (by simp),
      (openInclusionHomeomorph_symm_contMDiffOn U).mdifferentiableOn (by simp)⟩
  have htarget : q ∈ (openInclusionHomeomorph U).target := by
    rw [openInclusionHomeomorph_target]
    exact hq
  exact (hD.symm.mfderiv_bijective htarget).injective

/-- The actual inverse derivative varies smoothly over the original open
image, as a map of actual tangent bundles. -/
theorem openInclusionInverse_tangentMap_contMDiffAt
    (U : TopologicalSpace.Opens M) [Nonempty U]
    (q : TangentBundle (𝓡 n) M) (hq : q.proj ∈ U) :
    ContMDiffAt (𝓡 n).tangent (𝓡 n).tangent ∞
      (tangentMap (𝓡 n) (𝓡 n) (openInclusionHomeomorph U).symm) q := by
  let H := openInclusionHomeomorph U
  have hqT : q.proj ∈ H.target := by
    rw [openInclusionHomeomorph_target]
    exact hq
  have hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ H.symm H.target :=
    openInclusionHomeomorph_symm_contMDiffOn U
  have hproj : ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun z : TangentBundle (𝓡 n) M => z.proj) := contMDiff_proj _
  have hTU : IsOpen {z : TangentBundle (𝓡 n) M | z.proj ∈ H.target} :=
    H.open_target.preimage hproj.continuous
  have hTW := ((hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    H.open_target.uniqueMDiffOn) q hqT).contMDiffAt (hTU.mem_nhds hqT)
  apply hTW.congr_of_eventuallyEq
  filter_upwards [hTU.mem_nhds hqT] with z hz
  have hfz : MDifferentiableAt (𝓡 n) (𝓡 n) H.symm z.proj :=
    ((hf z.proj hz).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (H.open_target.mem_nhds hz)
  exact (tangentMapWithin_eq_tangentMap (I := 𝓡 n) (I' := 𝓡 n)
    (f := H.symm) (s := H.target) (p := z)
    (H.open_target.uniqueMDiffOn z.proj hz) hfz).symm

/-- Extend only the local tensor. Its outside values are zero; smoothness is
claimed below only after applying the actual supported scalar weight. -/
def openMetricExtension (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (q : M) :
    TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ := by
  classical
  exact if hq : q ∈ U then
    letI : Nonempty U := ⟨⟨q,hq⟩⟩
    finiteDimensionalBilinearPullback
      (g.tensor ((openInclusionHomeomorph U).symm q))
      (mfderiv (𝓡 n) (𝓡 n) (openInclusionHomeomorph U).symm q)
  else 0

theorem openMetricExtension_apply (U : TopologicalSpace.Opens M) [Nonempty U]
    (g : SmoothMetric (n := n) U) (q : M) (hq : q ∈ U)
    (u v : TangentSpace (𝓡 n) q) :
    openMetricExtension U g q u v =
      g.tensor ((openInclusionHomeomorph U).symm q)
        (mfderiv (𝓡 n) (𝓡 n) (openInclusionHomeomorph U).symm q u)
        (mfderiv (𝓡 n) (𝓡 n) (openInclusionHomeomorph U).symm q v) := by
  classical
  unfold openMetricExtension
  rw [dif_pos hq]
  rfl

theorem openMetricExtension_zero (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (q : M) (hq : q ∉ U) :
    openMetricExtension U g q = 0 := by
  classical
  unfold openMetricExtension
  rw [dif_neg hq]

theorem openMetricExtension_symmetric (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (q : M) (u v : TangentSpace (𝓡 n) q) :
    openMetricExtension U g q u v = openMetricExtension U g q v u := by
  by_cases hq : q ∈ U
  · letI : Nonempty U := ⟨⟨q,hq⟩⟩
    rw [openMetricExtension_apply U g q hq, openMetricExtension_apply U g q hq]
    exact g.symmetric _ _ _
  · rw [openMetricExtension_zero U g q hq]
    rfl

theorem openMetricExtension_positive (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (q : M) (hq : q ∈ U)
    (v : TangentSpace (𝓡 n) q) (hv : v ≠ 0) :
    0 < openMetricExtension U g q v v := by
  letI : Nonempty U := ⟨⟨q,hq⟩⟩
  rw [openMetricExtension_apply U g q hq]
  apply g.positive
  intro hzero
  apply hv
  apply openInclusionHomeomorph_symm_mfderiv_injective U q hq
  simpa only [map_zero] using hzero

theorem openMetricExtension_nonneg (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (q : M) (v : TangentSpace (𝓡 n) q) :
    0 ≤ openMetricExtension U g q v v := by
  by_cases hq : q ∈ U
  · by_cases hv : v = 0
    · subst v
      simp only [map_zero, ContinuousLinearMap.zero_apply, le_refl]
    · exact (openMetricExtension_positive U g q hq v hv).le
  · rw [openMetricExtension_zero U g q hq]
    simp only [ContinuousLinearMap.zero_apply, le_refl]

def weightedOpenMetricTensor (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (chi : M → ℝ) (q : M) :
    TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ :=
  chi q • openMetricExtension U g q

theorem weightedOpenMetricTensor_apply (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (chi : M → ℝ) (q : M)
    (u v : TangentSpace (𝓡 n) q) :
    weightedOpenMetricTensor U g chi q u v = chi q * openMetricExtension U g q u v := by
  simp only [weightedOpenMetricTensor, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Only the ambient topological support condition is used. The local
metric need not have compact support and its zero extension need not be smooth. -/
theorem weightedOpenMetricTensor_quadratic_contMDiff
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (hquad : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) U => g.tensor z.proj z.2 z.2))
    (chi : M → ℝ) (hchi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ U) :
    ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => weightedOpenMetricTensor U g chi z.proj z.2 z.2) := by
  have hproj : ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun z : TangentBundle (𝓡 n) M => z.proj) := contMDiff_proj _
  intro q
  by_cases hq : q.proj ∈ tsupport chi
  · have hqU : q.proj ∈ U := hsupp hq
    letI : Nonempty U := ⟨⟨q.proj,hqU⟩⟩
    have hlocal := hquad.contMDiffAt.comp q
      (openInclusionInverse_tangentMap_contMDiffAt U q hqU)
    have h := ((hchi.comp hproj).contMDiffAt).mul hlocal
    apply h.congr_of_eventuallyEq
    filter_upwards [(U.isOpen.preimage hproj.continuous).mem_nhds hqU] with z hz
    rw [weightedOpenMetricTensor_apply, openMetricExtension_apply U g z.proj hz]
    rfl
  · have hz : (fun z : TangentBundle (𝓡 n) M => chi z.proj) =ᶠ[𝓝 q] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hq).comp_tendsto (hproj.continuous.tendsto q)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with z hzero
    rw [weightedOpenMetricTensor_apply]
    simp only [hzero, Pi.zero_apply, zero_mul]

def patchedOpenMetricTensor (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (background : SmoothMetric (n := n) M)
    (chi : M → ℝ) (q : M) :
    TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ :=
  (1 - chi q) • background.tensor q + weightedOpenMetricTensor U g chi q

theorem patchedOpenMetricTensor_apply (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (background : SmoothMetric (n := n) M)
    (chi : M → ℝ) (q : M) (u v : TangentSpace (𝓡 n) q) :
    patchedOpenMetricTensor U g background chi q u v =
      (1 - chi q) * background.tensor q u v + chi q * openMetricExtension U g q u v := by
  simp only [patchedOpenMetricTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, weightedOpenMetricTensor_apply]

theorem patchedOpenMetricTensor_symmetric (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (background : SmoothMetric (n := n) M)
    (chi : M → ℝ) (q : M) (u v : TangentSpace (𝓡 n) q) :
    patchedOpenMetricTensor U g background chi q u v =
      patchedOpenMetricTensor U g background chi q v u := by
  rw [patchedOpenMetricTensor_apply, patchedOpenMetricTensor_apply,
    background.symmetric q u v, openMetricExtension_symmetric U g q u v]

theorem patchedOpenMetricTensor_positive (U : TopologicalSpace.Opens M)
    (g : SmoothMetric (n := n) U) (background : SmoothMetric (n := n) M)
    (chi : M → ℝ) (hbound : ∀ q, chi q ∈ Icc (0 : ℝ) 1)
    (hsupp : tsupport chi ⊆ U) (q : M) (v : TangentSpace (𝓡 n) q) (hv : v ≠ 0) :
    0 < patchedOpenMetricTensor U g background chi q v v := by
  rw [patchedOpenMetricTensor_apply]
  have hb : 0 < background.tensor q v v := background.positive q v hv
  have he : 0 ≤ openMetricExtension U g q v v := openMetricExtension_nonneg U g q v
  rcases lt_or_eq_of_le (hbound q).2 with hlt | hone
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hb)
      (mul_nonneg (hbound q).1 he)
  · have hne : chi q ≠ 0 := by rw [hone]; exact one_ne_zero
    have hq : q ∈ U := hsupp (subset_closure (mem_support.mpr hne))
    have hp := openMetricExtension_positive U g q hq v hv
    rw [hone]
    simpa only [sub_self, zero_mul, one_mul, zero_add] using hp

/-- Smoothness is proved on the actual tangent bundle. The two quadratic
smoothness inputs are subsequently supplied by constructed metrics. -/
theorem patchedOpenMetricTensor_quadratic_contMDiff
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M)
    (hquad : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) U => g.tensor z.proj z.2 z.2))
    (hbackground : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => background.tensor z.proj z.2 z.2))
    (chi : M → ℝ) (hchi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ U) :
    ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M =>
        patchedOpenMetricTensor U g background chi z.proj z.2 z.2) := by
  have hproj : ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun z : TangentBundle (𝓡 n) M => z.proj) := contMDiff_proj _
  have hweight : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => (1 : ℝ) - chi z.proj) :=
    contMDiff_const.sub (hchi.comp hproj)
  have h := (hweight.mul hbackground).add
    (weightedOpenMetricTensor_quadratic_contMDiff U g hquad chi hchi hsupp)
  apply h.congr
  intro z
  simp only [Pi.add_apply, Pi.mul_apply, patchedOpenMetricTensor_apply,
    weightedOpenMetricTensor_apply]

theorem patchedOpenMetricTensor_polarization
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M) (chi : M → ℝ)
    (q : M) (u v : TangentSpace (𝓡 n) q) :
    patchedOpenMetricTensor U g background chi q u v =
      (patchedOpenMetricTensor U g background chi q (u + v) (u + v) -
        patchedOpenMetricTensor U g background chi q u u -
        patchedOpenMetricTensor U g background chi q v v) / 2 := by
  simp only [map_add, add_apply]
  rw [patchedOpenMetricTensor_symmetric U g background chi q v u]
  ring

theorem patchedOpenMetricTensor_coefficients_smooth
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M)
    (hquad : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) U => g.tensor z.proj z.2 z.2))
    (hbackground : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => background.tensor z.proj z.2 z.2))
    (chi : M → ℝ) (hchi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ U) (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞
      (fun x : Model n => patchedOpenMetricTensor U g background chi
        ((extChartAt (𝓡 n) a).symm x) (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 n) a).target := by
  have hc (w : Model n) : ContDiffOn ℝ ∞
      (fun x : Model n => patchedOpenMetricTensor U g background chi
        ((extChartAt (𝓡 n) a).symm x)
        (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 n) a).target :=
    ((patchedOpenMetricTensor_quadratic_contMDiff U g background hquad hbackground
      chi hchi hsupp).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin n) ℝ i +
      EuclideanSpace.basisFun (Fin n) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin n) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin n) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (patchedOpenMetricTensor_polarization U g background chi
      ((extChartAt (𝓡 n) a).symm x) (chartFrame a x i) (chartFrame a x j))

/-- A complete global smooth metric obtained from the actual local metric and
an actual ambient weight. All four original SmoothMetric fields are supplied. -/
def patchedOpenSmoothMetric
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M)
    (hquad : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) U => g.tensor z.proj z.2 z.2))
    (hbackground : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 n) M => background.tensor z.proj z.2 z.2))
    (chi : M → ℝ) (hchi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ chi)
    (hbound : ∀ q, chi q ∈ Icc (0 : ℝ) 1) (hsupp : tsupport chi ⊆ U) :
    SmoothMetric (n := n) M where
  tensor := patchedOpenMetricTensor U g background chi
  symmetric := patchedOpenMetricTensor_symmetric U g background chi
  positive := patchedOpenMetricTensor_positive U g background chi hbound hsupp
  coefficients_smooth := patchedOpenMetricTensor_coefficients_smooth
    U g background hquad hbackground chi hchi hsupp

theorem patchedOpenMetricTensor_apply_of_weight_zero
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M) (chi : M → ℝ)
    (q : M) (hq : chi q = 0) (u v : TangentSpace (𝓡 n) q) :
    patchedOpenMetricTensor U g background chi q u v = background.tensor q u v := by
  rw [patchedOpenMetricTensor_apply, hq]
  simp only [sub_zero, one_mul, zero_mul, add_zero]

theorem patchedOpenMetricTensor_apply_of_weight_one
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M) (chi : M → ℝ)
    (q : M) (hq : chi q = 1) (u v : TangentSpace (𝓡 n) q) :
    patchedOpenMetricTensor U g background chi q u v = openMetricExtension U g q u v := by
  rw [patchedOpenMetricTensor_apply, hq]
  simp only [sub_self, zero_mul, one_mul, zero_add]

/-- Exact pullback along the real open inclusion at a point where the
ambient weight is one. The inverse derivative is eliminated by the actual
chain rule, rather than identifying different tangent carriers by assumption. -/
theorem patchedOpenMetricTensor_inclusion_pullback
    (U : TopologicalSpace.Opens M) (g : SmoothMetric (n := n) U)
    (background : SmoothMetric (n := n) M) (chi : M → ℝ)
    (p : U) (hp : chi p.val = 1) (u v : TangentSpace (𝓡 n) p) :
    patchedOpenMetricTensor U g background chi p.val
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) p u)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) p v) =
      g.tensor p u v := by
  letI : Nonempty U := ⟨p⟩
  let H := openInclusionHomeomorph U
  have hmap : H.symm ∘ (Subtype.val : U → M) = (id : U → U) := by
    funext z
    exact H.left_inv (mem_univ z)
  have hpoint : H.symm p.val = p := congrFun hmap p
  have hpT : p.val ∈ H.target := by
    rw [openInclusionHomeomorph_target]
    exact p.property
  have hinv : MDifferentiableAt (𝓡 n) (𝓡 n) H.symm p.val :=
    (((openInclusionHomeomorph_symm_contMDiffOn U) p.val hpT).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt (H.open_target.mem_nhds hpT)
  have hi : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : U → M) p :=
    ((contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := ∞)) p).mdifferentiableAt (by simp)
  have hd := mfderiv_comp p hinv hi
  rw [hmap, mfderiv_id] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change u = mfderiv (𝓡 n) (𝓡 n) H.symm p.val
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) p u) at hu
  change v = mfderiv (𝓡 n) (𝓡 n) H.symm p.val
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) p v) at hv
  rw [patchedOpenMetricTensor_apply_of_weight_one U g background chi p.val hp,
    openMetricExtension_apply U g p.val p.property, ← hu, ← hv]
  rw [hpoint]

end KnotHolonomy.ContractRevision20261025.NativeOpenMetricPatch

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOpenMetricPatch -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryProductEndMetric -/
section

/-!
Construct a global smooth metric on the SAME given completion complement by
patching the two actual whole-seam metrics into a constructed subordinate
partition background. The actual seam images are disjoint and each ambient
weight is one on every original positive end time. Interpolation therefore
takes place only on the negative compact-collar side, with its original sign.

The final result constructs the metric and proves the actual parametrized
product pairing on BOTH whole positive ends. No metric agreement certificate,
compactness of an infinite end, extra atlas on G, or arbitrary tangent norm is
an input. Joint cone normal form, normal reduction, eta/reference compatibility
and the remaining full Raw construction are separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeGivenGeometryProductEndMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric
open KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeOpenMetricPatch

variable {K : Representative} {d : ImmersedDisk K}

/-- Restrict the constructed ambient weight to the actual complement. The
topological support inclusion follows from continuity of the real inclusion. -/
theorem exists_complementEndMetricCutoff (G : Completion.Geometry d) (side : Bool) :
    ∃ chi : ASDGeometry.Complement G → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ chi ∧
      (∀ q, chi q ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : OriginalEndSource (endKnot (K := K) side),
        chi (originalEndPoint G side p) = 1) ∧
      tsupport chi ⊆ originalPuncturedSeamOpen G side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨chi, hchi, hbound, hone, hsupp⟩ := exists_originalEndMetricCutoff G side
  refine ⟨chi ∘ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d),
    hchi.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)),
    (fun q => hbound q.val), ?_, ?_⟩
  · intro p
    exact hone (p.2.val, p.1)
  · intro q hq
    apply (mem_originalPuncturedSeamOpen G side q).mpr
    exact hsupp ((tsupport_comp_subset_preimage chi
      (continuous_subtype_val : Continuous
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d))) hq)

/-- The two actual open subsets used for metric interpolation are disjoint,
by the original full-collar result, including their infinite end portions. -/
theorem originalPuncturedSeamOpen_disjoint (G : Completion.Geometry d) :
    Disjoint (originalPuncturedSeamOpen G true : Set (ASDGeometry.Complement G))
      (originalPuncturedSeamOpen G false : Set (ASDGeometry.Complement G)) := by
  apply Set.disjoint_left.mpr
  intro q ht hf
  exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
    ((mem_originalPuncturedSeamOpen G true q).mp ht)
    ((mem_originalPuncturedSeamOpen G false q).mp hf)

/-- A global metric is actually constructed. The entire original positive
time domain is retained, with the literal input knot and fixed unknot and the
same patched cylinder pairing. The displayed quadratic smoothness is proved,
not demanded as an extra assumption on the given completion. -/
theorem exists_originalWholePositiveEndMetric
    (G : Completion.Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    ∃ g : ASDGeometry.Metric G,
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          g.tensor z.proj z.2 z.2) ∧
      ∀ (side : Bool) (p : OriginalEndSource (endKnot (K := K) side))
        (u v : TangentSpace coneCylinderModel p),
        g.tensor (originalEndPoint G side p)
          (mfderiv coneCylinderModel (𝓡 4) (originalEndPoint G side) p u)
          (mfderiv coneCylinderModel (𝓡 4) (originalEndPoint G side) p v) =
        patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
          (positiveCylinderInclusion (endKnot (K := K) side) p)
          (mfderiv coneCylinderModel coneCylinderModel
            (positiveCylinderInclusion (endKnot (K := K) side)) p u)
          (mfderiv coneCylinderModel coneCylinderModel
            (positiveCylinderInclusion (endKnot (K := K) side)) p v) := by
  classical
  letI : LocallyCompactSpace (ASDGeometry.Complement G) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement G)
  obtain ⟨rho, hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ
    (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).source)
    (fun a => isOpen_extChartAt_source a)
    (show (univ : Set (ASDGeometry.Complement G)) ⊆
      ⋃ a : ASDGeometry.Complement G, (extChartAt (𝓡 4) a).source from by
      intro p _
      exact mem_iUnion_of_mem p (mem_extChartAt_source p))
  let bg : ASDGeometry.Metric G := partitionSmoothMetric rho hrho
  have hbg : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        bg.tensor z.proj z.2 z.2) :=
    partitionMetricTensor_quadratic_contMDiff rho hrho
  have hc : ∀ side : Bool, ∃ chi : ASDGeometry.Complement G → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ chi ∧
      (∀ q, chi q ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : OriginalEndSource (endKnot (K := K) side),
        chi (originalEndPoint G side p) = 1) ∧
      tsupport chi ⊆ originalPuncturedSeamOpen G side :=
    exists_complementEndMetricCutoff G
  choose chi hchi hbound hone hsupp using hc
  let gs (side : Bool) := originalSeamMetric G side nu hnu
  have hgs (side : Bool) : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (originalPuncturedSeamOpen G side) =>
        (gs side).tensor z.proj z.2 z.2) :=
    originalSeamMetricTensor_quadratic_contMDiff G side nu
  let innerMetric : ASDGeometry.Metric G :=
    patchedOpenSmoothMetric (originalPuncturedSeamOpen G false) (gs false) bg
      (hgs false) hbg (chi false) (hchi false) (hbound false) (hsupp false)
  have hinner : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        innerMetric.tensor z.proj z.2 z.2) :=
    patchedOpenMetricTensor_quadratic_contMDiff
      (originalPuncturedSeamOpen G false) (gs false) bg
      (hgs false) hbg (chi false) (hchi false) (hsupp false)
  let g : ASDGeometry.Metric G :=
    patchedOpenSmoothMetric (originalPuncturedSeamOpen G true) (gs true) innerMetric
      (hgs true) hinner (chi true) (hchi true) (hbound true) (hsupp true)
  have hg : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
        g.tensor z.proj z.2 z.2) :=
    patchedOpenMetricTensor_quadratic_contMDiff
      (originalPuncturedSeamOpen G true) (gs true) innerMetric
      (hgs true) hinner (chi true) (hchi true) (hsupp true)
  have hrestriction (side : Bool) (q : originalPuncturedSeamOpen G side)
      (hq : chi side q.val = 1) (u v : TangentSpace (𝓡 4) q) :
      g.tensor q.val
        (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : originalPuncturedSeamOpen G side → ASDGeometry.Complement G) q u)
        (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : originalPuncturedSeamOpen G side → ASDGeometry.Complement G) q v) =
        (gs side).tensor q u v := by
    cases side with
    | false =>
        have hz : chi true q.val = 0 := by
          by_contra hn
          have htrue : q.val ∈ originalPuncturedSeamOpen G true :=
            hsupp true (subset_closure (mem_support.mpr hn))
          exact Set.disjoint_left.mp (originalPuncturedSeamOpen_disjoint G) htrue q.property
        change patchedOpenMetricTensor (originalPuncturedSeamOpen G true) (gs true)
          innerMetric (chi true) q.val _ _ = _
        rw [patchedOpenMetricTensor_apply_of_weight_zero _ _ _ _ q.val hz]
        exact patchedOpenMetricTensor_inclusion_pullback
          (originalPuncturedSeamOpen G false) (gs false) bg (chi false) q hq u v
    | true =>
        exact patchedOpenMetricTensor_inclusion_pullback
          (originalPuncturedSeamOpen G true) (gs true) innerMetric (chi true) q hq u v
  refine ⟨g, hg, ?_⟩
  intro side p u v
  let image : OriginalEndSource (endKnot (K := K) side) → originalPuncturedSeamOpen G side :=
    originalSeamImagePoint G side ∘ positiveEndIntoSeamSource d (endKnot (K := K) side)
  have himage : ContMDiff coneCylinderModel (𝓡 4) ∞ image :=
    (originalSeamImagePoint_contMDiff G side).comp
      (positiveEndIntoSeamSource_contMDiff d (endKnot (K := K) side))
  have hmap : (Subtype.val : originalPuncturedSeamOpen G side → ASDGeometry.Complement G) ∘
      image = originalEndPoint G side := by
    funext z
    exact originalSeamPoint_positive G side z
  have hpoint : (image p).val = originalEndPoint G side p := congrFun hmap p
  have hweight : chi side (image p).val = 1 := by
    rw [hpoint]
    exact hone side p
  have hd := mfderiv_comp p
    (((contMDiff_subtype_val (I := 𝓡 4) (U := originalPuncturedSeamOpen G side)
      (n := ∞)) (image p)).mdifferentiableAt (by simp))
    ((himage p).mdifferentiableAt (by simp))
  rw [hmap] at hd
  have hu := DFunLike.congr_fun hd u
  have hv := DFunLike.congr_fun hd v
  change mfderiv coneCylinderModel (𝓡 4) (originalEndPoint G side) p u =
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : originalPuncturedSeamOpen G side → ASDGeometry.Complement G) (image p)
      (mfderiv coneCylinderModel (𝓡 4) image p u) at hu
  change mfderiv coneCylinderModel (𝓡 4) (originalEndPoint G side) p v =
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : originalPuncturedSeamOpen G side → ASDGeometry.Complement G) (image p)
      (mfderiv coneCylinderModel (𝓡 4) image p v) at hv
  have h := hrestriction side (image p) hweight
    (mfderiv coneCylinderModel (𝓡 4) image p u)
    (mfderiv coneCylinderModel (𝓡 4) image p v)
  rw [← hu, ← hv, hpoint] at h
  exact h.trans (originalSeamMetric_positive_pullback G side nu hnu p u v)

end KnotHolonomy.ContractRevision20261025.NativeGivenGeometryProductEndMetric

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryProductEndMetric -/
