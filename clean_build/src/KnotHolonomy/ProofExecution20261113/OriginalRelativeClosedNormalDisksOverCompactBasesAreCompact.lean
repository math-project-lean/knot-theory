import KnotHolonomy.ProofExecution20261113.OriginalOrientedSurfaceChartsParametrizeEveryRelativeNormalDisk
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open OriginalASDLinearizationToNativeFredholm
open OriginalOrientedNormalFramesTrivializeTheRelativeMetric

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeClosedNormalDisksOverCompactBasesAreCompact

-- Shrink each frame domain before extracting a finite subcover.  Intersecting
-- with the original base then gives compact pieces still in a single domain.
private theorem compactPieces {B : Type} [TopologicalSpace B] [RegularSpace B]
    (U : B → Set B) (ho : ∀ a, IsOpen (U a)) (ha : ∀ a, a ∈ U a)
    (C : Set B) (hc : IsCompact C) :
    ∃ (s : Finset B) (D : B → Set B),
      (∀ a, IsCompact (D a)) ∧
      (∀ a, D a ⊆ U a) ∧
      (∀ a, D a ⊆ C) ∧
      C ⊆ ⋃ a ∈ s, D a := by
  classical
  have shrink (a : B) :
      ∃ V : Set B, IsOpen V ∧ a ∈ V ∧ closure V ⊆ U a := by
    have hs : IsCompact ({a} : Set B) := isCompact_singleton
    obtain ⟨V, hv, hav, hcl⟩ := hs.exists_isOpen_closure_subset
      ((ho a).mem_nhdsSet.mpr (singleton_subset_iff.mpr (ha a)))
    exact ⟨V, hv, hav (mem_singleton a), hcl⟩
  choose V hv hav hcl using shrink
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V hv
    (fun a _ => mem_iUnion.mpr ⟨a, hav a⟩)
  refine ⟨s, fun a => C ∩ closure (V a), fun _ => hc.inter_right isClosed_closure,
    fun a _ hx => hcl a hx.2, fun _ _ hx => hx.1, ?_⟩
  intro p hp
  obtain ⟨a, has, hpa⟩ := mem_iUnion₂.mp (hs hp)
  exact mem_iUnion₂.mpr ⟨a, has, hp, subset_closure hpa⟩

-- Work with the actual partial diffeomorphism.  The closed ball may have
-- radius zero, and there is no bound on the radius from the chart itself.
set_option maxHeartbeats 600000 in
private theorem frameDisk :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (a : Completion.Surface d) (D : Set (Completion.Surface d)),
    IsCompact D → D ⊆ localBaseSet d a → ∀ R : ℝ, 0 ≤ R →
    IsCompact {x : NormalTotal d | x.proj ∈ D ∧ q x ≤ R ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro a D hD hsub R hR
  let S := localBaseSet d a ×ˢ (Set.univ : Set (Model 2))
  let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' localBaseSet d a
  let B := D ×ˢ Metric.closedBall (0 : Model 2) R
  let A := {x : NormalTotal d | x.proj ∈ D ∧ q x ≤ R ^ 2}
  obtain ⟨_, _, _, _, _, _, _, hr, hn, hni, j, hjs, _, hj, hji⟩ :=
    oriented_normal_frames_trivialize_the_relative_metric d a
  have hBS : B ⊆ S := fun _ hz => ⟨hsub hz.1, mem_univ _⟩
  have hBj : B ⊆ j.source := by
    rw [hjs]
    exact hBS
  have hcompact : IsCompact B := hD.prod (isCompact_closedBall _ _)
  have hforward : MapsTo j B A := by
    intro z hz
    rw [hj z]
    refine ⟨hz.1, ?_⟩
    have hb : ‖z.2‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show z.2 ∈ Metric.closedBall (0 : Model 2) R from hz.2)
    exact (hn z (hBS hz)).le.trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  have hbackward : A ⊆ j '' B := by
    intro x hx
    have hxT : x ∈ T := hsub hx.1
    refine ⟨j.symm x, ?_, ?_⟩
    · rw [hji x]
      refine ⟨hx.1, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_sq_le_sq ((hni x hxT).le.trans hx.2) hR
    · rw [hj, hji]
      exact hr hxT
  have heq : A = j '' B := Subset.antisymm hbackward hforward.image_subset
  change IsCompact A
  rw [heq]
  exact hcompact.image_of_continuousOn (j.contMDiffOn_toFun.continuousOn.mono hBj)

-- This gluing step does not assume that the total space is compact or
-- that the projection has compact fibers before restriction to the disk.
set_option maxHeartbeats 600000 in
private theorem compactDisk :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (C : Set (Completion.Surface d)), IsCompact C → ∀ R : ℝ, 0 ≤ R →
    IsCompact {x : NormalTotal d | x.proj ∈ C ∧ q x ≤ R ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro C hc R hR
  let := G.surfaceT2
  let : LocallyCompactSpace (Completion.Surface d) :=
    ChartedSpace.locallyCompactSpace (Model 2) _
  obtain ⟨s, D, hD, hU, hC, hcover⟩ := compactPieces (localBaseSet d)
    (localBaseSet_isOpen d) (localBaseSet_self d) C hc
  let P (a : Completion.Surface d) := {x : NormalTotal d | x.proj ∈ D a ∧ q x ≤ R ^ 2}
  have hp (a : Completion.Surface d) : IsCompact (P a) :=
    frameDisk d a (D a) (hD a) (hU a) R hR
  have heq : {x : NormalTotal d | x.proj ∈ C ∧ q x ≤ R ^ 2} = ⋃ a ∈ s, P a := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcover hx.1)
      exact mem_iUnion₂.mpr ⟨a, ha, hxa, hx.2⟩
    · intro x hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact ⟨hC a hxa.1, hxa.2⟩
  change IsCompact {x : NormalTotal d | x.proj ∈ C ∧ q x ≤ R ^ 2}
  rw [heq]
  exact s.isCompact_biUnion (fun a _ => hp a)

-- The height is the one on the original completed ambient space.
-- A possibly negative cutoff is allowed by first increasing it to zero.
set_option maxHeartbeats 600000 in
private theorem surfaceLevels {K : Representative} (d : ImmersedDisk K) :
    let h := actualCompletedHeight d
    (∀ L : ℝ, IsCompact {p : Completion.Surface d | h (Completion.surfaceMap d p) ≤ L}) ∧
    ∀ p ∈ range (Completion.surfaceCore d), h (Completion.surfaceMap d p) = 0 := by
  constructor
  · intro L
    have hcompact : IsCompact {y : Completion.Ambient d | actualCompletedHeight d y ≤ L} := by
      refine (actualCompletedHeight_sublevel_isCompact d (max 0 L)
        (le_max_left _ _)).of_isClosed_subset
        (isClosed_le (actualCompletedHeight_continuous d) continuous_const) ?_
      intro y hy
      exact le_trans (show actualCompletedHeight d y ≤ L from hy) (le_max_right _ _)
    exact (CompletionSurfaceTopology.completion_surface_closed_embedding d).isCompact_preimage
      hcompact
  · rintro _ ⟨p, rfl⟩
    rw [Completion.surfaceMap_core, actualCompletedHeight_core]

set_option maxHeartbeats 600000 in
theorem relative_closed_normal_disks_over_compact_bases_are_compact :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  (∀ (C : Set (Completion.Surface d)), IsCompact C → ∀ R : ℝ, 0 ≤ R →
    IsCompact {x : NormalTotal d | x.proj ∈ C ∧ q x ≤ R ^ 2}) ∧
  (∀ L : ℝ, IsCompact {p : Completion.Surface d | h (Completion.surfaceMap d p) ≤ L}) ∧
  (∀ p ∈ range (Completion.surfaceCore d), h (Completion.surfaceMap d p) = 0) ∧
  ∀ (L R : ℝ), 0 ≤ R →
    IsCompact {x : NormalTotal d | h (Completion.surfaceMap d x.proj) ≤ L ∧ q x ≤ R ^ 2} := by
  intro K d
  obtain ⟨hlevels, hcore⟩ := surfaceLevels d
  refine ⟨compactDisk d, hlevels, hcore, ?_⟩
  intro L R hR
  exact compactDisk d _ (hlevels L) R hR

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  (∀ (C : Set (Completion.Surface d)), IsCompact C → ∀ R : ℝ, 0 ≤ R →
    IsCompact {x : NormalTotal d | x.proj ∈ C ∧ q x ≤ R ^ 2}) ∧
  (∀ L : ℝ, IsCompact {p : Completion.Surface d | h (Completion.surfaceMap d p) ≤ L}) ∧
  (∀ p ∈ range (Completion.surfaceCore d), h (Completion.surfaceMap d p) = 0) ∧
  ∀ (L R : ℝ), 0 ≤ R →
    IsCompact {x : NormalTotal d | h (Completion.surfaceMap d x.proj) ≤ L ∧ q x ≤ R ^ 2} := relative_closed_normal_disks_over_compact_bases_are_compact

end KnotHolonomy.ProofExecution20261113.OriginalRelativeClosedNormalDisksOverCompactBasesAreCompact
