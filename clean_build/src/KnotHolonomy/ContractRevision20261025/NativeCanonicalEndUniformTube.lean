import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse

/-!
The entire original uniform end tube as a genuine partial diffeomorphism in
the GIVEN completion. Its source is all longitudes and all original positive
times with the unchanged original uniform normal-radius bound.

The map is globally injective and open on this exact source. Its actual global
inverse is smooth because, at each image point, it agrees on a neighborhood
with the already constructed actual local inverse. Local inverse neighborhoods
are used only in the proof of smoothness; they do not shrink the retained
global tube source or introduce a point-dependent normal radius.

No metric, connection, orientation or desired inverse is an additional input.
This fresh source and its fresh local-inverse dependency remain unqualified.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse

variable {K : Representative} {d : ImmersedDisk K}

/-- The full original uniform tube source, without a local inverse restriction. -/
def uniformEndSource (L : Representative) (side : Bool) : TopologicalSpace.Opens EndTubeSource :=
  ⟨{q | q.1 ∈ tubeDomainOpen (endKnot (K := L) side)},
    (tubeDomainOpen (endKnot (K := L) side)).isOpen.preimage continuous_fst⟩

theorem mem_uniformEndSource (L : Representative) (side : Bool) (q : EndTubeSource) :
    q ∈ uniformEndSource L side ↔ ‖q.1.2‖ < tubeRadius (endKnot (K := L) side) := Iff.rfl

theorem endTube_injOn_uniform (G : Completion.Geometry d) (side : Bool) :
    InjOn (endTube d side) (uniformEndSource K side) := by
  intro p hp q hq he
  have hi : ((⟨p.1,hp⟩,p.2) : EndTubeDomain K side) = (⟨q.1,hq⟩,q.2) :=
    (restrictedEndTube_openEmbedding G side).injective he
  exact Prod.ext
    (congrArg (fun w : EndTubeDomain K side => w.1.val) hi)
    (congrArg (fun w : EndTubeDomain K side => w.2) hi)

/-- Every point of this SAME full source has an actual smooth local inverse. -/
theorem endTube_isLocalDiffeomorphOn_uniform (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsLocalDiffeomorphOn endTubeModel (𝓡 4) ∞ (endTube d side)
      (uniformEndSource K side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => endTube_isLocalDiffeomorphAt G side q q.property

/-- Openness of the actual restricted whole map, from the actual local inverses. -/
theorem endTube_isOpenMap_restrict_uniform (G : Completion.Geometry d) (side : Bool) :
    IsOpenMap ((uniformEndSource K side : Set EndTubeSource).domRestrict (endTube d side)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (uniformEndSource K side).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := (endTube_isLocalDiffeomorphOn_uniform G side).isLocalHomeomorphOn.map_nhds_eq p.2
  change 𝓝 (endTube d side p) ≤ Filter.map ((endTube d side) ∘ Subtype.val) (𝓝 p)
  rw [← Filter.map_map,hs,ht]

/-- The actual whole-map inverse on the entire actual open image. -/
def uniformEndHomeomorph (G : Completion.Geometry d) (side : Bool) :
    OpenPartialHomeomorph EndTubeSource (Completion.Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : Nonempty EndTubeSource :=
    ⟨((Circle.exp 0, 0),
      (⟨1, by change (0 : ℝ) < 1; exact zero_lt_one⟩ : Completion.PositiveTime))⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((endTube_injOn_uniform G side).toPartialEquiv (endTube d side) (uniformEndSource K side))
    (endTube_smooth G side).continuous.continuousOn
    (endTube_isOpenMap_restrict_uniform G side) (uniformEndSource K side).isOpen

theorem uniformEndHomeomorph_apply (G : Completion.Geometry d) (side : Bool)
    (q : EndTubeSource) : uniformEndHomeomorph G side q = endTube d side q := rfl

theorem uniformEndHomeomorph_source (G : Completion.Geometry d) (side : Bool) :
    (uniformEndHomeomorph G side).source = (uniformEndSource K side : Set EndTubeSource) := rfl

theorem uniformEndHomeomorph_target (G : Completion.Geometry d) (side : Bool) :
    (uniformEndHomeomorph G side).target =
      endTube d side '' (uniformEndSource K side : Set EndTubeSource) := rfl

/-- The image is exactly the range of the original restricted tube map. -/
theorem uniformEndHomeomorph_target_eq_range (G : Completion.Geometry d) (side : Bool) :
    (uniformEndHomeomorph G side).target = range (restrictedEndTube d side) := by
  rw [uniformEndHomeomorph_target]
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(⟨q.1,hq⟩,q.2),rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨(q.1.val,q.2),q.1.property,rfl⟩

/-- Smoothness of the actual global inverse, without changing the full source.
This is the original uniform-knot-tube local-inverse agreement argument. -/
theorem uniformEndHomeomorph_contMDiffOn_symm (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) endTubeModel ∞ (uniformEndHomeomorph G side).symm
      (uniformEndHomeomorph G side).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y hy
  let H := uniformEndHomeomorph G side
  have hx : H.symm y ∈ (uniformEndSource K side : Set EndTubeSource) := H.map_target hy
  let h := endTube_isLocalDiffeomorphOn_uniform G side ⟨H.symm y,hx⟩
  have hT : endTube d side (H.symm y) = y := H.right_inv hy
  have hInv : ContMDiffAt (𝓡 4) endTubeModel ∞ h.localInverse y := by
    exact (congrArg (fun p : Completion.Ambient d =>
      ContMDiffAt (𝓡 4) endTubeModel ∞ h.localInverse p) hT).mp h.contMDiffAt_localInverse
  have hHcont : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 y, H.symm z ∈ h.localInverse.target :=
    hHcont.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hTarget : ∀ᶠ z in 𝓝 y, z ∈ H.target := H.open_target.mem_nhds hy
  have heq : H.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNear,hTarget] with z hz ht
    have hzT : endTube d side (H.symm z) = z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- A genuine partial diffeomorphism on the entire original uniform source. -/
def uniformEndDiffeomorph (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    PartialDiffeomorph endTubeModel (𝓡 4) EndTubeSource (Completion.Ambient d) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    { toPartialEquiv := (uniformEndHomeomorph G side).toPartialEquiv
      open_source := (uniformEndHomeomorph G side).open_source
      open_target := (uniformEndHomeomorph G side).open_target
      contMDiffOn_toFun := (endTube_smooth G side).contMDiffOn
      contMDiffOn_invFun := uniformEndHomeomorph_contMDiffOn_symm G side }

theorem uniformEndDiffeomorph_source (G : Completion.Geometry d) (side : Bool) :
    (uniformEndDiffeomorph G side).source = (uniformEndSource K side : Set EndTubeSource) := rfl

theorem uniformEndDiffeomorph_apply (G : Completion.Geometry d) (side : Bool)
    (q : EndTubeSource) : uniformEndDiffeomorph G side q = endTube d side q := rfl

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube
