import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalLocalFrames
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
SOURCE ONLY: this draft has not been elaborated or run in Lean.
M319 is an actual strict parent; the M327 local-frame source is not yet kernel
accepted at the time of this draft. No success is inferred from that import.

All total spaces below are literal subtypes of the original X x E4 product.
Their topologies are the inherited product/subspace topologies by definition.
A local chart is built from an actual M327 isometric frame and its two explicit
inner-product coordinates. No new vector-bundle topology is installed.

The normal relation is closed by the actual continuous normal-projector fixed
point equation. CompactSpace X is used only for the final unit-space compactness
result. There is no orientation, global-frame, circle-action or tube assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace

open Task0304ActualPacketNormalPlanes Task0304ActualNormalLocalFrames

/-- Literal normal vectors over the original base, with its inherited subtype topology. -/
abbrev normalTotalSpace (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) : Type u :=
  {z : X × SphereChart.E4 // z.2 ∈ normalPlane X i z.1}

/-- Literal unit normal vectors; no separate bundle topology is chosen. -/
abbrev unitNormalTotalSpace (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) : Type u :=
  {z : X × SphereChart.E4 // z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ = 1}

/-- The actual first-coordinate projection. -/
def normalProjection (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) : normalTotalSpace X i → X := fun z => z.val.1

/-- The actual first-coordinate projection on unit normals. -/
def unitNormalProjection (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) : unitNormalTotalSpace X i → X := fun z => z.val.1

private def frameCoordinates (A : Plane →ₗᵢ[ℝ] SphereChart.E4)
    (v : SphereChart.E4) : Plane :=
  ⟪A normalVector,v⟫_ℝ • normalVector + ⟪A tangentVector,v⟫_ℝ • tangentVector

private theorem frameCoordinates_left (A : Plane →ₗᵢ[ℝ] SphereChart.E4) (z : Plane) :
    frameCoordinates A (A z) = z := by
  unfold frameCoordinates
  rw [A.inner_map_map, A.inner_map_map]
  have h0 : ⟪normalVector,z⟫_ℝ = z 0 := by
    simp [normalVector, EuclideanSpace.inner_single_left]
  have h1 : ⟪tangentVector,z⟫_ℝ = z 1 := by
    simp [tangentVector, EuclideanSpace.inner_single_left]
  rw [h0,h1]
  exact (vector_eq_coordinates z).symm

private theorem frameCoordinates_right (A : Plane →ₗᵢ[ℝ] SphereChart.E4)
    (v : SphereChart.E4) (hv : v ∈ A.toLinearMap.range) :
    A (frameCoordinates A v) = v := by
  rcases hv with ⟨z,hz⟩
  change A z = v at hz
  rw [← hz, frameCoordinates_left]

private theorem frameCoordinates_norm (A : Plane →ₗᵢ[ℝ] SphereChart.E4)
    (v : SphereChart.E4) (hv : v ∈ A.toLinearMap.range) :
    ‖frameCoordinates A v‖ = ‖v‖ :=
  (A.norm_map (frameCoordinates A v)).symm.trans
    (congrArg norm (frameCoordinates_right A v hv))

private theorem continuous_frameCoordinates {Y : Type u} [TopologicalSpace Y]
    (A : Y → Plane →ₗᵢ[ℝ] SphereChart.E4)
    (hA : Continuous (fun q => (A q).toContinuousLinearMap))
    (v : Y → SphereChart.E4) (hv : Continuous v) :
    Continuous (fun q => frameCoordinates (A q) (v q)) := by
  have hn : Continuous (fun q => A q normalVector) := hA.clm_apply continuous_const
  have ht : Continuous (fun q => A q tangentVector) := hA.clm_apply continuous_const
  have h0 : Continuous (fun q => ⟪A q normalVector,v q⟫_ℝ) := hn.inner hv
  have h1 : Continuous (fun q => ⟪A q tangentVector,v q⟫_ℝ) := ht.inner hv
  exact ((h0.smul (continuous_const : Continuous (fun _ : Y => normalVector))).add
    (h1.smul (continuous_const : Continuous (fun _ : Y => tangentVector)))).congr (fun q => rfl)

private theorem frame_mem_normal
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (U : Set X)
    (A : U → Plane →ₗᵢ[ℝ] SphereChart.E4)
    (hRange : ∀ q : U, (A q).toLinearMap.range = normalPlane X i q.val)
    (q : U) (v : Plane) : A q v ∈ normalPlane X i q.val := by
  rw [← hRange q]
  exact ⟨v,rfl⟩

private theorem normal_mem_frame_range
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (U : Set X)
    (A : U → Plane →ₗᵢ[ℝ] SphereChart.E4)
    (hRange : ∀ q : U, (A q).toLinearMap.range = normalPlane X i q.val)
    (q : U) (v : SphereChart.E4) (hv : v ∈ normalPlane X i q.val) :
    v ∈ (A q).toLinearMap.range := by
  rw [hRange q]
  exact hv

/-- Direct constructor on the literal restricted normal total space. -/
private def normalHomeomorphFromFrame
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (U : Set X)
    (A : U → Plane →ₗᵢ[ℝ] SphereChart.E4)
    (hA : Continuous (fun q => (A q).toContinuousLinearMap))
    (hRange : ∀ q : U, (A q).toLinearMap.range = normalPlane X i q.val) :
    {z : normalTotalSpace X i // normalProjection X i z ∈ U} ≃ₜ (U × Plane) where
  toFun z := (⟨z.val.val.1,z.property⟩,
    frameCoordinates (A ⟨z.val.val.1,z.property⟩) z.val.val.2)
  invFun w := ⟨⟨(w.1.val,A w.1 w.2),frame_mem_normal X i U A hRange w.1 w.2⟩,
    w.1.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact frameCoordinates_right (A ⟨z.val.val.1,z.property⟩) z.val.val.2
        (normal_mem_frame_range X i U A hRange ⟨z.val.val.1,z.property⟩
          z.val.val.2 z.val.property)
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · exact frameCoordinates_left (A w.1) w.2
  continuous_toFun := by
    have hbase : Continuous (fun z : {z : normalTotalSpace X i // normalProjection X i z ∈ U} =>
        (⟨z.val.val.1,z.property⟩ : U)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hvec : Continuous
        (fun z : {z : normalTotalSpace X i // normalProjection X i z ∈ U} => z.val.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hbase.prodMk (continuous_frameCoordinates _ (hA.comp hbase) _ hvec)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((hA.comp continuous_fst).clm_apply continuous_snd)

/-- Direct constructor for unit normals, preserving the same literal topology. -/
private def unitNormalHomeomorphFromFrame
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (U : Set X)
    (A : U → Plane →ₗᵢ[ℝ] SphereChart.E4)
    (hA : Continuous (fun q => (A q).toContinuousLinearMap))
    (hRange : ∀ q : U, (A q).toLinearMap.range = normalPlane X i q.val) :
    {z : unitNormalTotalSpace X i // unitNormalProjection X i z ∈ U} ≃ₜ
      (U × {v : Plane // ‖v‖ = 1}) where
  toFun z := (⟨z.val.val.1,z.property⟩,
    ⟨frameCoordinates (A ⟨z.val.val.1,z.property⟩) z.val.val.2,
      (frameCoordinates_norm (A ⟨z.val.val.1,z.property⟩) z.val.val.2
        (normal_mem_frame_range X i U A hRange ⟨z.val.val.1,z.property⟩
          z.val.val.2 z.val.property.1)).trans z.val.property.2⟩)
  invFun w := ⟨⟨(w.1.val,A w.1 w.2.val),
    ⟨frame_mem_normal X i U A hRange w.1 w.2.val,
      ((A w.1).norm_map w.2.val).trans w.2.property⟩⟩,w.1.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact frameCoordinates_right (A ⟨z.val.val.1,z.property⟩) z.val.val.2
        (normal_mem_frame_range X i U A hRange ⟨z.val.val.1,z.property⟩
          z.val.val.2 z.val.property.1)
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact frameCoordinates_left (A w.1) w.2.val
  continuous_toFun := by
    have hbase : Continuous
        (fun z : {z : unitNormalTotalSpace X i // unitNormalProjection X i z ∈ U} =>
          (⟨z.val.val.1,z.property⟩ : U)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hvec : Continuous
        (fun z : {z : unitNormalTotalSpace X i // unitNormalProjection X i z ∈ U} => z.val.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    apply Continuous.prodMk
    · exact hbase
    · apply Continuous.subtype_mk
      exact continuous_frameCoordinates _ (hA.comp hbase) _ hvec
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((hA.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd))

/-- The projection is continuous in the original inherited normal-total-space topology. -/
theorem normalProjection_continuous :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4), Continuous (normalProjection X i) := by
  intro X _ _ i
  exact continuous_fst.comp continuous_subtype_val

/-- The same statement for literal unit normals. -/
theorem unitNormalProjection_continuous :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4), Continuous (unitNormalProjection X i) := by
  intro X _ _ i
  exact continuous_fst.comp continuous_subtype_val

/-- Closedness uses only the E4 equality target, adding no separation axiom on X. -/
theorem normal_relation_closed :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)),
      IsClosed {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1} := by
  intro X _ _ _ i hiSmooth hiImm
  have hP := normalProjector_continuous X i hiSmooth hiImm
  have hEq : {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1} =
      {z : X × SphereChart.E4 | normalProjector X i z.1 z.2 = z.2} := by
    ext z
    change z.2 ∈ normalPlane X i z.1 ↔
      (normalPlane X i z.1).starProjection z.2 = z.2
    exact ((normalPlane X i z.1).starProjection_eq_self_iff).symm
  rw [hEq]
  exact isClosed_eq ((hP.comp continuous_fst).clm_apply continuous_snd) continuous_snd

/-- Compactness is confined to this result and the actual unit-normal subspace. -/
theorem unitNormalTotalSpace_compact :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X] [CompactSpace X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)),
      CompactSpace (unitNormalTotalSpace X i) := by
  intro X _ _ _ _ i hiSmooth hiImm
  have hclosed : IsClosed {z : X × SphereChart.E4 |
      z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ = 1} :=
    (normal_relation_closed X i hiSmooth hiImm).inter
      (isClosed_eq continuous_snd.norm continuous_const)
  have hcontainer : IsCompact
      ((Set.univ : Set X) ×ˢ Metric.sphere (0 : SphereChart.E4) 1) :=
    isCompact_univ.prod (isCompact_sphere (0 : SphereChart.E4) 1)
  have hunit : IsCompact {z : X × SphereChart.E4 |
      z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ = 1} :=
    hcontainer.of_isClosed_subset hclosed (by
      intro z hz
      exact ⟨Set.mem_univ _,by
        simpa only [Metric.mem_sphere, dist_zero_right] using hz.2⟩)
  exact isCompact_iff_compactSpace.mp hunit

/-- Actual local trivializations are constructed from ONE actual M327 local frame.
Both directions preserve the base, and the physical inverse is exactly A q v.
The inverse fibre coordinates are the two displayed inner products. -/
theorem actual_normal_local_trivializations :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      [IsManifold (𝓡 2) ∞ X]
      (i : X → SphereChart.E4)
      (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
      (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) (p : X),
      ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
        IsOpen (normalProjection X i ⁻¹' U) ∧
        IsOpen (unitNormalProjection X i ⁻¹' U) ∧
        ∃ A : U → Plane →ₗᵢ[ℝ] SphereChart.E4,
          Continuous (fun q => (A q).toContinuousLinearMap) ∧
          (∀ q : U, (A q).toLinearMap.range = normalPlane X i q.val) ∧
          ∃ H : {z : normalTotalSpace X i // normalProjection X i z ∈ U} ≃ₜ (U × Plane),
            ∃ HU : {z : unitNormalTotalSpace X i // unitNormalProjection X i z ∈ U} ≃ₜ
                (U × {v : Plane // ‖v‖ = 1}),
              (∀ z, (H z).1.val = normalProjection X i z.val) ∧
              (∀ (q : U) (v : Plane), (H.symm (q,v)).val.val = (q.val,A q v)) ∧
              (∀ z, (H z).2 =
                ⟪A ⟨z.val.val.1,z.property⟩ normalVector,z.val.val.2⟫_ℝ • normalVector +
                ⟪A ⟨z.val.val.1,z.property⟩ tangentVector,z.val.val.2⟫_ℝ • tangentVector) ∧
              (∀ z, (HU z).1.val = unitNormalProjection X i z.val) ∧
              (∀ (q : U) (v : {v : Plane // ‖v‖ = 1}),
                (HU.symm (q,v)).val.val = (q.val,A q v.val)) ∧
              (∀ z, (HU z).2.val =
                ⟪A ⟨z.val.val.1,z.property⟩ normalVector,z.val.val.2⟫_ℝ • normalVector +
                ⟪A ⟨z.val.val.1,z.property⟩ tangentVector,z.val.val.2⟫_ℝ • tangentVector) := by
  intro X _ _ _ i hiSmooth hiImm p
  obtain ⟨U,hU,hp,a,b,A,hA,hFormula,hRange,hFrame⟩ :=
    actual_normal_local_orthonormal_frames X i hiSmooth hiImm p
  let H := normalHomeomorphFromFrame X i U A hA hRange
  let HU := unitNormalHomeomorphFromFrame X i U A hA hRange
  refine ⟨U,hU,hp,hU.preimage (normalProjection_continuous X i),
    hU.preimage (unitNormalProjection_continuous X i),A,hA,hRange,H,HU,?_,?_,?_,?_,?_,?_⟩
  · intro z
    rfl
  · intro q v
    rfl
  · intro z
    rfl
  · intro z
    rfl
  · intro q v
    rfl
  · intro z
    rfl

-- Complete bare public DATA guards, retaining the actual original topology/structure.
theorem normalTotalSpace_full_data_guard : ((@normalTotalSpace.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4), Type u) = @normalTotalSpace.{u}) := rfl

theorem unitNormalTotalSpace_full_data_guard : ((@unitNormalTotalSpace.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4), Type u) = @unitNormalTotalSpace.{u}) := rfl

theorem normalProjection_full_data_guard : ((@normalProjection.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4), normalTotalSpace X i → X) = @normalProjection.{u}) := rfl

theorem unitNormalProjection_full_data_guard : ((@unitNormalProjection.{u} :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
      (i : X → SphereChart.E4), unitNormalTotalSpace X i → X) = @unitNormalProjection.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
