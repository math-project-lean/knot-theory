import P026TensorTransport
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Convert a genuine smooth chart cover of a full-native manifold into the
native atlas interface. Every ordered pair of charts is retained as an
arrow; its domain and map are the literal partial-diffeomorphism overlap.
The derivative equivalence is obtained from the actual local inverse.
Local order one refers only to these manifold charts, and does not remove
any separate original finite deck action on the full-native manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeAtlas

universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞)

/-- The actual transition from chart i coordinates to chart j coordinates. -/
def overlap (i j : ι) :
    PartialDiffeomorph 𝓘(ℝ, NativeE m) 𝓘(ℝ, NativeE m)
      (NativeE m) (NativeE m) ∞ :=
  (C i).symm.trans (C j)

/-- The true invertible derivative on the overlap. Off the overlap its value
is only the harmless total-function extension demanded by NativeAtlasData. -/
def overlapDerivative (i j : ι) (z : NativeE m) : NativeE m ≃L[ℝ] NativeE m := by
  classical
  exact if hz : z ∈ (overlap I C i j).source then
    (PartialDiffeomorph.isLocalDiffeomorphAt
      𝓘(ℝ, NativeE m) 𝓘(ℝ, NativeE m) ∞ (overlap I C i j) hz).mfderivToContinuousLinearEquiv (by simp)
  else ContinuousLinearEquiv.refl ℝ _

theorem overlapDerivative_eq (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) :
    (overlapDerivative I C i j z).toContinuousLinearMap =
      fderivWithin ℝ (overlap I C i j) (overlap I C i j).source z := by
  rw [overlapDerivative, dif_pos hz]
  rw [IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,
    mfderiv_eq_fderiv, fderivWithin_of_isOpen (overlap I C i j).open_source hz]
  rfl

/-- The overlap inverse is the actual opposite chart transition. -/
theorem overlap_inverse (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) :
    overlap I C j i (overlap I C i j z) = z := by
  change C i ((C j).symm (C j ((C i).symm z))) = z
  have hj : (C j).symm (C j ((C i).symm z)) = (C i).symm z := (C j).left_inv hz.2
  rw [hj]
  exact (C i).right_inv hz.1

/-- All three actual coordinate changes satisfy the literal cocycle law. -/
theorem overlap_cocycle (i j k : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) :
    overlap I C j k (overlap I C i j z) = overlap I C i k z := by
  change C k ((C j).symm (C j ((C i).symm z))) = C k ((C i).symm z)
  exact congrArg (fun p : M => C k p) ((C j).left_inv hz.2)

theorem overlap_identity (i : ι) (z : NativeE m) (hz : z ∈ (C i).target) :
    overlap I C i i z = z := (C i).right_inv hz

/-- An actual full-native atlas, retaining all genuine pairwise overlaps. -/
def ofDiffeomorphicCover
    (covers : ∀ p : M, ∃ i : ι, p ∈ (C i).source) : NativeAtlasData M where
  dimension := m
  Chart := ι
  domain i := (C i).target
  domain_open i := (C i).open_target
  projection i := (C i).symm
  projection_continuous i := (C i).symm.toOpenPartialHomeomorph.continuousOn
  projection_open i U hU hsub :=
    (C i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hsub
  covers p := by
    obtain ⟨i, hi⟩ := covers p
    exact ⟨i, C i p, (C i).map_source hi, (C i).left_inv hi⟩
  order _ := 1
  order_pos _ := by decide
  deck _ _ := id
  deck_mem _ _ _ hz := hz
  deck_zero _ _ _ := rfl
  deck_add _ _ _ _ _ := rfl
  deck_projection _ _ _ _ := rfl
  projection_fibres i x y hx hy := by
    constructor
    · intro h
      exact ⟨0, (C i).symm.toOpenPartialHomeomorph.injOn hx hy h⟩
    · rintro ⟨g, h⟩
      exact congrArg (C i).symm h
  deck_smooth _ _ := contDiffOn_id
  deckDerivative _ _ _ := ContinuousLinearEquiv.refl ℝ _
  deckDerivative_eq i _ z hz := by
    exact (fderivWithin_id ((C i).open_target.uniqueDiffOn z hz)).symm
  Arrow := ι × ι
  sourceChart := Prod.fst
  targetChart := Prod.snd
  arrowDomain a := (overlap I C a.1 a.2).source
  arrowDomain_open a := (overlap I C a.1 a.2).open_source
  arrowDomain_subset _ := inter_subset_left
  arrow a := overlap I C a.1 a.2
  arrow_mem a z hz := (C a.2).map_source hz.2
  arrow_projection a z hz := (C a.2).left_inv hz.2
  arrow_smooth a := contMDiffOn_iff_contDiffOn.mp (overlap I C a.1 a.2).contMDiffOn
  derivative a := overlapDerivative I C a.1 a.2
  derivative_eq a z hz := overlapDerivative_eq I C a.1 a.2 z hz

variable (covers : ∀ p : M, ∃ i : ι, p ∈ (C i).source)

theorem chart_domain_exact (i : ι) :
    (ofDiffeomorphicCover I C covers).domain i = (C i).target := rfl

theorem chart_projection_exact (i : ι) (z : NativeE m) :
    (ofDiffeomorphicCover I C covers).projection i z = (C i).symm z := rfl

theorem every_pair_is_an_arrow (i j : ι) :
    ∃ a : (ofDiffeomorphicCover I C covers).Arrow,
      (ofDiffeomorphicCover I C covers).sourceChart a = i ∧
      (ofDiffeomorphicCover I C covers).targetChart a = j :=
  ⟨(i,j), rfl, rfl⟩

theorem overlap_domain_exact (i j : ι) :
    (ofDiffeomorphicCover I C covers).arrowDomain (i,j) =
      (C i).target ∩ (C i).symm ⁻¹' (C j).source := rfl

theorem overlap_map_exact (i j : ι) (z : NativeE m) :
    (ofDiffeomorphicCover I C covers).arrow (i,j) z = C j ((C i).symm z) := rfl

/-- On an actual overlap, both coordinate lifts name the same native point. -/
theorem overlap_native_point_exact (i j : ι) (z : NativeE m)
    (hz : z ∈ (ofDiffeomorphicCover I C covers).arrowDomain (i,j)) :
    (C j).symm (C j ((C i).symm z)) = (C i).symm z :=
  (C j).left_inv hz.2

/-- Actual overlapping coordinate points are related by the stored arrow. -/
theorem overlap_covers_same_native_point (i j : ι) (z w : NativeE m)
    (hz : z ∈ (C i).target) (hw : w ∈ (C j).target)
    (same : (C i).symm z = (C j).symm w) :
    z ∈ (ofDiffeomorphicCover I C covers).arrowDomain (i,j) ∧
      (ofDiffeomorphicCover I C covers).arrow (i,j) z = w := by
  refine ⟨⟨hz, ?_⟩, ?_⟩
  · change (C i).symm z ∈ (C j).source
    rw [same]
    exact (C j).map_target hw
  · change C j ((C i).symm z) = w
    rw [same]
    exact (C j).right_inv hw

/-- When the actual chart family has been oriented, its complete native
atlas laws follow from the already constructed partial diffeomorphisms.
The orientation premise here is solely the genuine base-chart orientation
proof supplied by geometry, never a flat-connection or frame premise. -/
def orientedLaws
    (oriented : ∀ i j z, z ∈ (overlap I C i j).source →
      0 < (overlapDerivative I C i j z).toLinearEquiv.toLinearMap.det) :
    NativeAtlasLaws (ofDiffeomorphicCover I C covers) where
  identity i := (i,i)
  identity_source _ := rfl
  identity_target _ := rfl
  identity_domain i := by
    ext z
    change (z ∈ (C i).target ∧ (C i).symm z ∈ (C i).source) ↔ z ∈ (C i).target
    exact ⟨And.left, fun hz => ⟨hz, (C i).map_target hz⟩⟩
  identity_apply i z hz := overlap_identity I C i z hz
  inverse a := (a.2,a.1)
  inverse_source _ := rfl
  inverse_target _ := rfl
  inverse_involutive _ := rfl
  inverse_mem a z hz := by
    change C a.2 ((C a.1).symm z) ∈ (C a.2).target ∧
      (C a.2).symm (C a.2 ((C a.1).symm z)) ∈ (C a.1).source
    refine ⟨(C a.2).map_source hz.2, ?_⟩
    have hr : (C a.2).symm (C a.2 ((C a.1).symm z)) = (C a.1).symm z :=
      (C a.2).left_inv hz.2
    rw [hr]
    exact (C a.1).map_target hz.1
  inverse_apply a z hz := overlap_inverse I C a.1 a.2 z hz
  compose a b _ := (a.1,b.2)
  compose_source _ _ _ := rfl
  compose_target _ _ _ := rfl
  compose_mem a b h z hz hw := by
    change a.2 = b.1 at h
    change z ∈ (C a.1).target ∧ (C a.1).symm z ∈ (C b.2).source
    refine ⟨hz.1, ?_⟩
    have hr : (C b.1).symm (C a.2 ((C a.1).symm z)) = (C a.1).symm z := by
      rw [← h]
      exact (C a.2).left_inv hz.2
    have hb : (C b.1).symm (C a.2 ((C a.1).symm z)) ∈ (C b.2).source := hw.2
    rwa [hr] at hb
  compose_apply a b h z hz _ := by
    change a.2 = b.1 at h
    change overlap I C a.1 b.2 z = overlap I C b.1 b.2 (overlap I C a.1 a.2 z)
    rw [← h]
    exact (overlap_cocycle I C a.1 a.2 b.2 z hz).symm
  deckArrow i _ := (i,i)
  deckArrow_source _ _ := rfl
  deckArrow_target _ _ := rfl
  deckArrow_domain i _ := by
    ext z
    change (z ∈ (C i).target ∧ (C i).symm z ∈ (C i).source) ↔ z ∈ (C i).target
    exact ⟨And.left, fun hz => ⟨hz, (C i).map_target hz⟩⟩
  deckArrow_apply i _ z hz := overlap_identity I C i z hz
  lift_complete i j z w hz hw h := by
    obtain ⟨hmem, hmap⟩ := overlap_covers_same_native_point I C covers i j z w hz hw h
    exact ⟨(i,j), rfl, rfl, hmem, hmap⟩
  arrow_orientation a z hz := oriented a.1 a.2 z hz
  deck_orientation i g z hz := by
    change 0 < LinearMap.det (LinearMap.id : NativeE m →ₗ[ℝ] NativeE m)
    simp

section Coordinates
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Re-express an existing native chart by a literal continuous linear
coordinate equivalence, preserving its actual source and inverse pointmap. -/
def recoordinateChart (L : F ≃L[ℝ] NativeE m)
    (e : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) :
    PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞ :=
  e.trans L.toDiffeomorph.toPartialDiffeomorph

theorem recoordinateChart_source (L : F ≃L[ℝ] NativeE m)
    (e : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) :
    (recoordinateChart I L e).source = e.source := by
  ext p
  change (p ∈ e.source ∧ e p ∈ Set.univ) ↔ p ∈ e.source
  simp

theorem recoordinateChart_apply (L : F ≃L[ℝ] NativeE m)
    (e : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (p : M) :
    recoordinateChart I L e p = L (e p) := rfl

theorem recoordinateChart_inverse (L : F ≃L[ℝ] NativeE m)
    (e : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (z : NativeE m) :
    (recoordinateChart I L e).symm z = e.symm (L.symm z) := rfl

end Coordinates

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeAtlas
