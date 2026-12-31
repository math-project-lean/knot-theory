import KnotHolonomy.Geometry.SurfaceClassificationGenus

/-!
# Classical surface genus and the existing actual singular-H1 genus

Classical genus is the number of handles in the actual orientable polygon
quotient with one boundary circle. It is not defined as half an H1 rank.
The existing classifier and genuine singular-H1 coordinates prove the exact
comparison for every original compact oriented one-boundary surface.

The unbundled classical proper surface below requires its whole image to lie
in the closed ball and the exact inverse image of the sphere to be its
intrinsic boundary. Transversality is a separate property. Native witnesses
give such classical witnesses with the same carrier and the same map.
The reverse conversion is proved only for transverse (neat) witnesses.
No all-proper boundary regularization theorem is assumed.
-/
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ENat
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
universe u

namespace KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceHomology SurfaceClassificationGenus
open KnotHolonomy.Unknotting.KnotType
open LeanEval.Topology.ClassificationOfSurfaces

/-- The standard one-boundary handle model, as an actual topological quotient. -/
def HasClassicalGenus (S : CompactSurfaceCore.{u}) (g : ℕ) : Prop :=
  Nonempty (S.carrier ≃ₜ Quot (OrientableRel g 1))

/-- Every actual oriented surface with its entire boundary circle has a handle genus. -/
theorem exists_classicalGenus (S : CompactOrientedSurface.{u}) :
    ∃ g : ℕ, HasClassicalGenus S.core g :=
  actualCore_orientable_singleBoundary_classification S.core (surface_boundary_connected S)

/-- The topological handle model and genuine rational singular H1 have the same genus. -/
theorem hasClassicalGenus_iff_hasHomologicalGenus
    (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier)) (g : ℕ) :
    HasClassicalGenus S g ↔ HasHomologicalGenus S.carrier g := by
  constructor
  · rintro ⟨e⟩
    exact actualCoreOrientableOneBoundary_hasGenus S g e
  · intro hg
    obtain ⟨p, ⟨e⟩⟩ := actualCore_orientable_singleBoundary_classification S hb
    have hpg : p = g := hasHomologicalGenus_unique
      (actualCoreOrientableOneBoundary_hasGenus S p e) hg
    subst p
    exact ⟨e⟩

theorem surface_hasClassicalGenus_iff (S : CompactOrientedSurface.{u}) (g : ℕ) :
    HasClassicalGenus S.core g ↔ HasHomologicalGenus S.core.carrier g :=
  hasClassicalGenus_iff_hasHomologicalGenus S.core (surface_boundary_connected S) g

theorem classicalGenus_unique (S : CompactSurfaceCore.{u}) {g h : ℕ}
    (hg : HasClassicalGenus S g) (hh : HasClassicalGenus S h) : g = h := by
  obtain ⟨eg⟩ := hg
  obtain ⟨eh⟩ := hh
  exact hasHomologicalGenus_unique
    (actualCoreOrientableOneBoundary_hasGenus S g eg)
    (actualCoreOrientableOneBoundary_hasGenus S h eh)

/-- The unique classical handle count supplied by the actual classifier. -/
def classicalSurfaceGenus (S : CompactOrientedSurface.{u}) : ℕ := by
  classical
  exact Nat.find (exists_classicalGenus S)

theorem classicalSurfaceGenus_hasClassicalGenus (S : CompactOrientedSurface.{u}) :
    HasClassicalGenus S.core (classicalSurfaceGenus S) := by
  classical
  exact Nat.find_spec (exists_classicalGenus S)

theorem classicalSurfaceGenus_hasHomologicalGenus (S : CompactOrientedSurface.{u}) :
    HasHomologicalGenus S.core.carrier (classicalSurfaceGenus S) :=
  (surface_hasClassicalGenus_iff S _).mp (classicalSurfaceGenus_hasClassicalGenus S)

theorem classicalSurfaceGenus_eq_iff (S : CompactOrientedSurface.{u}) (g : ℕ) :
    classicalSurfaceGenus S = g ↔ HasHomologicalGenus S.core.carrier g := by
  constructor
  · intro h
    rw [← h]
    exact classicalSurfaceGenus_hasHomologicalGenus S
  · intro hg
    exact hasHomologicalGenus_unique (classicalSurfaceGenus_hasHomologicalGenus S) hg

/-- The same actual smooth surface in S3, written as an unbundled classical map. -/
structure ClassicalSeifertSurface (S : CompactOrientedSurface.{u}) (K : Representative) where
  map : S.core.carrier → S3
  smoothEmbedding : Manifold.IsSmoothEmbedding boundaryModel (𝓡 3) ∞ map
  boundary_eq : ∀ z : Circle, map (S.boundary.map z) = K z

/-- A proper classical embedded surface in the closed B4.
Neatness is deliberately not part of this general admissible object. -/
structure ClassicalProperSliceSurface (S : CompactOrientedSurface.{u})
    (K : Representative) where
  map : S.core.carrier → KnotHolonomy.Dots.SharedGeometry.E4
  smoothEmbedding : Manifold.IsSmoothEmbedding boundaryModel
    𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞ map
  boundary_eq : ∀ z : Circle, map (S.boundary.map z) =
    KnotHolonomy.Dots.SharedGeometry.ambientKnot K z
  closedBall : ∀ p, ‖map p‖ ≤ 1
  spherePreimage : {p | ‖map p‖ = 1} = boundaryModel.boundary S.core.carrier

/-- Actual transversality to the boundary sphere, in the same native derivative. -/
def ClassicalProperSliceSurface.Neat {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalProperSliceSurface S K) : Prop :=
  ∀ p ∈ boundaryModel.boundary S.core.carrier,
    mfderiv boundaryModel 𝓘(ℝ, ℝ) (fun q => ‖w.map q‖ ^ 2) p ≠ 0

def ClassicalSeifertSurface.toNative {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalSeifertSurface S K) : SeifertSurface S K where
  embedding := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding w.map w.smoothEmbedding
  boundary_eq := w.boundary_eq

def ClassicalSeifertSurface.ofNative {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : SeifertSurface S K) : ClassicalSeifertSurface S K where
  map := w.embedding
  smoothEmbedding := w.embedding.isSmoothEmbedding
  boundary_eq := w.boundary_eq

@[simp] theorem ClassicalSeifertSurface.toNative_map {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalSeifertSurface S K) (p : S.core.carrier) :
    w.toNative.embedding p = w.map p := rfl

@[simp] theorem ClassicalSeifertSurface.ofNative_map {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : SeifertSurface S K) (p : S.core.carrier) :
    (ClassicalSeifertSurface.ofNative w).map p = w.embedding p := rfl

theorem native_slice_closedBall {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ProperSliceSurface S K) (p : S.core.carrier) :
    ‖w.embedding p‖ ≤ 1 := by
  rcases boundaryModel.isInteriorPoint_or_isBoundaryPoint p with hp | hp
  · exact (w.interior_mem p hp).le
  · exact (w.boundary_mem p hp).le

theorem native_slice_spherePreimage {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ProperSliceSurface S K) :
    {p | ‖w.embedding p‖ = 1} = boundaryModel.boundary S.core.carrier := by
  ext p
  constructor
  · intro hp
    apply (boundaryModel.isBoundaryPoint_iff_not_isInteriorPoint p).mpr
    intro hi
    exact (ne_of_lt (w.interior_mem p hi)) hp
  · intro hp
    exact w.boundary_mem p hp

def ClassicalProperSliceSurface.ofNative {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ProperSliceSurface S K) :
    ClassicalProperSliceSurface S K where
  map := w.embedding
  smoothEmbedding := w.embedding.isSmoothEmbedding
  boundary_eq := w.boundary_eq
  closedBall := native_slice_closedBall w
  spherePreimage := native_slice_spherePreimage w

theorem ClassicalProperSliceSurface.ofNative_neat {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ProperSliceSurface S K) :
    (ClassicalProperSliceSurface.ofNative w).Neat := w.neat

theorem ClassicalProperSliceSurface.interior_mem {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalProperSliceSurface S K)
    (p : S.core.carrier) (hp : p ∈ boundaryModel.interior S.core.carrier) :
    ‖w.map p‖ < 1 := by
  by_contra hn
  have he : ‖w.map p‖ = 1 := le_antisymm (w.closedBall p) (le_of_not_gt hn)
  have hb : p ∈ boundaryModel.boundary S.core.carrier := by
    rw [← w.spherePreimage]
    exact he
  exact (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mp hp hb

theorem ClassicalProperSliceSurface.boundary_mem {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalProperSliceSurface S K)
    (p : S.core.carrier) (hp : p ∈ boundaryModel.boundary S.core.carrier) :
    ‖w.map p‖ = 1 := by
  rw [← w.spherePreimage] at hp
  exact hp

/-- This conversion uses the actual transverse derivative; it never infers it
from sphere preimage equality. -/
def ClassicalProperSliceSurface.toNative {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalProperSliceSurface S K) (hn : w.Neat) :
    ProperSliceSurface S K where
  embedding := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding w.map w.smoothEmbedding
  boundary_eq := w.boundary_eq
  interior_mem := w.interior_mem
  boundary_mem := w.boundary_mem
  neat := hn

@[simp] theorem ClassicalProperSliceSurface.toNative_map {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ClassicalProperSliceSurface S K) (hn : w.Neat)
    (p : S.core.carrier) : (w.toNative hn).embedding p = w.map p := rfl

@[simp] theorem ClassicalProperSliceSurface.ofNative_map {S : CompactOrientedSurface.{u}}
    {K : Representative} (w : ProperSliceSurface S K) (p : S.core.carrier) :
    (ClassicalProperSliceSurface.ofNative w).map p = w.embedding p := rfl

structure ClassicalSeifertWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  surface : CompactOrientedSurface.{u}
  seifert : ClassicalSeifertSurface surface representative

structure ClassicalSliceWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  surface : CompactOrientedSurface.{u}
  proper : ClassicalProperSliceSurface surface representative

def ClassicalSeifertWitness.toNative {k : Knot} (w : ClassicalSeifertWitness.{u} k) :
    SeifertSurfaceWitness.{u} k :=
  ⟨w.representative, w.knot_eq, w.surface, w.seifert.toNative⟩

def ClassicalSeifertWitness.ofNative {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    ClassicalSeifertWitness.{u} k :=
  ⟨w.representative, w.knot_eq, w.surface, ClassicalSeifertSurface.ofNative w.seifert⟩

def ClassicalSliceWitness.toNative {k : Knot} (w : ClassicalSliceWitness.{u} k)
    (hn : w.proper.Neat) : SliceSurfaceWitness.{u} k :=
  ⟨w.representative, w.knot_eq, w.surface, w.proper.toNative hn⟩

def ClassicalSliceWitness.ofNative {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    ClassicalSliceWitness.{u} k :=
  ⟨w.representative, w.knot_eq, w.surface, ClassicalProperSliceSurface.ofNative w.proper⟩

def ClassicalSeifertCandidate (k : Knot) (g : ℕ) : Prop :=
  ∃ w : ClassicalSeifertWitness.{u} k, HasClassicalGenus w.surface.core g

def ClassicalSliceCandidate (k : Knot) (g : ℕ) : Prop :=
  ∃ w : ClassicalSliceWitness.{u} k, HasClassicalGenus w.surface.core g

def NeatClassicalSliceCandidate (k : Knot) (g : ℕ) : Prop :=
  ∃ w : ClassicalSliceWitness.{u} k, w.proper.Neat ∧ HasClassicalGenus w.surface.core g

def classicalSeifertGenus (k : Knot) : ℕ∞ :=
  ⨅ (g : ℕ) (_h : ClassicalSeifertCandidate.{u} k g), (g : ℕ∞)

def classicalSliceGenus (k : Knot) : ℕ∞ :=
  ⨅ (g : ℕ) (_h : ClassicalSliceCandidate.{u} k g), (g : ℕ∞)

def neatClassicalSliceGenus (k : Knot) : ℕ∞ :=
  ⨅ (g : ℕ) (_h : NeatClassicalSliceCandidate.{u} k g), (g : ℕ∞)

theorem classicalSeifertCandidate_iff_native (k : Knot) (g : ℕ) :
    ClassicalSeifertCandidate.{u} k g ↔ SeifertGenusCandidate.{u} k g := by
  constructor
  · rintro ⟨w, hg⟩
    exact ⟨w.toNative, (surface_hasClassicalGenus_iff w.surface g).mp hg⟩
  · rintro ⟨w, hg⟩
    exact ⟨ClassicalSeifertWitness.ofNative w,
      (surface_hasClassicalGenus_iff w.surface g).mpr hg⟩

theorem neatClassicalSliceCandidate_iff_native (k : Knot) (g : ℕ) :
    NeatClassicalSliceCandidate.{u} k g ↔ SliceGenusCandidate.{u} k g := by
  constructor
  · rintro ⟨w, hn, hg⟩
    exact ⟨w.toNative hn, (surface_hasClassicalGenus_iff w.surface g).mp hg⟩
  · rintro ⟨w, hg⟩
    exact ⟨ClassicalSliceWitness.ofNative w,
      ClassicalProperSliceSurface.ofNative_neat w.proper,
      (surface_hasClassicalGenus_iff w.surface g).mpr hg⟩

/-- Every native candidate gives an ordinary proper classical surface of the same genus. -/
theorem classicalSliceCandidate_of_native (k : Knot) (g : ℕ)
    (h : SliceGenusCandidate.{u} k g) : ClassicalSliceCandidate.{u} k g := by
  obtain ⟨w, _hn, hg⟩ := (neatClassicalSliceCandidate_iff_native k g).mpr h
  exact ⟨w, hg⟩

/-- Equality for all classical Seifert surfaces, including the empty-candidate case. -/
theorem classicalSeifertGenus_eq_native (k : Knot) :
    classicalSeifertGenus.{u} k = homologicalSeifertGenus.{u} k :=
  SurfaceGenusUniverse.candidateInf_eq _ _ (classicalSeifertCandidate_iff_native k)

/-- Equality is proved for the transverse proper subclass. -/
theorem neatClassicalSliceGenus_eq_native (k : Knot) :
    neatClassicalSliceGenus.{u} k = homologicalSliceGenus.{u} k :=
  SurfaceGenusUniverse.candidateInf_eq _ _ (neatClassicalSliceCandidate_iff_native k)

/-- Ordinary proper candidates include every native candidate. The reverse
inequality still requires actual boundary regularization of all proper surfaces. -/
theorem classicalSliceGenus_le_native (k : Knot) :
    classicalSliceGenus.{u} k ≤ homologicalSliceGenus.{u} k := by
  refine le_iInf fun g => le_iInf fun hg => ?_
  exact iInf_le_of_le g (iInf_le_of_le (classicalSliceCandidate_of_native k g hg) le_rfl)

end KnotHolonomy.Handoff20261011.ClassicalGenusComparison
