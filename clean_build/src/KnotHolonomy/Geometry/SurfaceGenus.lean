import KnotHolonomy.Geometry.SurfaceLocalGeometry
import KnotHolonomy.Geometry.SurfaceHomology
import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Geometry.StandardDiskHomology
import KnotHolonomy.Geometry.StandardDiskIntrinsicExtension
import KnotHolonomy.Geometry.IntrinsicNeatClaspNumber
import KnotHolonomy.Geometry.CollaredSliceDisk
import Mathlib.Data.ENat.Lattice

/-!
# Actual compact oriented surfaces and homological genus candidates

All native geometry and rational singular H1 use the existing public definitions.
Statement-valued definitions below record open suppliers; no inhabitant is assumed.
Generic classification, genus-zero disk recognition and universe transport remain open.
-/
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ENat
set_option autoImplicit false
universe u v
namespace KnotHolonomy.Geometry.SurfaceGenus
open SurfaceLocalGeometry
open KnotHolonomy.Unknotting.KnotType

-- Existing orientation/native manifold definitions, never an independent model.
structure CompactSurfaceCore where
  carrier : Type u
  topology : TopologicalSpace carrier
  hausdorff : @T2Space carrier topology
  secondCountable : @SecondCountableTopology carrier topology
  compact : @CompactSpace carrier topology
  connected : @ConnectedSpace carrier topology
  chartedSpace : letI := topology; ChartedSpace HalfPlane carrier
  manifold : letI := topology; letI := chartedSpace;
    IsManifold boundaryModel ∞ carrier
  orientation : @OrientedAtlas carrier topology chartedSpace

instance (S : CompactSurfaceCore) : TopologicalSpace S.carrier := S.topology
instance (S : CompactSurfaceCore) : T2Space S.carrier := S.hausdorff
instance (S : CompactSurfaceCore) : SecondCountableTopology S.carrier := S.secondCountable
instance (S : CompactSurfaceCore) : CompactSpace S.carrier := S.compact
instance (S : CompactSurfaceCore) : ConnectedSpace S.carrier := S.connected
instance (S : CompactSurfaceCore) : ChartedSpace HalfPlane S.carrier := S.chartedSpace
instance (S : CompactSurfaceCore) : IsManifold boundaryModel ∞ S.carrier := S.manifold

def boundaryWrittenTangent {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
    (e : OpenPartialHomeomorph S HalfPlane) (b : Circle → S) (z : Circle) : Plane :=
  fderiv ℝ (fun t : ℝ => e.extend boundaryModel (b (z * Circle.exp t))) 0 1

def outwardFirstFrame {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
    (e : OpenPartialHomeomorph S HalfPlane) (b : Circle → S) (z : Circle) :
    Plane →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (-normalVector) +
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (boundaryWrittenTangent e b z)

def OutwardFirstBoundaryOrientation {S : Type u} [TopologicalSpace S]
    [ChartedSpace HalfPlane S] (o : OrientedAtlas S) (b : Circle → S) : Prop :=
  ∀ z : Circle, ∀ e ∈ o.charts, b z ∈ e.source →
    0 < LinearMap.det (outwardFirstFrame e b z).toLinearMap

structure OrientedBoundaryCircle (S : CompactSurfaceCore) where
  map : TauCeti.SmoothCircleEmbedding boundaryModel S.carrier
  wholeBoundary : Set.range map = boundaryModel.boundary S.carrier
  outwardFirst : OutwardFirstBoundaryOrientation S.orientation map

structure CompactOrientedSurface where
  core : CompactSurfaceCore.{u}
  boundary : OrientedBoundaryCircle core

structure SeifertSurface (S : CompactOrientedSurface) (K : Representative) where
  embedding : TauCeti.SmoothEmbedding boundaryModel (𝓡 3) ∞ S.core.carrier S3
  boundary_eq : ∀ z : Circle, embedding (S.boundary.map z) = K z

structure ProperSliceSurface (S : CompactOrientedSurface) (K : Representative) where
  embedding : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4) ∞
    S.core.carrier KnotHolonomy.Dots.SharedGeometry.E4
  boundary_eq : ∀ z : Circle, embedding (S.boundary.map z) =
    KnotHolonomy.Dots.SharedGeometry.ambientKnot K z
  interior_mem : ∀ p ∈ boundaryModel.interior S.core.carrier, ‖embedding p‖ < 1
  boundary_mem : ∀ p ∈ boundaryModel.boundary S.core.carrier, ‖embedding p‖ = 1
  neat : ∀ p ∈ boundaryModel.boundary S.core.carrier,
    mfderiv boundaryModel 𝓘(ℝ, ℝ) (fun q => ‖embedding q‖ ^ 2) p ≠ 0

structure SeifertSurfaceWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  surface : CompactOrientedSurface.{u}
  seifert : SeifertSurface surface representative

structure SliceSurfaceWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  surface : CompactOrientedSurface.{u}
  proper : ProperSliceSurface surface representative

def SeifertGenusCandidate (k : Knot) (g : ℕ) : Prop :=
  ∃ w : SeifertSurfaceWitness.{u} k,
    SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g

def SliceGenusCandidate (k : Knot) (g : ℕ) : Prop :=
  ∃ w : SliceSurfaceWitness.{u} k,
    SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g

def homologicalSeifertGenus (k : Knot) : ℕ∞ :=
  ⨅ (g : ℕ) (_h : SeifertGenusCandidate.{u} k g), (g : ℕ∞)

def homologicalSliceGenus (k : Knot) : ℕ∞ :=
  ⨅ (g : ℕ) (_h : SliceGenusCandidate.{u} k g), (g : ℕ∞)

-- These propositions name open obligations; no proof or axiom is supplied.
def GeneralGenusExistenceStatement : Prop :=
  ∀ S : CompactSurfaceCore.{u}, IsConnected (boundaryModel.boundary S.carrier) →
    ∃ g : ℕ, SurfaceHomology.HasHomologicalGenus S.carrier g

def ZeroGenusDiskRecognitionStatement : Prop :=
  letI := StandardDiskManifold.diskChartedSpace
  ∀ S : CompactSurfaceCore.{u}, IsConnected (boundaryModel.boundary S.carrier) →
    SurfaceHomology.HasHomologicalGenus S.carrier 0 →
    Nonempty (S.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ StandardDiskManifold.Disk)

theorem sliceGenus_le_candidate (k : Knot) (g : ℕ)
    (h : SliceGenusCandidate.{u} k g) : homologicalSliceGenus.{u} k ≤ (g : ℕ∞) :=
  iInf_le_of_le g (iInf_le_of_le h le_rfl)

theorem seifertGenus_le_candidate (k : Knot) (g : ℕ)
    (h : SeifertGenusCandidate.{u} k g) : homologicalSeifertGenus.{u} k ≤ (g : ℕ∞) :=
  iInf_le_of_le g (iInf_le_of_le h le_rfl)

theorem sliceGenus_eq_top_of_no_candidates (k : Knot)
    (h : ∀ g, ¬ SliceGenusCandidate.{u} k g) : homologicalSliceGenus.{u} k = ⊤ := by
  apply le_antisymm le_top
  exact le_iInf fun g => le_iInf fun hg => False.elim (h g hg)

theorem seifertGenus_eq_top_of_no_candidates (k : Knot)
    (h : ∀ g, ¬ SeifertGenusCandidate.{u} k g) : homologicalSeifertGenus.{u} k = ⊤ := by
  apply le_antisymm le_top
  exact le_iInf fun g => le_iInf fun hg => False.elim (h g hg)

theorem le_sliceGenus_iff_all_witnesses (k : Knot) (n : ℕ∞) :
    n ≤ homologicalSliceGenus.{u} k ↔
      ∀ (w : SliceSurfaceWitness.{u} k) (g : ℕ),
        SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g → n ≤ (g : ℕ∞) := by
  constructor
  · intro h w g hg
    exact (le_iInf_iff.mp (le_iInf_iff.mp h g)) ⟨w, hg⟩
  · intro h
    exact le_iInf fun g => le_iInf fun hg => by
      obtain ⟨w, hw⟩ := hg
      exact h w g hw

theorem le_seifertGenus_iff_all_witnesses (k : Knot) (n : ℕ∞) :
    n ≤ homologicalSeifertGenus.{u} k ↔
      ∀ (w : SeifertSurfaceWitness.{u} k) (g : ℕ),
        SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g → n ≤ (g : ℕ∞) := by
  constructor
  · intro h w g hg
    exact (le_iInf_iff.mp (le_iInf_iff.mp h g)) ⟨w, hg⟩
  · intro h
    exact le_iInf fun g => le_iInf fun hg => by
      obtain ⟨w, hw⟩ := hg
      exact h w g hw

-- Packages every carrier in Type u from actual native geometric data.
def surfaceOfData (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace HalfPlane X] [IsManifold boundaryModel ∞ X]
    (o : OrientedAtlas X) (b : TauCeti.SmoothCircleEmbedding boundaryModel X)
    (hwhole : Set.range b = boundaryModel.boundary X)
    (hout : OutwardFirstBoundaryOrientation o b) : CompactOrientedSurface.{u} :=
  let core : CompactSurfaceCore.{u} :=
    { carrier := X
      topology := inferInstance
      hausdorff := inferInstance
      secondCountable := inferInstance
      compact := inferInstance
      connected := inferInstance
      chartedSpace := inferInstance
      manifold := inferInstance
      orientation := o }
  { core := core
    boundary := { map := b, wholeBoundary := hwhole, outwardFirst := hout } }

theorem surface_boundary_connected (S : CompactOrientedSurface.{u}) :
    IsConnected (boundaryModel.boundary S.core.carrier) := by
  rw [← S.boundary.wholeBoundary]
  exact isConnected_range S.boundary.map.contMDiff.continuous

def SliceSmallRepresentativeStatement : Prop :=
  ∀ (k : Knot) (w : SliceSurfaceWitness.{u} k),
    ∃ w0 : SliceSurfaceWitness.{0} k,
      Nonempty (w.surface.core.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ w0.surface.core.carrier) ∧
      ∀ g : ℕ, SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g ↔
        SurfaceHomology.HasHomologicalGenus w0.surface.core.carrier g

def SeifertSmallRepresentativeStatement : Prop :=
  ∀ (k : Knot) (w : SeifertSurfaceWitness.{u} k),
    ∃ w0 : SeifertSurfaceWitness.{0} k,
      Nonempty (w.surface.core.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ w0.surface.core.carrier) ∧
      ∀ g : ℕ, SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g ↔
        SurfaceHomology.HasHomologicalGenus w0.surface.core.carrier g

def SliceUniverseIndependenceStatement : Prop :=
  ∀ k : Knot, homologicalSliceGenus.{u} k = homologicalSliceGenus.{v} k

def SeifertUniverseIndependenceStatement : Prop :=
  ∀ k : Knot, homologicalSeifertGenus.{u} k = homologicalSeifertGenus.{v} k

-- Exact output statements for still-open all-surface / 4D suppliers.
def BoundaryCircleExistenceStatement : Prop :=
  ∀ S : CompactSurfaceCore.{u}, IsConnected (boundaryModel.boundary S.carrier) →
    Nonempty (OrientedBoundaryCircle S)

def ZeroGenusToIntrinsicNeatStatement : Prop :=
  ∀ (k : Knot) (w : SliceSurfaceWitness.{u} k),
    SurfaceHomology.HasHomologicalGenus w.surface.core.carrier 0 →
    ∃ d : IntrinsicNeatClaspNumber.IntrinsicNeatDiskWitness k,
      IntrinsicNeatClaspNumber.intrinsicNeatTotalDoublePointCount d.disk = 0

def ZeroGenusToSharedImmersedDiskStatement : Prop :=
  ∀ (k : Knot) (w : SliceSurfaceWitness.{u} k),
    SurfaceHomology.HasHomologicalGenus w.surface.core.carrier 0 →
    ∃ d : ClaspNumber.DiskWitness k,
      KnotHolonomy.Dots.SharedGeometry.totalDoublePointCount d.disk = 0

-- This is the existing common slice predicate, not a parallel disk model.
def ZeroGenusToCollaredSliceStatement : Prop :=
  ∀ (k : Knot) (w : SliceSurfaceWitness.{u} k),
    SurfaceHomology.HasHomologicalGenus w.surface.core.carrier 0 →
    CollaredSliceDisk.CollaredSlice k

/-! The following algebra is independent of surface classification. -/

/-- An inhabited natural candidate family has an actual least candidate. -/
theorem candidate_iInf_eq_least (P : ℕ → Prop) [DecidablePred P] (h : ∃ g, P g) :
    (⨅ (g : ℕ) (_ : P g), (g : ℕ∞)) = (Nat.find h : ℕ∞) := by
  classical
  apply le_antisymm
  · exact iInf_le_of_le (Nat.find h) (iInf_le_of_le (Nat.find_spec h) le_rfl)
  · exact le_iInf fun g => le_iInf fun hg => by
      exact_mod_cast Nat.find_min' h hg

/-- Zero extended infimum is attained by a genuine zero candidate. -/
theorem candidate_iInf_eq_zero_iff (P : ℕ → Prop) :
    (⨅ (g : ℕ) (_ : P g), (g : ℕ∞)) = 0 ↔ P 0 := by
  classical
  constructor
  · intro hzero
    by_contra hnone
    have hge : (1 : ℕ∞) ≤ ⨅ (g : ℕ) (_ : P g), (g : ℕ∞) := by
      exact le_iInf fun g => le_iInf fun hg => by
        have hp : 0 < g := Nat.pos_of_ne_zero fun he => hnone (he ▸ hg)
        exact_mod_cast hp
    simp only [hzero] at hge
    exact (by norm_num : ¬ (1 : ℕ∞) ≤ 0) hge
  · intro h
    apply le_antisymm
    · exact iInf_le_of_le 0 (iInf_le_of_le h le_rfl)
    · exact bot_le

theorem sliceGenus_eq_zero_iff_candidate (k : Knot) :
    homologicalSliceGenus.{u} k = 0 ↔ SliceGenusCandidate.{u} k 0 :=
  candidate_iInf_eq_zero_iff (SliceGenusCandidate.{u} k)

theorem seifertGenus_eq_zero_iff_candidate (k : Knot) :
    homologicalSeifertGenus.{u} k = 0 ↔ SeifertGenusCandidate.{u} k 0 :=
  candidate_iInf_eq_zero_iff (SeifertGenusCandidate.{u} k)

/-- Finite actual candidate data gives the attained genus without a Nat fallback. -/
theorem exists_sliceGenus_minimizer (k : Knot) (h : ∃ g, SliceGenusCandidate.{u} k g) :
    ∃ (g : ℕ) (w : SliceSurfaceWitness.{u} k),
      SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g ∧
      homologicalSliceGenus.{u} k = (g : ℕ∞) := by
  classical
  obtain ⟨w, hw⟩ := Nat.find_spec h
  exact ⟨Nat.find h, w, hw, candidate_iInf_eq_least (SliceGenusCandidate.{u} k) h⟩

theorem exists_seifertGenus_minimizer (k : Knot) (h : ∃ g, SeifertGenusCandidate.{u} k g) :
    ∃ (g : ℕ) (w : SeifertSurfaceWitness.{u} k),
      SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g ∧
      homologicalSeifertGenus.{u} k = (g : ℕ∞) := by
  classical
  obtain ⟨w, hw⟩ := Nat.find_spec h
  exact ⟨Nat.find h, w, hw, candidate_iInf_eq_least (SeifertGenusCandidate.{u} k) h⟩

/-- Geometry and a SAME-carrier H1 proof supply a genuine candidate. -/
theorem SliceSurfaceWitness.candidate {k : Knot} (w : SliceSurfaceWitness.{u} k)
    {g : ℕ} (hg : SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g) :
    SliceGenusCandidate.{u} k g := ⟨w, hg⟩

theorem SeifertSurfaceWitness.candidate {k : Knot} (w : SeifertSurfaceWitness.{u} k)
    {g : ℕ} (hg : SurfaceHomology.HasHomologicalGenus w.surface.core.carrier g) :
    SeifertGenusCandidate.{u} k g := ⟨w, hg⟩

/-- The open all-surface classification contract is a hypothesis here, never a field. -/
theorem candidate_of_general_genus {k : Knot} (w : SliceSurfaceWitness.{u} k)
    (hgen : GeneralGenusExistenceStatement.{u}) : ∃ g, SliceGenusCandidate.{u} k g := by
  obtain ⟨g, hg⟩ := hgen w.surface.core (surface_boundary_connected w.surface)
  exact ⟨g, w.candidate hg⟩

end KnotHolonomy.Geometry.SurfaceGenus
