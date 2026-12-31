import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalProperSmoothEmbedding
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalOrientationCoefficients
import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Constructions
import Mathlib.Logic.Relation

/-!
The cylindrical completion is the actual adjunction of the already fixed compact
blow-up and its intrinsic boundary times [0,infinity). The completed surface is
formed by the identical construction on the actual punctured source. No arbitrary
replacement manifold, surface, or map is chosen.

`Geometry` is the explicitly outstanding geometric CONSTRUCTION OUTPUT of 07.04:
it supplies smooth structures and orientations on these fixed topological
quotients. `GeometryGoal` remains unproved. Its fields contain no ASD/Fredholm,
compactification, gluing, invariant, or final-inequality conclusion.
-/
noncomputable section
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

abbrev EndTime := Set.Ici (0 : ℝ)
def endTimeZero : EndTime := ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩

section Adjunction
variable {M N : Type*}

abbrev Pieces (M : Type*) (A : Set M) := M ⊕ (A × EndTime)

def seam (A : Set M) (x y : Pieces M A) : Prop :=
  ∃ a : A, x = Sum.inl a.val ∧ y = Sum.inr (a, endTimeZero)

def seamSetoid (A : Set M) : Setoid (Pieces M A) :=
  Relation.EqvGen.setoid (seam A)

abbrev Attach (M : Type*) (A : Set M) := Quotient (seamSetoid A)

def core (A : Set M) (m : M) : Attach M A :=
  Quotient.mk (seamSetoid A) (Sum.inl m)

def endMap (A : Set M) (a : A × EndTime) : Attach M A :=
  Quotient.mk (seamSetoid A) (Sum.inr a)

theorem core_eq_end_zero (A : Set M) (a : A) :
    core A a.val = endMap A (a, endTimeZero) :=
  Quotient.sound (.rel _ _ ⟨a, rfl, rfl⟩)

def piecesMap {A : Set M} {B : Set N} (f : M → N) (hf : MapsTo f A B) :
    Pieces M A → Pieces N B
  | Sum.inl m => Sum.inl (f m)
  | Sum.inr p => Sum.inr (⟨f p.1.val, hf p.1.property⟩, p.2)

theorem piecesMap_respects {A : Set M} {B : Set N} (f : M → N)
    (hf : MapsTo f A B) {x y : Pieces M A}
    (h : Relation.EqvGen (seam A) x y) :
    Relation.EqvGen (seam B) (piecesMap f hf x) (piecesMap f hf y) := by
  induction h with
  | rel x y h =>
      obtain ⟨a, rfl, rfl⟩ := h
      exact .rel _ _ ⟨⟨f a.val, hf a.property⟩, rfl, rfl⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

def attachMap {A : Set M} {B : Set N} (f : M → N) (hf : MapsTo f A B) :
    Attach M A → Attach N B :=
  Quotient.map (piecesMap f hf) (fun _ _ h => piecesMap_respects f hf h)

@[simp] theorem attachMap_core {A : Set M} {B : Set N} (f : M → N)
    (hf : MapsTo f A B) (m : M) :
    attachMap f hf (core A m) = core B (f m) := rfl

@[simp] theorem attachMap_end {A : Set M} {B : Set N} (f : M → N)
    (hf : MapsTo f A B) (p : A × EndTime) :
    attachMap f hf (endMap A p) =
      endMap B (⟨f p.1.val, hf p.1.property⟩, p.2) := rfl

variable [TopologicalSpace M]
theorem core_continuous (A : Set M) : Continuous (core A) :=
  continuous_quotient_mk'.comp continuous_inl

theorem endMap_continuous (A : Set M) : Continuous (endMap A) :=
  continuous_quotient_mk'.comp continuous_inr
end Adjunction

variable {K : Representative}

abbrev AmbientBoundary (d : ImmersedDisk K) := (𝓡∂ 4).boundary (GlobalBlowup d)
abbrev SourceBoundary (d : ImmersedDisk K) := (𝓡∂ 2).boundary (PuncturedSource d)
abbrev Ambient (d : ImmersedDisk K) := Attach (GlobalBlowup d) (AmbientBoundary d)
abbrev Surface (d : ImmersedDisk K) := Attach (PuncturedSource d) (SourceBoundary d)

def ambientCore (d : ImmersedDisk K) : GlobalBlowup d → Ambient d := core (AmbientBoundary d)
def surfaceCore (d : ImmersedDisk K) : PuncturedSource d → Surface d := core (SourceBoundary d)
def ambientEnd (d : ImmersedDisk K) : AmbientBoundary d × EndTime → Ambient d :=
  endMap (AmbientBoundary d)
def surfaceEnd (d : ImmersedDisk K) : SourceBoundary d × EndTime → Surface d :=
  endMap (SourceBoundary d)

theorem properTransform_maps_boundary (d : ImmersedDisk K) :
    MapsTo (globalProperTransform d) (SourceBoundary d) (AmbientBoundary d) := by
  intro p hp
  change p ∈ globalProperTransform d ⁻¹' (𝓡∂ 4).boundary (GlobalBlowup d)
  rw [globalProperTransform_boundary_preimage]
  exact hp

def boundarySurfaceMap (d : ImmersedDisk K) (p : SourceBoundary d) : AmbientBoundary d :=
  ⟨globalProperTransform d p.val, properTransform_maps_boundary d p.property⟩

def surfaceMap (d : ImmersedDisk K) : Surface d → Ambient d :=
  attachMap (globalProperTransform d) (properTransform_maps_boundary d)

@[simp] theorem surfaceMap_core (d : ImmersedDisk K) (p : PuncturedSource d) :
    surfaceMap d (surfaceCore d p) = ambientCore d (globalProperTransform d p) := rfl

@[simp] theorem surfaceMap_end (d : ImmersedDisk K) (p : SourceBoundary d × EndTime) :
    surfaceMap d (surfaceEnd d p) = ambientEnd d (boundarySurfaceMap d p.1, p.2) := rfl

def outerBoundary (d : ImmersedDisk K) (s : UnitS3) : AmbientBoundary d :=
  ⟨globalOuterCollar d (s, globalCollarTimeZero d),
    (globalOuterCollar_boundary_iff_zero d _).mpr rfl⟩

def innerBoundary (d : ImmersedDisk K) (s : UnitS3) : AmbientBoundary d :=
  ⟨globalInnerCollar d (s, globalCollarTimeZero d),
    (globalInnerCollar_boundary_iff_zero d _).mpr rfl⟩

def outerSourceBoundary (d : ImmersedDisk K) (z : Circle) : SourceBoundary d :=
  ⟨outerSourceCircle d z, by
    change outerSourceCircle d z ∈ (𝓡∂ 2).boundary (PuncturedSource d)
    rw [← source_boundary_parametrizations]
    exact Or.inl ⟨z, rfl⟩⟩

def innerSourceBoundary (d : ImmersedDisk K) (z : Circle) : SourceBoundary d :=
  ⟨innerSourceCircle d z, by
    change innerSourceCircle d z ∈ (𝓡∂ 2).boundary (PuncturedSource d)
    rw [← source_boundary_parametrizations]
    exact Or.inr ⟨z, rfl⟩⟩

@[simp] theorem boundarySurfaceMap_outer (d : ImmersedDisk K) (z : Circle) :
    boundarySurfaceMap d (outerSourceBoundary d z) = outerBoundary d (K z) := by
  apply Subtype.ext
  change globalProperTransform d (outerSourceCircle d z) =
    globalOuterCollar d (K z, globalCollarTimeZero d)
  rw [← restrictedOuterSourceCollar_zero d z]
  exact globalProperTransform_outer_collar d (z, globalCollarTimeZero d)

@[simp] theorem boundarySurfaceMap_inner (d : ImmersedDisk K) (z : Circle) :
    boundarySurfaceMap d (innerSourceBoundary d z) = innerBoundary d (unknotRepresentative z) := by
  apply Subtype.ext
  change globalProperTransform d (innerSourceCircle d z) =
    globalInnerCollar d (unknotRepresentative z, globalCollarTimeZero d)
  rw [← restrictedInnerSourceCollar_zero d z]
  exact globalProperTransform_inner_collar d (z, globalCollarTimeZero d)

def outerEnd (d : ImmersedDisk K) (p : UnitS3 × EndTime) : Ambient d :=
  ambientEnd d (outerBoundary d p.1, p.2)
def innerEndMap (d : ImmersedDisk K) (p : UnitS3 × EndTime) : Ambient d :=
  ambientEnd d (innerBoundary d p.1, p.2)
def outerSurfaceEnd (d : ImmersedDisk K) (p : Circle × EndTime) : Surface d :=
  surfaceEnd d (outerSourceBoundary d p.1, p.2)
def innerSurfaceEnd (d : ImmersedDisk K) (p : Circle × EndTime) : Surface d :=
  surfaceEnd d (innerSourceBoundary d p.1, p.2)

@[simp] theorem surfaceMap_outerEnd (d : ImmersedDisk K) (p : Circle × EndTime) :
    surfaceMap d (outerSurfaceEnd d p) = outerEnd d (K p.1, p.2) := by
  simp only [outerSurfaceEnd, surfaceMap_end, boundarySurfaceMap_outer, outerEnd]

@[simp] theorem surfaceMap_innerEnd (d : ImmersedDisk K) (p : Circle × EndTime) :
    surfaceMap d (innerSurfaceEnd d p) = innerEndMap d (unknotRepresentative p.1, p.2) := by
  simp only [innerSurfaceEnd, surfaceMap_end, boundarySurfaceMap_inner, innerEndMap]

def positiveTimeOpen : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
abbrev PositiveTime := positiveTimeOpen
abbrev ambientEndModel := (𝓡 3).prod 𝓘(ℝ, ℝ)
abbrev surfaceEndModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

def positiveTimeToEndTime (t : PositiveTime) : EndTime := ⟨t.val, by
  change (0 : ℝ) ≤ t.val
  have h := t.property
  change (0 : ℝ) < t.val at h
  exact le_of_lt h⟩
def outerOpenEnd (d : ImmersedDisk K) (p : UnitS3 × PositiveTime) : Ambient d :=
  outerEnd d (p.1, positiveTimeToEndTime p.2)
def innerOpenEnd (d : ImmersedDisk K) (p : UnitS3 × PositiveTime) : Ambient d :=
  innerEndMap d (p.1, positiveTimeToEndTime p.2)
def outerOpenSurfaceEnd (d : ImmersedDisk K) (p : Circle × PositiveTime) : Surface d :=
  outerSurfaceEnd d (p.1, positiveTimeToEndTime p.2)
def innerOpenSurfaceEnd (d : ImmersedDisk K) (p : Circle × PositiveTime) : Surface d :=
  innerSurfaceEnd d (p.1, positiveTimeToEndTime p.2)

/-- The literal old collar time is negated on the compact side of the seam. -/
def seamTimeOpen (d : ImmersedDisk K) : TopologicalSpace.Opens ℝ :=
  ⟨Ioi (-globalCollarWidth d), isOpen_Ioi⟩
abbrev SeamTime (d : ImmersedDisk K) := seamTimeOpen d

def compactSeamTime (d : ImmersedDisk K) (t : SeamTime d) (ht : (t : ℝ) ≤ 0) :
    CollarTime (globalCollarWidth d) :=
  ⟨-(t : ℝ), neg_nonneg.mpr ht, by
    have h := t.property
    change -globalCollarWidth d < (t : ℝ) at h
    linarith⟩

def outerSeam (d : ImmersedDisk K) (p : UnitS3 × SeamTime d) : Ambient d :=
  if h : (p.2 : ℝ) ≤ 0 then
    ambientCore d (globalOuterCollar d (p.1, compactSeamTime d p.2 h))
  else outerEnd d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)

def innerSeam (d : ImmersedDisk K) (p : UnitS3 × SeamTime d) : Ambient d :=
  if h : (p.2 : ℝ) ≤ 0 then
    ambientCore d (globalInnerCollar d (p.1, compactSeamTime d p.2 h))
  else innerEndMap d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)

def outerSurfaceSeam (d : ImmersedDisk K) (p : Circle × SeamTime d) : Surface d :=
  if h : (p.2 : ℝ) ≤ 0 then
    surfaceCore d (restrictedOuterSourceCollar d (p.1, compactSeamTime d p.2 h))
  else outerSurfaceEnd d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)

def innerSurfaceSeam (d : ImmersedDisk K) (p : Circle × SeamTime d) : Surface d :=
  if h : (p.2 : ℝ) ≤ 0 then
    surfaceCore d (restrictedInnerSourceCollar d (p.1, compactSeamTime d p.2 h))
  else innerSurfaceEnd d (p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)

abbrev Complement (d : ImmersedDisk K) := {q : Ambient d // q ∉ range (surfaceMap d)}

/-- The original orientation, read directly in the existing actual global atlas.
This is the same sign convention used by actual_global_oriented_atlas; no metric
or arbitrary four-volume is introduced to represent it. -/
def PositiveAmbientFrame (d : ImmersedDisk K) (p : GlobalBlowup d)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) : Prop :=
  ∃ a : GlobalBlowupPieces d, p ∈ (globalPieceChart d a).source ∧
    0 < globalOrientationCoefficient d a (((globalPieceChart d a).extend (𝓡∂ 4)) p) *
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)) p (v i))

/-- The original source-plane orientation, pulled back through its literal
inclusion into ordered E2. This is the coordinate determinant used by the
existing physicalSourceArea/properSourceReferenceArea construction. -/
def PositiveSourceFrame (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : Fin 2 → TangentSpace (𝓡∂ 2) p) : Prop :=
  0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i))

/-- Explicit construction output on fixed actual quotients, never a free manifold. -/
structure Geometry (d : ImmersedDisk K) where
  ambientT2 : T2Space (Ambient d)
  ambientSecondCountable : SecondCountableTopology (Ambient d)
  ambientCharts : ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (Ambient d)
  ambientManifold : letI := ambientCharts; IsManifold (𝓡 4) ∞ (Ambient d)
  surfaceT2 : T2Space (Surface d)
  surfaceSecondCountable : SecondCountableTopology (Surface d)
  surfaceCharts : ChartedSpace (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2) (Surface d)
  surfaceManifold : letI := surfaceCharts; IsManifold (𝓡 2) ∞ (Surface d)
  surfaceEmbedding : letI := ambientCharts; letI := surfaceCharts
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (surfaceMap d)
  surfaceClosed : IsClosed (range (surfaceMap d))
  ambientOrientation : letI := ambientCharts; KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.SmoothOrientation (n := 4) (Ambient d)
  surfaceOrientation : letI := surfaceCharts; KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.SmoothOrientation (n := 2) (Surface d)
  ambientCore_smooth : letI := ambientCharts
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (ambientCore d)
  surfaceCore_smooth : letI := surfaceCharts
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (surfaceCore d)
  ambientCore_immersion : letI := ambientCharts
    IsImmersion (𝓡∂ 4) (𝓡 4) ∞ (ambientCore d)
  surfaceCore_immersion : letI := surfaceCharts
    IsImmersion (𝓡∂ 2) (𝓡 2) ∞ (surfaceCore d)
  outerSeam_immersion : letI := ambientCharts
    IsImmersion ambientEndModel (𝓡 4) ∞ (outerSeam d)
  innerSeam_immersion : letI := ambientCharts
    IsImmersion ambientEndModel (𝓡 4) ∞ (innerSeam d)
  outerSeam_openEmbedding : IsOpenEmbedding (outerSeam d)
  innerSeam_openEmbedding : IsOpenEmbedding (innerSeam d)
  outerSurfaceSeam_immersion : letI := surfaceCharts
    IsImmersion surfaceEndModel (𝓡 2) ∞ (outerSurfaceSeam d)
  innerSurfaceSeam_immersion : letI := surfaceCharts
    IsImmersion surfaceEndModel (𝓡 2) ∞ (innerSurfaceSeam d)
  outerSurfaceSeam_openEmbedding : IsOpenEmbedding (outerSurfaceSeam d)
  innerSurfaceSeam_openEmbedding : IsOpenEmbedding (innerSurfaceSeam d)
  outerOpenEnd_immersion : letI := ambientCharts
    IsImmersion ambientEndModel (𝓡 4) ∞ (outerOpenEnd d)
  innerOpenEnd_immersion : letI := ambientCharts
    IsImmersion ambientEndModel (𝓡 4) ∞ (innerOpenEnd d)
  outerOpenEnd_openEmbedding : IsOpenEmbedding (outerOpenEnd d)
  innerOpenEnd_openEmbedding : IsOpenEmbedding (innerOpenEnd d)
  outerOpenSurfaceEnd_immersion : letI := surfaceCharts
    IsImmersion surfaceEndModel (𝓡 2) ∞ (outerOpenSurfaceEnd d)
  innerOpenSurfaceEnd_immersion : letI := surfaceCharts
    IsImmersion surfaceEndModel (𝓡 2) ∞ (innerOpenSurfaceEnd d)
  outerOpenSurfaceEnd_openEmbedding : IsOpenEmbedding (outerOpenSurfaceEnd d)
  innerOpenSurfaceEnd_openEmbedding : IsOpenEmbedding (innerOpenSurfaceEnd d)
  outerOpenEnd_surface_preimage :
    outerOpenEnd d ⁻¹' range (surfaceMap d) = {p | p.1 ∈ range K}
  innerOpenEnd_surface_preimage :
    innerOpenEnd d ⁻¹' range (surfaceMap d) = {p | p.1 ∈ range unknotRepresentative}
  ambientOrientation_core : letI := ambientCharts
    ∀ (p : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
      PositiveAmbientFrame d p v →
      0 < ambientOrientation.topForm (ambientCore d p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) p (v i))
  surfaceOrientation_core : letI := surfaceCharts
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      PositiveSourceFrame d p v →
      0 < surfaceOrientation.topForm (surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p (v i))

abbrev ClosedAnnulusTime := Set.Icc (0 : ℝ) 1
def closedAnnulusTimeZero : ClosedAnnulusTime := ⟨0, le_rfl, by norm_num⟩
def closedAnnulusTimeOne : ClosedAnnulusTime := ⟨1, by norm_num, le_rfl⟩

/-- An explicit standard-annulus certificate on the same compact source, with
both original boundary circle parametrizations, records the genus-zero task. -/
def SourceAnnulusGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K),
    ∃ e : PuncturedSource d ≃ₜ (Circle × ClosedAnnulusTime),
      (∀ z : Circle, e (outerSourceCircle d z) = (z, closedAnnulusTimeOne)) ∧
      (∀ z : Circle, e (innerSourceCircle d z) = (z, closedAnnulusTimeZero))

/-- This is an open theorem obligation, not a declared instance or assumed axiom. -/
def GeometryGoal : Prop := ∀ (K : Representative) (d : ImmersedDisk K), Nonempty (Geometry d)

namespace Geometry
variable {d : ImmersedDisk K}

def toCompletedPair (G : Geometry d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceT2
    letI := G.surfaceSecondCountable
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.CompletedPair (Ambient d) (Surface d) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact {
    surface := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (surfaceMap d) G.surfaceEmbedding
    surface_image_closed := G.surfaceClosed
    ambient_orientation := G.ambientOrientation
    surface_orientation := G.surfaceOrientation }

def complementOpen (G : Geometry d) : TopologicalSpace.Opens (Ambient d) :=
  ⟨(range (surfaceMap d))ᶜ, G.surfaceClosed.isOpen_compl⟩

end Geometry
end KnotHolonomy.FullContracts20261013.Completion
