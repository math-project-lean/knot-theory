import KnotHolonomy.ProofExecution20261018.Task0204BoundaryGeometry

/-!
First annular slice of the same original 02.04 boundary transport.
Eight original B declarations are extracted without body changes. The only
visibility change exports the existing canonical-point value lemma needed
by the remaining five declarations. The accepted Geometry/Core API is used;
no original boundary-transport Goal completion is claimed by this slice.
Relative diagnostic files record writes reached only, not proof acceptance.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.KnotExteriorRetraction
open KnotHolonomy.Family.KnotExteriorPolarCoordinates
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Family.KnotExteriorPeripheralLoops

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_00.txt" "ELAB_STAGE_ANNULAR_00_IMPORTS_AND_OPTIONS\n"
  IO.println "ELAB_STAGE_ANNULAR_00_IMPORTS_AND_OPTIONS"
  (← IO.getStdout).flush

/-- Joint longitude geometry with its knot parameter abstract. -/
private def longitudeAnnulusMap (K : KnotType.Representative) :
    C(PositiveTubeRadius K × Circle, KnotComplement.Complement K) := by
  let ν : C(PositiveTubeRadius K × Circle, PuncturedFiberDomain K) :=
    (normalAnnulusCoordinates K).comp
      ⟨fun p => (p.1, (1 : Circle)), continuous_fst.prodMk continuous_const⟩
  let hcoord := continuous_snd.prodMk (continuous_subtype_val.comp ν.continuous)
  have hraw := Continuous.comp'
    (f := fun p : PositiveTubeRadius K × Circle => (p.2, (ν p : E2)))
    (g := fun p : Source => tubeMap K p) (tubeMap_contMDiff K).continuous hcoord
  exact
    { toFun := fun p => ⟨tubeMap K (p.2, (ν p : E2)),
        tubeMap_not_mem_knotImage_of_nonzero K p.2 (ν p) (ν p).property.1
          (ν p).property.2⟩
      continuous_toFun := (hraw.congr (fun _ => rfl)).subtype_mk _ }

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_01.txt" "ELAB_STAGE_ANNULAR_01_FIRST_MAP\n"
  IO.println "ELAB_STAGE_ANNULAR_01_FIRST_MAP"
  (← IO.getStdout).flush

/-- Actual mapping is a typed ContinuousMap composition, not higher-order inference. -/
def actualLongitudeAnnulus (m : ℕ) (hm : 2 ≤ m) :
    C(PositiveTubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) × Circle,
      KnotComplement.Complement (sourceEndpointRepresentative m)) :=
  (⟨actualEndpointComplementDiffeomorph m hm,
    (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous⟩ :
    C(KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m),
      KnotComplement.Complement (sourceEndpointRepresentative m))).comp
    (longitudeAnnulusMap (OrientedDoubleTwistEmbedding.actualRepresentative m))

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_02.txt" "ELAB_STAGE_ANNULAR_02_ACTUAL_LONGITUDE_ANNULUS\n"
  IO.println "ELAB_STAGE_ANNULAR_02_ACTUAL_LONGITUDE_ANNULUS"
  (← IO.getStdout).flush

private theorem actualLongitudeAnnulus_base (m : ℕ) (hm : 2 ≤ m)
    (r : PositiveTubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    actualLongitudeAnnulus m hm (r, 1) = actualMappedSourceAnnulus m hm (r, 1) := rfl

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_03.txt" "ELAB_STAGE_ANNULAR_03_ACTUAL_ANNULUS_BASE\n"
  IO.println "ELAB_STAGE_ANNULAR_03_ACTUAL_ANNULUS_BASE"
  (← IO.getStdout).flush

def canonicalTubePoint (K : KnotType.Representative) : ↥(tubePart K) :=
  ⟨boundaryToComplement K (1, 1),
    ⟨boundarySource K (1, 1), boundarySource_mem_closed K (1, 1), rfl⟩⟩

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_04.txt" "ELAB_STAGE_ANNULAR_04_CANONICAL_TUBE_POINT\n"
  IO.println "ELAB_STAGE_ANNULAR_04_CANONICAL_TUBE_POINT"
  (← IO.getStdout).flush

theorem tubeTorusMap_canonical (K : KnotType.Representative) :
    tubeTorusMap K (canonicalTubePoint K) = (1, 1) := by
  apply boundaryTorus_injective K
  have ht := tubeDeformation_one_eq_boundary K (canonicalTubePoint K)
  have he : (canonicalTubePoint K).val ∈ exteriorPart K := by
    exact (boundaryToExterior K (1, 1)).property
  rw [tubeDeformation_boundary K 1 (canonicalTubePoint K) he] at ht
  exact (congrArg (fun x : KnotComplement.Complement K => (x : KnotType.S3)) ht).symm

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_05.txt" "ELAB_STAGE_ANNULAR_05_TORUS_MAP_CANONICAL\n"
  IO.println "ELAB_STAGE_ANNULAR_05_TORUS_MAP_CANONICAL"
  (← IO.getStdout).flush

/-- Lift the literal local path, retaining every point and both fixed endpoints. -/
def actualLocalTubePath (m : ℕ) (hm : 2 ≤ m) :
    Path
      (⟨actualMappedSourceAnnulus m hm (actualComparisonSourceRadius m hm, 1),
        (by
          change (actualMappedSourceAnnulus m hm
            (actualComparisonSourceRadius m hm, 1) : KnotType.S3) ∈
              closedTube (sourceEndpointRepresentative m)
          simpa only [(actualLocalCanonicalJoiningPath m hm).source] using
            actual_local_joining_mem m hm 0)⟩ : ↥(tubePart (sourceEndpointRepresentative m)))
      (canonicalTubePoint (sourceEndpointRepresentative m)) where
  toFun t := ⟨actualLocalCanonicalJoiningPath m hm t, actual_local_joining_mem m hm t⟩
  continuous_toFun := (actualLocalCanonicalJoiningPath m hm).continuous.subtype_mk _
  source' := Subtype.ext (actualLocalCanonicalJoiningPath m hm).source
  target' := Subtype.ext (actualLocalCanonicalJoiningPath m hm).target

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_06.txt" "ELAB_STAGE_ANNULAR_06_ACTUAL_LOCAL_TUBE_PATH\n"
  IO.println "ELAB_STAGE_ANNULAR_06_ACTUAL_LOCAL_TUBE_PATH"
  (← IO.getStdout).flush

theorem mapped_annular_joining_comp {R : ℝ} {X : Type*} [TopologicalSpace X]
    (f : C(AnnularRadius R × Circle, X)) (a b c : AnnularRadius R) :
    (mappedAnnularJoiningPath f a c 1).Homotopic
      ((mappedAnnularJoiningPath f a b 1).trans (mappedAnnularJoiningPath f b c 1)) := by
  let f₁ : C(AnnularRadius R, X) :=
    ⟨fun r => f (r, 1), f.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he : ∀ u v : AnnularRadius R,
      (radialPath u v).map f₁.continuous = mappedAnnularJoiningPath f u v 1 := by
    intro u v
    apply Path.ext
    funext t
    change f (radialPath u v t, 1) = f (radialPath u v t, Circle.path 1 1 t)
    simp only [Circle.path_self, Path.refl_apply]
  have h := (actual_radialPath_comp a b c).map f₁
  simpa only [Path.map_trans, he] using h

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_07.txt" "ELAB_STAGE_ANNULAR_07_MAPPED_RADIAL_COMPOSITION\n"
  IO.println "ELAB_STAGE_ANNULAR_07_MAPPED_RADIAL_COMPOSITION"
  (← IO.getStdout).flush

theorem actual_longitude_joining_eq (m : ℕ) (hm : 2 ≤ m)
    (a b : PositiveTubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    mappedAnnularJoiningPath (actualLongitudeAnnulus m hm) a b 1 =
      mappedAnnularJoiningPath (actualMappedSourceAnnulus m hm) a b 1 := by
  apply Path.ext
  funext t
  change actualEndpointComplementDiffeomorph m hm
    (normalAnnulusMap _ (Circle.path 1 1 t) (radialPath a b t, 1)) =
      actualEndpointComplementDiffeomorph m hm
        (normalAnnulusMap _ 1 (radialPath a b t, Circle.path 1 1 t))
  simp only [Circle.path_self, Path.refl_apply]

#eval do
  IO.FS.createDirAll "_tmp_boundary_annular"
  IO.FS.writeFile "_tmp_boundary_annular/stage_08.txt" "ELAB_STAGE_ANNULAR_08_ACTUAL_LONGITUDE_JOINING\n"
  IO.println "ELAB_STAGE_ANNULAR_08_ACTUAL_LONGITUDE_JOINING"
  (← IO.getStdout).flush

#check actualLongitudeAnnulus
#check canonicalTubePoint
#check tubeTorusMap_canonical
#check actualLocalTubePath
#check mapped_annular_joining_comp
#check actual_longitude_joining_eq
#print axioms actualLongitudeAnnulus
#print axioms canonicalTubePoint
#print axioms tubeTorusMap_canonical
#print axioms actualLocalTubePath
#print axioms mapped_annular_joining_comp
#print axioms actual_longitude_joining_eq
#print actualLongitudeAnnulus
#print canonicalTubePoint
#print tubeTorusMap_canonical
#print actualLocalTubePath
#print mapped_annular_joining_comp
#print actual_longitude_joining_eq

end KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
