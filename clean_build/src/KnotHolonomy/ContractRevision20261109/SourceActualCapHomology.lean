import KnotHolonomy.ContractRevision20261109.SourceActualCurtainRetraction

/-! The actual rational singular H1 of the SAME cap and curtain, with the
native physical band-loop basis. Complex coefficient change and the actual
branched-cover H2/intersection calculation remain distinct obligations. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold CategoryTheory
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapHomology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.Topology
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
open SourceActualCurtainCoordinates SourceActualCurtainRetraction
open SurfaceHomology SingularLoopClass SingularLoopNaturality

theorem sourceHomologyPositive (x : TargetSpectralPoint) : 0<x.m :=
  lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm

def sourceSurfaceH1Basis (x : TargetSpectralPoint) :
    Module.Basis (Fin 2) ℚ (H1Q (CurtainSurface x)) :=
  SeifertPositiveSurfaceSpine.native_surfaceHomologyBasis x.m (sourceHomologyPositive x)

def sourceSurfaceH1Coordinates (x : TargetSpectralPoint) :
    H1Q (CurtainSurface x) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  SeifertPositiveSurfaceSpine.surfaceH1Coordinates x.m (sourceHomologyPositive x)

def sourceSurfaceBase (x : TargetSpectralPoint) : CurtainSurface x :=
  SeifertPositiveSurfaceSpine.surfaceBase x.m (sourceHomologyPositive x)

def sourceSurfaceBandLoop (x : TargetSpectralPoint) (p : Fin 2) :
    Path (sourceSurfaceBase x) (sourceSurfaceBase x) :=
  SeifertPositiveSurfaceSpine.physicalCoreLoop x.m (sourceHomologyPositive x) p

theorem sourceSurfaceH1Basis_bandLoop (x : TargetSpectralPoint) (p : Fin 2) :
    sourceSurfaceH1Basis x p=loopClass (sourceSurfaceBandLoop x p) :=
  SeifertPositiveSurfaceSpine.surfaceHomologyBasis_physicalCoreLoop x.m (sourceHomologyPositive x) p

def sourceCapCoordinates (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    CurtainSurface x ≃ₜ ActualCapSpace x d :=
  (sourceCap x d).isClosedEmbedding.isEmbedding.toHomeomorph

theorem sourceCapCoordinates_value (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : CurtainSurface x) : (sourceCapCoordinates x d p).val=(sourceCap x d).map p := rfl

def curtainSurfaceHomotopyEquiv (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    ContinuousMap.HomotopyEquiv (CurtainSpace x d) (CurtainSurface x) where
  toFun := curtainProjection x d
  invFun := curtainCapInclusion x d
  left_inv := ⟨(curtainDeformation x d).symm⟩
  right_inv := by
    have h : (curtainProjection x d).comp (curtainCapInclusion x d)=ContinuousMap.id (CurtainSurface x) := by
      apply ContinuousMap.ext
      exact curtainProjection_inclusion x d
    rw [h]

def surfaceToCapH1 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    H1Q (CurtainSurface x) ≃ₗ[ℚ] H1Q (ActualCapSpace x d) :=
  homotopyEquivH1LinearEquiv (sourceCapCoordinates x d).toHomotopyEquiv

def surfaceToCurtainH1 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    H1Q (CurtainSurface x) ≃ₗ[ℚ] H1Q (CurtainSpace x d) :=
  homotopyEquivH1LinearEquiv (curtainSurfaceHomotopyEquiv x d).symm

theorem surfaceToCapH1_actual_map (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (a : H1Q (CurtainSurface x)) :
    surfaceToCapH1 x d a=(H1Functor.map (TopCat.ofHom (sourceCapCoordinates x d).toHomotopyEquiv.toFun)).hom a := rfl

theorem surfaceToCurtainH1_actual_map (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (a : H1Q (CurtainSurface x)) :
    surfaceToCurtainH1 x d a=(H1Functor.map (TopCat.ofHom (curtainCapInclusion x d))).hom a := rfl

def sourceCapH1Coordinates (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    H1Q (ActualCapSpace x d) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (surfaceToCapH1 x d).symm.trans (sourceSurfaceH1Coordinates x)

def sourceCurtainH1Coordinates (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    H1Q (CurtainSpace x d) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (surfaceToCurtainH1 x d).symm.trans (sourceSurfaceH1Coordinates x)

def sourceCapH1Basis (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Module.Basis (Fin 2) ℚ (H1Q (ActualCapSpace x d)) :=
  (sourceSurfaceH1Basis x).map (surfaceToCapH1 x d)

def sourceCurtainH1Basis (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Module.Basis (Fin 2) ℚ (H1Q (CurtainSpace x d)) :=
  (sourceSurfaceH1Basis x).map (surfaceToCurtainH1 x d)

def sourceCapBandLoop (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : Fin 2) :
    Path (sourceCapCoordinates x d (sourceSurfaceBase x)) (sourceCapCoordinates x d (sourceSurfaceBase x)) :=
  (sourceSurfaceBandLoop x p).map (sourceCapCoordinates x d).continuous

def sourceCurtainBandLoop (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : Fin 2) :
    Path (curtainCapInclusion x d (sourceSurfaceBase x)) (curtainCapInclusion x d (sourceSurfaceBase x)) :=
  (sourceSurfaceBandLoop x p).map (curtainCapInclusion x d).continuous

theorem sourceCapH1Basis_actual_bandLoop (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : Fin 2) :
    sourceCapH1Basis x d p=loopClass (sourceCapBandLoop x d p) := by
  rw [sourceCapH1Basis,Module.Basis.map_apply,sourceSurfaceH1Basis_bandLoop,surfaceToCapH1_actual_map]
  exact loopClass_map (sourceCapCoordinates x d).toHomotopyEquiv.toFun (sourceSurfaceBandLoop x p)

theorem sourceCurtainH1Basis_actual_bandLoop (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : Fin 2) :
    sourceCurtainH1Basis x d p=loopClass (sourceCurtainBandLoop x d p) := by
  rw [sourceCurtainH1Basis,Module.Basis.map_apply,sourceSurfaceH1Basis_bandLoop,surfaceToCurtainH1_actual_map]
  exact loopClass_map (curtainCapInclusion x d) (sourceSurfaceBandLoop x p)

theorem sourceCapH1_finiteDimensional (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    FiniteDimensional ℚ (H1Q (ActualCapSpace x d)) := (sourceCapH1Coordinates x d).symm.finiteDimensional

theorem sourceCurtainH1_finiteDimensional (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    FiniteDimensional ℚ (H1Q (CurtainSpace x d)) := (sourceCurtainH1Coordinates x d).symm.finiteDimensional

theorem sourceCapH1_finrank (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Module.finrank ℚ (H1Q (ActualCapSpace x d))=2 := by
  rw [(sourceCapH1Coordinates x d).finrank_eq]
  simp

theorem sourceCurtainH1_finrank (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    Module.finrank ℚ (H1Q (CurtainSpace x d))=2 := by
  rw [(sourceCurtainH1Coordinates x d).finrank_eq]
  simp

#print axioms sourceSurfaceH1Basis_bandLoop
#print axioms surfaceToCapH1_actual_map
#print axioms surfaceToCurtainH1_actual_map
#print axioms sourceCapH1Basis_actual_bandLoop
#print axioms sourceCurtainH1Basis_actual_bandLoop
#print axioms sourceCurtainH1_finrank
end KnotHolonomy.ContractRevision20261109.SourceActualCapHomology
