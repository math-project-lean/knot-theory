import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
import KnotHolonomy.ProofExecution20261113.HermitianFrameTransition
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Maps.Basic

noncomputable section
open Set Function Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:BEGIN:NOT_PASS"; err.flush

section Frame

/-- The actual B57 domain pulled back to the original complement. -/
private def domain (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    Subtype.val ⁻¹' HermitianLocalUnitaryFrame.frameDomain E a.val

private theorem domain_open (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    IsOpen (domain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val).1.preimage continuous_subtype_val

private theorem mem_domain (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    a ∈ domain E a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val).2.1

/-- The original unitary frame, restricted to the same complement. -/
private def frame (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    E.Fiber q ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    HermitianLocalUnitaryFrame.localUnitaryFrame E a.val q.val

/-- The actual B38 isometry, with no change of adjoint carrier or norm. -/
private def coordinate (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    AdjointUnitaryConjugation.adjointConjugation E q (frame E a q)

private theorem coordinate_end (a q : ASDGeometry.Complement G)
    (T : ASDAdjoint.Fiber E q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.AdjointFiber.toEnd SU2Model (coordinate E a q T) =
      ASDAdjoint.conjugateInFrame E q (frame E a q) T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q
    (frame E a q)) T

private theorem coordinate_inverse_end (a q : ASDGeometry.Complement G)
    (T : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) ((coordinate E a q).symm T) =
      (frame E a q).symm.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd SU2Model T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact congrFun (AdjointUnitaryConjugation.adjointConjugation_symm_full_value E q
    (frame E a q)) T

private theorem coordinate_transition_end (a b q : ASDGeometry.Complement G)
    (T : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.AdjointFiber.toEnd SU2Model (coordinate E b q ((coordinate E a q).symm T)) =
      ((frame E a q).symm.trans (frame E b q)).conjStarAlgEquiv
        (ASDAdjoint.AdjointFiber.toEnd SU2Model T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact congrFun (AdjointUnitaryConjugation.adjointConjugation_transition_full_value E q
    (frame E a q) (frame E b q)) T

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:POINTWISE_DRAFT:NOT_PASS"; err.flush

/-- Set-level pretrivialization by actual frame conjugation. -/
private def pretrivialization (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Pretrivialization ASDAdjoint.AdjointModel (π ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact {
    toFun p := (p.proj, coordinate E a p.proj p.snd)
    invFun p := ⟨p.1, (coordinate E a p.1).symm p.2⟩
    source := (π ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) ⁻¹' domain E a
    target := domain E a ×ˢ Set.univ
    map_source' := by intro p hp; exact ⟨hp, Set.mem_univ _⟩
    map_target' := by intro p hp; exact hp.1
    left_inv' := by intro p hp; cases p; simp
    right_inv' := by intro p hp; cases p; simp
    open_target := (domain_open E a).prod isOpen_univ
    baseSet := domain E a
    open_baseSet := domain_open E a
    source_eq := rfl
    target_eq := rfl
    proj_toFun := by intros; rfl
  }

/-- Recover the actual adjoint subtype from the old complex endomorphism model.
The intermediate carrier is the original half-trace Frobenius space. -/
private def recoverAdjoint : ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.AdjointModel :=
  (ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto.comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm.toContinuousLinearMap.restrictScalars ℝ)

private theorem recoverAdjoint_endInclusion (z : ASDAdjoint.AdjointModel) :
    recoverAdjoint (ASDAdjoint.AdjointFiber.endInclusion SU2Model z) = z := by
  change (ASDAdjoint.adjointSubmodule SU2Model).orthogonalProjectionOnto z.val = z
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

/-- The entire pointwise change of coordinates is the actual B38 composition. -/
private def transition (a b q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    ((coordinate E a q).symm.trans (coordinate E b q)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem transition_apply (a b q : ASDGeometry.Complement G)
    (z : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    transition E a b q z = coordinate E b q ((coordinate E a q).symm z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  rfl
private theorem transition_recovered (a b q : ASDGeometry.Complement G)
    (z : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    transition E a b q z =
      recoverAdjoint (((frame E a q).symm.trans (frame E b q)).conjStarAlgEquiv
        (ASDAdjoint.AdjointFiber.toEnd SU2Model z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  rw [← coordinate_transition_end E a b q z]
  change (coordinate E b q ((coordinate E a q).symm z)) =
    recoverAdjoint (ASDAdjoint.AdjointFiber.endInclusion SU2Model
      (coordinate E b q ((coordinate E a q).symm z)))
  exact (recoverAdjoint_endInclusion _).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:RECOVERY_DRAFT:NOT_PASS"; err.flush


/-- The original subtype inclusion has its original induced topology. -/
private def totalEndInclusion :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) →
    TotalSpace ASDAdjoint.EndModel (ASDAdjoint.EndFiber E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    fun p => ⟨p.proj, ASDAdjoint.AdjointFiber.toEnd _ p.snd⟩

private theorem totalEndInclusion_inducing :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Topology.IsInducing (totalEndInclusion E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact Topology.IsInducing.induced (totalEndInclusion E)

/-- A single fiber inclusion is the actual subtype inclusion followed by the
original Frobenius/operator homeomorphism. -/
private theorem fiberEndInclusion_inducing (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Topology.IsInducing (ASDAdjoint.AdjointFiber.endInclusion (E.Fiber q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hsub : Topology.IsInducing ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL) :=
    (Submodule.isEmbedding_subtypeL _).isInducing
  have hop := (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).toHomeomorph.isInducing
  have h := hop.comp hsub
  change Topology.IsInducing (fun z : ASDAdjoint.Fiber E q =>
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)) z.val) at h
  change Topology.IsInducing (fun z : ASDAdjoint.Fiber E q =>
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)) z.val)
  exact h

private theorem fiberMk_inducing (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Topology.IsInducing (TotalSpace.mk q : ASDAdjoint.Fiber E q →
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hcomp := (FiberBundle.totalSpaceMk_isInducing ASDAdjoint.EndModel
    (ASDAdjoint.EndFiber E) q).comp (fiberEndInclusion_inducing E q)
  apply (totalEndInclusion_inducing E).of_comp_iff.mp
  change Topology.IsInducing (fun z : ASDAdjoint.Fiber E q =>
    (⟨q, ASDAdjoint.AdjointFiber.toEnd _ z⟩ : TotalSpace ASDAdjoint.EndModel
      (ASDAdjoint.EndFiber E)))
  change Topology.IsInducing (fun z : ASDAdjoint.Fiber E q =>
    (⟨q, ASDAdjoint.AdjointFiber.toEnd _ z⟩ : TotalSpace ASDAdjoint.EndModel
      (ASDAdjoint.EndFiber E))) at hcomp
  exact hcomp

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:FIBER_INDUCING_DRAFT:NOT_PASS"; err.flush


/-- B59 applies on the actual pulled-back overlap of the same two B57 domains. -/
private theorem frameTransitionOperator_restricted_smooth
    (a b : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (fun q : ASDGeometry.Complement G =>
        HermitianFrameTransition.frameTransitionOperator E a.val b.val q.val)
      (domain E a ∩ domain E b) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have h := HermitianFrameTransition.frameTransitionOperator_smooth E a.val b.val
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : G.complementOpen → Completion.Ambient d) :=
    contMDiff_subtype_val
  have hm : MapsTo (Subtype.val : G.complementOpen → Completion.Ambient d)
      (domain E a ∩ domain E b)
      (HermitianLocalUnitaryFrame.frameDomain E a.val ∩
        HermitianLocalUnitaryFrame.frameDomain E b.val) := by
    intro q hq
    exact ⟨hq.1, hq.2⟩
  exact h.comp hv.contMDiffOn hm

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:RESTRICTED_B59_DRAFT:NOT_PASS"; err.flush


/-- Pin the canonical operator-norm dictionaries on the existing complex
endomorphism model; the carrier and norm are unchanged. -/
local instance endModelNormedAddGroup : NormedAddCommGroup ASDAdjoint.EndModel := inferInstance
local instance endModelNormedSpace : NormedSpace ℝ ASDAdjoint.EndModel := inferInstance

/-- Complex operator composition, restricted as a genuine real bilinear CLM. -/
private def complexCompReal : ASDAdjoint.EndModel →L[ℝ]
    ASDAdjoint.EndModel →L[ℝ] ASDAdjoint.EndModel :=
  (ContinuousLinearMap.compL ℂ SU2Model SU2Model SU2Model).bilinearRestrictScalars ℝ

private theorem complexCompReal_apply (A B : ASDAdjoint.EndModel) :
    complexCompReal A B = A.comp B := rfl

private theorem transition_column_smooth (a b : ASDGeometry.Complement G)
    (z : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun q => transition E a b q z) (domain E a ∩ domain E b) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let U := domain E a ∩ domain E b
  let A : ASDGeometry.Complement G → ASDAdjoint.EndModel := fun q =>
    HermitianFrameTransition.frameTransitionOperator E a.val b.val q.val
  let B : ASDGeometry.Complement G → ASDAdjoint.EndModel := fun q =>
    HermitianFrameTransition.frameTransitionOperator E b.val a.val q.val
  have hA : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞ A U :=
    frameTransitionOperator_restricted_smooth E a b
  have hB : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞ B U := by
    apply (frameTransitionOperator_restricted_smooth E b a).mono
    intro q hq
    exact ⟨hq.2, hq.1⟩
  let Z : ASDAdjoint.EndModel := ASDAdjoint.AdjointFiber.endInclusion SU2Model z
  have hAZ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (fun q => complexCompReal (A q) Z) U := by
    have hc := complexCompReal.contMDiff.comp_contMDiffOn hA
    exact hc.clm_apply contMDiffOn_const
  have hAZB : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (fun q => complexCompReal (complexCompReal (A q) Z) (B q)) U := by
    have hc := complexCompReal.contMDiff.comp_contMDiffOn hAZ
    exact hc.clm_apply hB
  have hrec := recoverAdjoint.contMDiff.comp_contMDiffOn hAZB
  apply hrec.congr
  intro q hq
  rw [transition_recovered E a b q z]
  congr 1

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:TRANSITION_COLUMNS_DRAFT:NOT_PASS"; err.flush


/-- Reconstruct the actual real operator from all its columns in the fixed
orthonormal basis of the original adjoint model. -/
private theorem transition_smooth (a b : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
      (transition E a b) (domain E a ∩ domain E b) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  classical
  let n := Module.finrank ℝ ASDAdjoint.AdjointModel
  let bas : OrthonormalBasis (Fin n) ℝ ASDAdjoint.AdjointModel :=
    stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let coord (i : Fin n) : ASDAdjoint.AdjointModel →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp bas.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let rank (i : Fin n) : ASDAdjoint.AdjointModel →L[ℝ]
      (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) :=
    (ContinuousLinearMap.smulRightL ℝ ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel) (coord i)
  have hcol (i : Fin n) : ContMDiffOn (𝓡 4)
      𝓘(ℝ, ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
      (fun q => rank i (transition E a b q (bas i))) (domain E a ∩ domain E b) := by
    exact (rank i).contMDiff.comp_contMDiffOn (transition_column_smooth E a b (bas i))
  have hsum (s : Finset (Fin n)) : ContMDiffOn (𝓡 4)
      𝓘(ℝ, ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
      (fun q => ∑ i ∈ s, rank i (transition E a b q (bas i)))
      (domain E a ∩ domain E b) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contMDiffOn_const : ContMDiffOn (𝓡 4)
        𝓘(ℝ, ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
        (fun _ : ASDGeometry.Complement G =>
          (0 : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)) (domain E a ∩ domain E b))
    | @insert i s hi ih =>
        apply ((hcol i).add ih).congr
        intro q hq
        change (∑ j ∈ insert i s, rank j (transition E a b q (bas j))) =
          rank i (transition E a b q (bas i)) +
            ∑ j ∈ s, rank j (transition E a b q (bas j))
        exact Finset.sum_insert hi
  have heq (q : ASDGeometry.Complement G) : transition E a b q =
      ∑ i, rank i (transition E a b q (bas i)) := by
    apply ContinuousLinearMap.ext
    intro z
    have hz := (bas.sum_repr z).symm
    have hm := congrArg (transition E a b q) hz
    simpa [rank, coord, map_sum, map_smul] using hm
  apply (hsum Finset.univ).congr
  intro q hq
  exact heq q

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:TRANSITION_OPERATOR_DRAFT:NOT_PASS"; err.flush


/-- Finite two-column reconstruction for the original complex rank-two model. -/
private theorem rankTwo_operator_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (L : Completion.Ambient d → ASDAdjoint.EndModel)
      (U : Set (Completion.Ambient d)),
      (∀ i : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun q => L q (EuclideanSpace.basisFun (Fin 2) ℂ i)) U) →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞ L U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L U hcol
  let basis : Fin 2 → SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ
  let coord (i : Fin 2) : SU2Model →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
  let rank (i : Fin 2) : SU2Model →L[ℝ] ASDAdjoint.EndModel :=
    ((ContinuousLinearMap.smulRightL ℂ SU2Model SU2Model) (coord i)).restrictScalars ℝ
  have hrank (i : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (fun q => rank i (L q (basis i))) U := by
    exact (rank i).contMDiff.comp_contMDiffOn (hcol i)
  have heq (q : Completion.Ambient d) : L q =
      rank 0 (L q (basis 0)) + rank 1 (L q (basis 1)) := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : z = z 0 • basis 0 + z 1 • basis 1 := by
      simpa only [basis, EuclideanSpace.basisFun_repr, Fin.sum_univ_two] using
        ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr z).symm
    have hm := congrArg (L q) hz
    simpa [rank, coord, map_add, map_smul] using hm
  apply ((hrank 0).add (hrank 1)).congr
  intro q hq
  exact heq q

/-- The actual B57 frame in the original ambient bundle chart. -/
private def frameChartForward (a c : Completion.Ambient d) (q : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.EndModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    (HermitianLocalUnitaryFrame.localUnitaryFrame E a q).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((trivializationAt SU2Model E.AmbientFiber c).symmL ℂ q)

/-- The actual inverse B57 frame read in that same original chart. -/
private def frameChartInverse (a c : Completion.Ambient d) (q : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.EndModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    ((trivializationAt SU2Model E.AmbientFiber c).continuousLinearMapAt ℂ q).comp
      (HermitianLocalUnitaryFrame.localUnitaryFrame E a q).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def frameChartDomain (a c : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Set (Completion.Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    HermitianLocalUnitaryFrame.frameDomain E a ∩
      (trivializationAt SU2Model E.AmbientFiber c).baseSet

private theorem frameChartDomain_open (a c : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    IsOpen (frameChartDomain E a c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a).1.inter
      (trivializationAt SU2Model E.AmbientFiber c).open_baseSet

private theorem frameChartDomain_mem (a : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    a ∈ frameChartDomain E a a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    ⟨(HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a).2.1,
      mem_baseSet_trivializationAt SU2Model E.AmbientFiber a⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:HOM_COORDINATES_DRAFT:NOT_PASS"; err.flush


private theorem frameChartForward_smooth (a c : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (frameChartForward E a c) (frameChartDomain E a c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let e := trivializationAt SU2Model E.AmbientFiber c
  let U := frameChartDomain E a c
  apply rankTwo_operator_smooth (G := G)
  intro i
  let z := EuclideanSpace.basisFun (Fin 2) ℂ i
  have hp : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q : Completion.Ambient d => (q, z)) U :=
    contMDiffOn_id.prodMk contMDiffOn_const
  have hm : MapsTo (fun q : Completion.Ambient d => (q, z)) U e.target := by
    intro q hq
    exact e.mem_target.mpr hq.2
  have hinv := (e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).comp hp hm
  have hm' : MapsTo (fun q : Completion.Ambient d => e.toOpenPartialHomeomorph.symm (q, z)) U
      ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        HermitianLocalUnitaryFrame.frameDomain E a) := by
    intro q hq
    change (e.toOpenPartialHomeomorph.symm (q, z)).proj ∈
      HermitianLocalUnitaryFrame.frameDomain E a
    rw [e.proj_symm_apply (e.mem_target.mpr hq.2)]
    exact hq.1
  have hfor := ((HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a).2.2.1).comp hinv hm'
  have hs := contMDiff_snd.contMDiffOn.comp hfor (Set.subset_preimage_univ)
  apply hs.congr
  intro q hq
  have hs : e.toOpenPartialHomeomorph.symm (q, z) =
      (⟨q, e.symmL ℂ q z⟩ : TotalSpace SU2Model E.AmbientFiber) := by
    rw [e.symmL_apply hq.2]
    exact (e.mk_symm hq.2 z).symm
  change (HermitianLocalUnitaryFrame.localUnitaryFrame E a q) (e.symmL ℂ q z) =
    (HermitianLocalUnitaryFrame.localUnitaryFrame E a
      (e.toOpenPartialHomeomorph.symm (q,z)).proj)
      (e.toOpenPartialHomeomorph.symm (q,z)).snd
  rw [hs]

private theorem frameChartInverse_smooth (a c : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (frameChartInverse E a c) (frameChartDomain E a c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let e := trivializationAt SU2Model E.AmbientFiber c
  let U := frameChartDomain E a c
  apply rankTwo_operator_smooth (G := G)
  intro i
  let z := EuclideanSpace.basisFun (Fin 2) ℂ i
  have hp : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q : Completion.Ambient d => (q, z)) U :=
    contMDiffOn_id.prodMk contMDiffOn_const
  have hm : MapsTo (fun q : Completion.Ambient d => (q, z)) U
      (HermitianLocalUnitaryFrame.frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
    intro q hq
    exact ⟨hq.1, Set.mem_univ _⟩
  have hinv := ((HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a).2.2.2).comp hp hm
  have hm' : MapsTo (fun q : Completion.Ambient d =>
      (⟨q, (HermitianLocalUnitaryFrame.localUnitaryFrame E a q).symm z⟩ :
        TotalSpace SU2Model E.AmbientFiber)) U e.source := by
    intro q hq
    exact e.mem_source.mpr hq.2
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞)).comp hinv hm'
  have hs := contMDiff_snd.contMDiffOn.comp he (Set.subset_preimage_univ)
  apply hs.congr
  intro q hq
  simp only [Function.comp_def, frameChartInverse, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact e.continuousLinearMapAt_apply_of_mem ℂ hq.2 _

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:HOM_FRAME_SMOOTH_DRAFT:NOT_PASS"; err.flush


/-- Actual overlap of the chosen unitary frame with a canonical original
restricted E chart.  The second center is allowed to vary with the point. -/
private def localOverlap (a c : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    domain E a ∩ (trivializationAt SU2Model E.Fiber c).baseSet

private theorem localOverlap_open (a c : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    IsOpen (localOverlap E a c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    (domain_open E a).inter (trivializationAt SU2Model E.Fiber c).open_baseSet

private theorem localOverlap_self (a q : ASDGeometry.Complement G) (hq : q ∈ domain E a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    q ∈ localOverlap E a q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    ⟨hq, mem_baseSet_trivializationAt SU2Model E.Fiber q⟩

private def restrictedFrameForward (a c q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.EndModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    (frame E a q).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((trivializationAt SU2Model E.Fiber c).symmL ℂ q)

private def restrictedFrameInverse (a c q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.EndModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    ((trivializationAt SU2Model E.Fiber c).continuousLinearMapAt ℂ q).comp
      (frame E a q).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem restrictedFrameForward_eq (a c q : ASDGeometry.Complement G)
    (hq : q ∈ localOverlap E a c) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    restrictedFrameForward E a c q = frameChartForward E a.val c.val q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  ext z
  simp only [restrictedFrameForward, frameChartForward, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, frame]
  rw [(trivializationAt SU2Model E.Fiber c).symmL_apply hq.2]
  have hc : q.val ∈ (trivializationAt SU2Model E.AmbientFiber c.val).baseSet := hq.2
  rw [(trivializationAt SU2Model E.AmbientFiber c.val).symmL_apply hc]
  simp [Trivialization.symm, Pretrivialization.symm, Trivialization.toPretrivialization,
    Trivialization.pullback, FramedLine.complementInclusion, hq.2, hc] <;> rfl

private theorem restrictedFrameInverse_eq (a c q : ASDGeometry.Complement G)
    (hq : q ∈ localOverlap E a c) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    restrictedFrameInverse E a c q = frameChartInverse E a.val c.val q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  ext z
  simp only [restrictedFrameInverse, frameChartInverse, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, frame]
  rw [(trivializationAt SU2Model E.Fiber c).continuousLinearMapAt_apply_of_mem ℂ hq.2]
  have hc : q.val ∈ (trivializationAt SU2Model E.AmbientFiber c.val).baseSet := hq.2
  rw [(trivializationAt SU2Model E.AmbientFiber c.val).continuousLinearMapAt_apply_of_mem ℂ hc]
  rfl

private theorem restrictedFrameForward_smooth (a c : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (restrictedFrameForward E a c) (localOverlap E a c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : G.complementOpen → Completion.Ambient d) := contMDiff_subtype_val
  have hm : MapsTo (Subtype.val : G.complementOpen → Completion.Ambient d)
      (localOverlap E a c) (frameChartDomain E a.val c.val) := by
    intro q hq
    exact ⟨hq.1, hq.2⟩
  have h := (frameChartForward_smooth E a.val c.val).comp hv.contMDiffOn hm
  exact h.congr (fun q hq => restrictedFrameForward_eq E a c q hq)

private theorem restrictedFrameInverse_smooth (a c : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDAdjoint.EndModel) ∞
      (restrictedFrameInverse E a c) (localOverlap E a c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : G.complementOpen → Completion.Ambient d) := contMDiff_subtype_val
  have hm : MapsTo (Subtype.val : G.complementOpen → Completion.Ambient d)
      (localOverlap E a c) (frameChartDomain E a.val c.val) := by
    intro q hq
    exact ⟨hq.1, hq.2⟩
  have h := (frameChartInverse_smooth E a.val c.val).comp hv.contMDiffOn hm
  exact h.congr (fun q hq => restrictedFrameInverse_eq E a c q hq)

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:RESTRICTED_HOM_FRAME_DRAFT:NOT_PASS"; err.flush


/-- Read an original complex endomorphism in the actual canonical Hom chart. -/
private def homCoordinate (c q : ASDGeometry.Complement G) (T : ASDAdjoint.EndFiber E q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.EndModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    (trivializationAt ASDAdjoint.EndModel (ASDAdjoint.EndFiber E) c ⟨q, T⟩).2

private theorem homCoordinate_formula (c q : ASDGeometry.Complement G)
    (T : ASDAdjoint.EndFiber E q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    homCoordinate E c q T =
      ((trivializationAt SU2Model E.Fiber c).continuousLinearMapAt ℂ q).comp
        (T.comp ((trivializationAt SU2Model E.Fiber c).symmL ℂ q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  rw [homCoordinate, hom_trivializationAt]
  rfl

/-- On the actual overlap, the B38 adjoint coordinate has the exact original
Hom chart expression F(q) ∘ L(q) ∘ F(q)⁻¹. -/
private theorem coordinate_hom_formula (a c q : ASDGeometry.Complement G)
    (hq : q ∈ localOverlap E a c) (T : ASDAdjoint.Fiber E q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDAdjoint.AdjointFiber.endInclusion SU2Model (coordinate E a q T) =
      complexCompReal (complexCompReal (restrictedFrameForward E a c q)
        (homCoordinate E c q (ASDAdjoint.AdjointFiber.toEnd _ T)))
        (restrictedFrameInverse E a c q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (coordinate E a q T) = _
  rw [coordinate_end, homCoordinate_formula]
  apply ContinuousLinearMap.ext
  intro z
  simp only [complexCompReal_apply, restrictedFrameForward, restrictedFrameInverse,
    ASDAdjoint.conjugateInFrame, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [(trivializationAt SU2Model E.Fiber c).symmL_continuousLinearMapAt hq.2,
    (trivializationAt SU2Model E.Fiber c).symmL_continuousLinearMapAt hq.2]

/-- Conversely the original Hom chart of the inverse adjoint coordinate is
F(q)⁻¹ ∘ z ∘ F(q), in the same fixed operator carrier. -/
private theorem coordinate_inverse_hom_formula (a c q : ASDGeometry.Complement G)
    (hq : q ∈ localOverlap E a c) (z : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    homCoordinate E c q (ASDAdjoint.AdjointFiber.toEnd _ ((coordinate E a q).symm z)) =
      complexCompReal (complexCompReal (restrictedFrameInverse E a c q)
        (ASDAdjoint.AdjointFiber.endInclusion SU2Model z))
        (restrictedFrameForward E a c q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  rw [homCoordinate_formula, coordinate_inverse_end]
  apply ContinuousLinearMap.ext
  intro v
  simp [complexCompReal_apply, restrictedFrameForward, restrictedFrameInverse,
    ASDAdjoint.AdjointFiber.endInclusion, ASDAdjoint.AdjointFiber.toEnd,
    ASDAdjoint.FrobeniusEnd.operatorEquiv, ASDAdjoint.FrobeniusEnd.operatorLinearEquiv,
    ContinuousLinearMap.comp_apply,
    (trivializationAt SU2Model E.Fiber c).symmL_continuousLinearMapAt hq.2,
    (trivializationAt SU2Model E.Fiber c).continuousLinearMapAt_symmL hq.2] <;> rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:HOM_FORMULAS_DRAFT:NOT_PASS"; err.flush


private theorem originalProjection_continuous :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Continuous (π ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact (FiberBundle.continuous_proj ASDAdjoint.EndModel (ASDAdjoint.EndFiber E)).comp
    (totalEndInclusion_inducing E).continuous

/-- Forward adjoint coordinates are continuous on the original induced Hom
 topology. The proof uses the old Hom chart at the point and the actual B57
 forward/inverse frame operators on its overlap. -/
private theorem pretrivialization_forward_continuousOn (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContinuousOn (pretrivialization E a) (pretrivialization E a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro p hp
  let q := p.proj
  let c := q
  let h := trivializationAt ASDAdjoint.EndModel (ASDAdjoint.EndFiber E) c
  have hq : q ∈ localOverlap E a c := localOverlap_self E a q hp
  have hU := (localOverlap_open E a c).mem_nhds hq
  have hproj : ContinuousAt (π ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) p :=
    (originalProjection_continuous E).continuousAt
  have hF := ((restrictedFrameForward_smooth E a c).continuousOn.continuousAt hU).comp hproj
  have hG := ((restrictedFrameInverse_smooth E a c).continuousOn.continuousAt hU).comp hproj
  have hpH : totalEndInclusion E p ∈ h.source := by
    rw [h.source_eq, hom_trivializationAt_baseSet]
    exact ⟨hq.2, hq.2⟩
  have hH : ContinuousAt (fun x => (h (totalEndInclusion E x)).2) p :=
    ((continuous_snd.continuousAt.comp
      (h.continuousOn.continuousAt (h.open_source.mem_nhds hpH))).comp
        (totalEndInclusion_inducing E).continuous.continuousAt)
  have h1 := (complexCompReal.continuous.continuousAt.comp hF).clm_apply hH
  have h2 := (complexCompReal.continuous.continuousAt.comp h1).clm_apply hG
  have hr := recoverAdjoint.continuous.continuousAt.comp h2
  have heq : (fun x : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) =>
      recoverAdjoint (complexCompReal
        (complexCompReal (restrictedFrameForward E a c x.proj)
          ((h (totalEndInclusion E x)).2)) (restrictedFrameInverse E a c x.proj)))
      =ᶠ[𝓝 p] (fun x => coordinate E a x.proj x.snd) := by
    filter_upwards [hproj.tendsto hU] with x hx
    have hh := coordinate_hom_formula E a c x.proj hx x.snd
    change ASDAdjoint.AdjointFiber.endInclusion SU2Model (coordinate E a x.proj x.snd) = _ at hh
    change recoverAdjoint (complexCompReal
      (complexCompReal (restrictedFrameForward E a c x.proj)
        (homCoordinate E c x.proj (ASDAdjoint.AdjointFiber.toEnd _ x.snd)))
        (restrictedFrameInverse E a c x.proj)) = _
    rw [← hh, recoverAdjoint_endInclusion]
  have hc := hr.congr heq
  exact (hproj.prodMk hc).continuousWithinAt

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:OLD_TO_CHART_DRAFT:NOT_PASS"; err.flush


/-- The inverse coordinate is continuous into the fixed induced topology;
its image in the original Hom bundle is computed in the actual old chart. -/
private theorem pretrivialization_inverse_continuousOn (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContinuousOn (pretrivialization E a).toPartialEquiv.symm (pretrivialization E a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  apply (totalEndInclusion_inducing E).continuousOn_iff.mpr
  intro p hp
  let q := p.1
  let c := q
  let h := trivializationAt ASDAdjoint.EndModel (ASDAdjoint.EndFiber E) c
  have hq : q ∈ localOverlap E a c := localOverlap_self E a q hp.1
  have hU := (localOverlap_open E a c).mem_nhds hq
  have hproj : ContinuousAt (Prod.fst : ASDGeometry.Complement G × ASDAdjoint.AdjointModel →
      ASDGeometry.Complement G) p := continuous_fst.continuousAt
  have hF := ((restrictedFrameForward_smooth E a c).continuousOn.continuousAt hU).comp hproj
  have hG := ((restrictedFrameInverse_smooth E a c).continuousOn.continuousAt hU).comp hproj
  have hz : ContinuousAt (fun x : ASDGeometry.Complement G × ASDAdjoint.AdjointModel =>
      ASDAdjoint.AdjointFiber.endInclusion SU2Model x.2) p :=
    (ASDAdjoint.AdjointFiber.endInclusion SU2Model).continuous.continuousAt.comp
      continuous_snd.continuousAt
  have h1 := (complexCompReal.continuous.continuousAt.comp hG).clm_apply hz
  have h2 := (complexCompReal.continuous.continuousAt.comp h1).clm_apply hF
  have hpair := hproj.prodMk h2
  have ht : (q, complexCompReal (complexCompReal (restrictedFrameInverse E a c q)
      (ASDAdjoint.AdjointFiber.endInclusion SU2Model p.2))
      (restrictedFrameForward E a c q)) ∈ h.target := by
    rw [h.target_eq, hom_trivializationAt_baseSet]
    exact ⟨⟨hq.2, hq.2⟩, Set.mem_univ _⟩
  have hc : ContinuousAt (fun x : ASDGeometry.Complement G × ASDAdjoint.AdjointModel =>
      h.toOpenPartialHomeomorph.symm (x.1,
        complexCompReal (complexCompReal (restrictedFrameInverse E a c x.1)
          (ASDAdjoint.AdjointFiber.endInclusion SU2Model x.2))
          (restrictedFrameForward E a c x.1))) p := by
    apply (h.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (h.open_target.mem_nhds ht)).comp_of_eq hpair
    rfl
  have heq : (fun x : ASDGeometry.Complement G × ASDAdjoint.AdjointModel =>
      h.toOpenPartialHomeomorph.symm (x.1,
        complexCompReal (complexCompReal (restrictedFrameInverse E a c x.1)
          (ASDAdjoint.AdjointFiber.endInclusion SU2Model x.2))
          (restrictedFrameForward E a c x.1)))
      =ᶠ[𝓝 p] (totalEndInclusion E ∘ (pretrivialization E a).toPartialEquiv.symm) := by
    filter_upwards [hproj.tendsto hU] with x hx
    have hs : totalEndInclusion E ((pretrivialization E a).toPartialEquiv.symm x) ∈ h.source := by
      rw [h.source_eq, hom_trivializationAt_baseSet]
      exact ⟨hx.2, hx.2⟩
    have hleft := h.toOpenPartialHomeomorph.left_inv hs
    have hright : h (totalEndInclusion E ((pretrivialization E a).toPartialEquiv.symm x)) =
        (x.1, complexCompReal (complexCompReal (restrictedFrameInverse E a c x.1)
          (ASDAdjoint.AdjointFiber.endInclusion SU2Model x.2))
          (restrictedFrameForward E a c x.1)) := by
      apply Prod.ext
      · exact h.coe_fst hs
      · exact coordinate_inverse_hom_formula E a c x.1 hx x.2
    rw [← hright]
    exact hleft
  exact (hc.congr heq).continuousWithinAt

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:CHART_TO_OLD_DRAFT:NOT_PASS"; err.flush


/-- Promote the actual conjugation partial equivalence directly on the old
induced topology; no generated total-space topology is introduced. -/
private def chart (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    Trivialization ASDAdjoint.AdjointModel (π ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact {
    toPartialEquiv := (pretrivialization E a).toPartialEquiv
    open_source := (domain_open E a).preimage (originalProjection_continuous E)
    open_target := (domain_open E a).prod isOpen_univ
    continuousOn_toFun := pretrivialization_forward_continuousOn E a
    continuousOn_invFun := pretrivialization_inverse_continuousOn E a
    baseSet := domain E a
    open_baseSet := domain_open E a
    source_eq := rfl
    target_eq := rfl
    proj_toFun := by intros; rfl
  }

private instance chart_linear (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    (chart E a).IsLinear ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact {
    linear q hq := (coordinate E a q).toLinearEquiv.toLinearMap.isLinear
  }

private def originalFiberBundle :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact {
    totalSpaceMk_isInducing' := fiberMk_inducing E
    trivializationAtlas' := Set.range (chart E)
    trivializationAt' := chart E
    mem_baseSet_trivializationAt' := mem_domain E
    trivialization_mem_atlas' := fun q => ⟨q, rfl⟩
  }

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:DIRECT_FIBER_BUNDLE_DRAFT:NOT_PASS"; err.flush


private theorem chart_coordChange_eq (a b q : ASDGeometry.Complement G)
    (hq : q ∈ domain E a ∩ domain E b) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ((chart E a).coordChangeL ℝ (chart E b) q :
      ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) = transition E a b q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  apply ContinuousLinearMap.ext
  intro z
  change (chart E a).coordChangeL ℝ (chart E b) q z = _
  rw [Trivialization.coordChangeL_apply' (chart E a) (chart E b) hq]
  rfl

private def originalVectorBundle :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := originalFiberBundle E
    VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := originalFiberBundle E
  exact {
    trivialization_linear' := by
      intro e he
      have hm : e ∈ Set.range (chart E) := he.out
      rcases hm with ⟨a, rfl⟩
      exact chart_linear E a
    continuousOn_coordChange' := by
      intro e e' he he'
      have hm : e ∈ Set.range (chart E) := he.out
      have hm' : e' ∈ Set.range (chart E) := he'.out
      rcases hm with ⟨a, rfl⟩
      rcases hm' with ⟨b, rfl⟩
      apply (transition_smooth E a b).continuousOn.congr
      intro q hq
      exact chart_coordChange_eq E a b q hq
  }

private def originalSmoothBundle :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := originalFiberBundle E
    letI := originalVectorBundle E
    ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberBundle E
  letI := originalVectorBundle E
  constructor
  rintro e e' ⟨he⟩ ⟨he'⟩
  change e ∈ Set.range (chart E) at he
  change e' ∈ Set.range (chart E) at he'
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, rfl⟩
  apply (transition_smooth E a b).congr
  intro q hq
  exact chart_coordChange_eq E a b q hq

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:DIRECT_SMOOTH_BUNDLE_DRAFT:NOT_PASS"; err.flush


/-- The canonical original E bundle remains smooth when restricted to the
actual open complement. -/
private def restrictedESmooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : C^∞⟮𝓡 4, ASDGeometry.Complement G; 𝓡 4, Completion.Ambient d⟯ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

private def realTotalInclusion :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) →
    TotalSpace (SU2Model →L[ℝ] SU2Model) (fun q => E.Fiber q →L[ℝ] E.Fiber q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    fun p => ⟨p.proj, (ASDAdjoint.AdjointFiber.toEnd _ p.snd).restrictScalars ℝ⟩

private def localRealInclusion (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ASDGeometry.Complement G × ASDAdjoint.AdjointModel →
      TotalSpace (SU2Model →L[ℝ] SU2Model) (fun q => E.Fiber q →L[ℝ] E.Fiber q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    fun p => realTotalInclusion E ((pretrivialization E a).toPartialEquiv.symm p)

private def realHomCoordinate (c q : ASDGeometry.Complement G)
    (T : E.Fiber q →L[ℝ] E.Fiber q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    SU2Model →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact
    (trivializationAt (SU2Model →L[ℝ] SU2Model)
      (fun q => E.Fiber q →L[ℝ] E.Fiber q) c ⟨q, T⟩).2

private theorem realHomCoordinate_restrict (c q : ASDGeometry.Complement G)
    (hq : q ∈ (trivializationAt SU2Model E.Fiber c).baseSet)
    (T : ASDAdjoint.EndFiber E q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    realHomCoordinate E c q (T.restrictScalars ℝ) = (homCoordinate E c q T).restrictScalars ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  rw [realHomCoordinate, homCoordinate_formula, hom_trivializationAt]
  apply ContinuousLinearMap.ext
  intro z
  change (trivializationAt SU2Model E.Fiber c).continuousLinearMapAt ℝ q
      ((T.restrictScalars ℝ) ((trivializationAt SU2Model E.Fiber c).symmL ℝ q z)) =
    (trivializationAt SU2Model E.Fiber c).continuousLinearMapAt ℂ q
      (T ((trivializationAt SU2Model E.Fiber c).symmL ℂ q z))
  rw [(trivializationAt SU2Model E.Fiber c).continuousLinearMapAt_apply_of_mem ℝ hq,
    (trivializationAt SU2Model E.Fiber c).continuousLinearMapAt_apply_of_mem ℂ hq,
    (trivializationAt SU2Model E.Fiber c).symmL_apply hq,
    (trivializationAt SU2Model E.Fiber c).symmL_apply hq] <;> rfl

private theorem localRealInclusion_coordinate (a c q : ASDGeometry.Complement G)
    (hq : q ∈ localOverlap E a c) (z : ASDAdjoint.AdjointModel) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    realHomCoordinate E c q (localRealInclusion E a (q,z)).snd =
      (complexCompReal (complexCompReal (restrictedFrameInverse E a c q)
        (ASDAdjoint.AdjointFiber.endInclusion SU2Model z))
        (restrictedFrameForward E a c q)).restrictScalars ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  change realHomCoordinate E c q
    ((ASDAdjoint.AdjointFiber.toEnd _ ((coordinate E a q).symm z)).restrictScalars ℝ) = _
  rw [realHomCoordinate_restrict E c q hq.2]
  exact congrArg (fun T : ASDAdjoint.EndModel => T.restrictScalars ℝ)
    (coordinate_inverse_hom_formula E a c q hq z)

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:REAL_HOM_FORMULA_DRAFT:NOT_PASS"; err.flush


private theorem localRealInclusion_smooth (a c : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞
      (localRealInclusion E a) (localOverlap E a c ×ˢ Set.univ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := restrictedESmooth E
  let U := localOverlap E a c ×ˢ (Set.univ : Set ASDAdjoint.AdjointModel)
  let h := trivializationAt (SU2Model →L[ℝ] SU2Model)
    (fun q => E.Fiber q →L[ℝ] E.Fiber q) c
  have hm : MapsTo (localRealInclusion E a) U h.source := by
    intro p hp
    rw [h.source_eq, hom_trivializationAt_baseSet]
    exact ⟨hp.1.2, hp.1.2⟩
  apply (h.contMDiffOn_iff hm).mpr
  constructor
  · exact contMDiffOn_fst
  · have hf : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        𝓘(ℝ, ASDAdjoint.EndModel) ∞ (fun p => restrictedFrameForward E a c p.1) U := by
      apply (restrictedFrameForward_smooth E a c).comp contMDiffOn_fst
      intro p hp
      exact hp.1
    have hg : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        𝓘(ℝ, ASDAdjoint.EndModel) ∞ (fun p => restrictedFrameInverse E a c p.1) U := by
      apply (restrictedFrameInverse_smooth E a c).comp contMDiffOn_fst
      intro p hp
      exact hp.1
    have hz : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        𝓘(ℝ, ASDAdjoint.EndModel) ∞
        (fun p => ASDAdjoint.AdjointFiber.endInclusion SU2Model p.2) U :=
      (ASDAdjoint.AdjointFiber.endInclusion SU2Model).contMDiff.comp_contMDiffOn contMDiffOn_snd
    have h1 := (complexCompReal.contMDiff.comp_contMDiffOn hg).clm_apply hz
    have h2 := (complexCompReal.contMDiff.comp_contMDiffOn h1).clm_apply hf
    let R : ASDAdjoint.EndModel →L[ℝ] (SU2Model →L[ℝ] SU2Model) :=
      ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ
    have hr := R.contMDiff.comp_contMDiffOn h2
    apply hr.congr
    intro p hp
    exact localRealInclusion_coordinate E a c p.1 hp.1 p.2

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:REAL_HOM_LOCAL_SMOOTH_DRAFT:NOT_PASS"; err.flush


private theorem realTotalInclusion_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := originalFiberBundle E
    letI := originalVectorBundle E
    letI := originalSmoothBundle E
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞ (realTotalInclusion E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := originalFiberBundle E
  letI := originalVectorBundle E
  letI := originalSmoothBundle E
  letI := restrictedESmooth E
  intro p
  let a := p.proj
  let e := chart E a
  letI : MemTrivializationAtlas e := ⟨⟨a, rfl⟩⟩
  have hp : p ∈ e.source := by
    rw [e.source_eq]
    exact mem_domain E a
  have hq : a ∈ localOverlap E a a := localOverlap_self E a a (mem_domain E a)
  have htarget : e p ∈ localOverlap E a a ×ˢ (Set.univ : Set ASDAdjoint.AdjointModel) := by
    have hf : (e p).1 = a := e.coe_fst hp
    exact ⟨by rw [hf]; exact hq, Set.mem_univ _⟩
  have hU : IsOpen (localOverlap E a a ×ˢ (Set.univ : Set ASDAdjoint.AdjointModel)) :=
    (localOverlap_open E a a).prod isOpen_univ
  have hl := (localRealInclusion_smooth E a a).contMDiffAt (hU.mem_nhds htarget)
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞)).contMDiffAt (e.open_source.mem_nhds hp)
  have hc := ContMDiffAt.comp p hl he
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  change realTotalInclusion E x = realTotalInclusion E
    ((pretrivialization E a).toPartialEquiv.symm ((pretrivialization E a) x))
  exact (congrArg (realTotalInclusion E)
    ((pretrivialization E a).toPartialEquiv.left_inv hx)).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:REAL_HOM_GLOBAL_SMOOTH_DRAFT:NOT_PASS"; err.flush


/-- Original geometry, constructed on the fixed adjoint total topology. -/
theorem geometryGoal : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), ASDAdjoint.GeometryGoal E := by
  intro K d G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := originalFiberBundle E
  letI := originalVectorBundle E
  letI := originalSmoothBundle E
  refine ⟨{
    fiberBundle := originalFiberBundle E
    vectorBundle := originalVectorBundle E
    smoothBundle := originalSmoothBundle E
    inclusion_smooth := realTotalInclusion_smooth E
    unitaryFrame := fun a q hq => frame E a q
    frame_conjugation := ?_ }⟩
  intro a q hq T
  change ASDAdjoint.AdjointFiber.toEnd SU2Model
    ((chart E a).continuousLinearEquivAt ℝ q hq T) =
      ASDAdjoint.conjugateInFrame E q (frame E a q) T
  exact coordinate_end E a q T

/-- Genuine chosen value of the proved original geometry proposition. -/
noncomputable def geometry : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), ASDAdjoint.Geometry E :=
  fun E => Classical.choice (geometryGoal E)

theorem geometry_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), geometry E = Classical.choice (geometryGoal E) := by
  intro K d G E
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:ENDPOINT_DRAFT:NOT_PASS"; err.flush

end Frame

-- Draft only: all declarations require actual registered Native/kernel and full audit.
run_cmd do let err ← IO.getStderr; err.putStrLn "B60_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction
