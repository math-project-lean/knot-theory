import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementComparisonConnection
import KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference
import KnotHolonomy.FullContracts20261013.ASDConfiguration

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

open private mvfderiv_complex_smul mvfderiv_model_inner modelDet mvfderiv_model_det
  from KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference

namespace KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSU2Connection

universe u

theorem trivial_outer_frame_gives_the_actual_complement_su2_connection :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    ∃ B : ASDConfiguration.SmoothSU2Connection E,
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) := by
  intro K d G
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let := G.ambientCharts
  let := G.ambientManifold
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.complexVectorBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.smoothVectorBundle
  let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
    (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  have hcoord := OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates.trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u} G
  obtain ⟨A, hA, hfield⟩ := OriginalTrivialOuterFrameGivesTheActualComplementComparisonConnection.trivial_outer_frame_gives_the_actual_complement_comparison_connection.{u} G
  have hder (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q) :
      A.val σ q v = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q v) :=
    hA σ q v
  have hinv (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) :
      E.outer.symmL ℂ q.val (Co σ q) = σ q := hcoord.2.2.2 q (σ q)
  have hdiff (σ : ∀ p, E.Fiber p) (hσ : ASDConfiguration.SmoothSection E σ)
      (q : ASDGeometry.Complement G) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (Co σ) q :=
    ((hcoord.1 σ q).mp (hσ q)).mdifferentiableAt (by simp)
  have hspec := TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G
  have hinner (q : ASDGeometry.Complement G) (v w : SU2Model) :
      E.Hermitian q (E.outer.symmL ℂ q.val v) (E.outer.symmL ℂ q.val w) =
        inner ℂ v w := hspec.2.2.2.1 q.val v w
  have hdet (q : ASDGeometry.Complement G) (v w : SU2Model) :
      E.Determinant q (E.outer.symmL ℂ q.val v) (E.outer.symmL ℂ q.val w) =
        modelDet v w := hspec.2.2.2.2 q.val v w
  refine ⟨⟨A, ?_, ?_, ?_⟩, hA, hfield⟩
  · intro f σ hf hσ q v
    have hprod : Co (fun p => f p • σ p) = fun p => f p • Co σ p := by
      funext p
      have hp : p.val ∈ E.outer.baseSet := by
        have hb : E.outer.baseSet = Set.univ := hspec.2.1
        rw [hb]
        exact Set.mem_univ _
      have hlin (τ : ∀ y, E.Fiber y) :
          Co τ p = E.outer.continuousLinearMapAt ℂ p.val (τ p) :=
        (Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hp (τ p)).symm
      exact (hlin (fun y => f y • σ y)).trans
        (((E.outer.continuousLinearMapAt ℂ p.val).map_smul (f p) (σ p)).trans
          (congrArg (fun z : SU2Model => f p • z) (hlin σ)).symm)
    have hf' := (hf q).mdifferentiableAt (by simp)
    rw [hder, hder, hprod, mvfderiv_complex_smul f (Co σ) q hf' (hdiff σ hσ q) v]
    rw [map_add, map_smul, map_smul, hinv]
  · intro σ τ hσ hτ q v
    have heq : (fun p => E.Hermitian p (σ p) (τ p)) =
        fun p => inner ℂ (Co σ p) (Co τ p) := by
      funext p
      exact (congrArg₂ (E.Hermitian p) (hinv σ p) (hinv τ p)).symm.trans
        (hinner p (Co σ p) (Co τ p))
    rw [heq, mvfderiv_model_inner (Co σ) (Co τ) q (hdiff σ hσ q) (hdiff τ hτ q) v]
    rw [hder, hder, ← hinv σ q, ← hinv τ q, hinner, hinner]
  · intro σ τ hσ hτ q v
    have heq : (fun p => E.Determinant p (σ p) (τ p)) =
        fun p => modelDet (Co σ p) (Co τ p) := by
      funext p
      exact (congrArg₂ (E.Determinant p) (hinv σ p) (hinv τ p)).symm.trans
        (hdet p (Co σ p) (Co τ p))
    rw [heq, mvfderiv_model_det (Co σ) (Co τ) q (hdiff σ hσ q) (hdiff τ hτ q) v]
    rw [hder, hder, ← hinv σ q, ← hinv τ q, hdet, hdet]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    ∃ B : ASDConfiguration.SmoothSU2Connection E,
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) := trivial_outer_frame_gives_the_actual_complement_su2_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSU2Connection
