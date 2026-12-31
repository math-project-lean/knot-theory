import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates
import KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation
import KnotHolonomy.FullContracts20261013.ASDClosedGraph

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualFlatComplementComparison

universe u

theorem trivial_outer_frame_gives_the_actual_flat_complement_comparison :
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
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 := by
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
  obtain ⟨B, hB, hfield⟩ := OriginalTrivialOuterFrameGivesTheActualComplementSU2Connection.trivial_outer_frame_gives_the_actual_complement_su2_connection.{u} G
  refine ⟨B, hB, hfield, ?_⟩
  intro X Y σ hX hY hσ q
  have hder (τ : ∀ p, E.Fiber p) (v : TangentSpace (𝓡 4) q) :
      B.val.val τ q v = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co τ) q v) :=
    hB τ q v
  have hCo (Z : ASDConfiguration.VectorField (G := G)) :
      Co (fun p => B.val.val σ p (Z p)) =
        fun p => mvfderiv (𝓡 4) (Co σ) p (Z p) :=
    funext (hfield σ Z)
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co σ) q :=
    (hcoord.1 σ q).mp (hσ q)
  have hcomm := ModelFourLieBracketDifferentiation.mvfderiv_apply_mlieBracket
    (Co σ) X Y q hf (hX q) (hY q)
  change B.val.val (fun p => B.val.val σ p (Y p)) q (X q) -
      B.val.val (fun p => B.val.val σ p (X p)) q (Y q) -
      B.val.val σ q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) = 0
  rw [hder (fun p => B.val.val σ p (Y p)) (X q),
    hder (fun p => B.val.val σ p (X p)) (Y q),
    hder σ (_root_.VectorField.mlieBracket (𝓡 4) X Y q),
    hCo Y, hCo X, hcomm, map_sub, sub_self]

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
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 := trivial_outer_frame_gives_the_actual_flat_complement_comparison.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualFlatComplementComparison
