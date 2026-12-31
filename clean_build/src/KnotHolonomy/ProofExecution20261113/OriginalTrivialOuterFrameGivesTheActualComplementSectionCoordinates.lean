import KnotHolonomy.ProofExecution20261113.TrivialFramedSU2Bundle
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates

universe u

theorem trivial_outer_frame_gives_the_actual_complement_section_coordinates :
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
    (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q ↔
      ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co σ) q) ∧
    (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q ↔
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (Co σ) q) ∧
    (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
      (E.outer (⟨q.val, E.outer.symmL ℂ q.val v⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = v) ∧
    (∀ (q : ASDGeometry.Complement G) (e : E.Fiber q),
      E.outer.symmL ℂ q.val (E.outer (⟨q.val, e⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = e) := by
  intro K d G
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := E.complexVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f
  have hbase (q : ASDGeometry.Complement G) : q.val ∈ E.outer.baseSet := by
    have h : E.outer.baseSet = Set.univ :=
      (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [h]
    exact Set.mem_univ _
  let ep := E.outer.pullback (FramedLine.complementInclusion G)
  let _ : MemTrivializationAtlas ep := ⟨⟨E.outer, inferInstance, rfl⟩⟩
  have hp (q : ASDGeometry.Complement G) : q ∈ ep.baseSet := hbase q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ q
    exact ep.contMDiffAt_section_iff (IB := 𝓡 4) (s := σ) (n := ∞) (hp q)
  · intro σ q
    exact ep.mdifferentiableAt_section_iff (IB := 𝓡 4) σ (hp q)
  · intro q v
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q)]
    exact E.outer.continuousLinearMapAt_symmL (hbase q) v
  · intro q e
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q)]
    exact E.outer.symmL_continuousLinearMapAt (hbase q) e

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
    (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q ↔
      ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co σ) q) ∧
    (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G),
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q ↔
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (Co σ) q) ∧
    (∀ (q : ASDGeometry.Complement G) (v : SU2Model),
      (E.outer (⟨q.val, E.outer.symmL ℂ q.val v⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = v) ∧
    (∀ (q : ASDGeometry.Complement G) (e : E.Fiber q),
      E.outer.symmL ℂ q.val (E.outer (⟨q.val, e⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = e) := trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates
