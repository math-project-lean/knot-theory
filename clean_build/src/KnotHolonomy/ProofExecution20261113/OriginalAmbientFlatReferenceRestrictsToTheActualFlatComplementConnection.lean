import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualFlatComplementComparison
import KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientFlatReferenceRestrictsToTheActualFlatComplementConnection

universe u

theorem ambient_flat_reference_restricts_to_the_actual_flat_complement_connection :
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
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) := by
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
  obtain ⟨B, hB, hfield, hflat⟩ :=
    OriginalTrivialOuterFrameGivesTheActualFlatComplementComparison.trivial_outer_frame_gives_the_actual_flat_complement_comparison.{u} G
  refine ⟨B, hB, hfield, hflat, ?_⟩
  intro σ hσ q v
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let C := fun p => (E.outer (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hq : q.val ∈ E.outer.baseSet := by
    rw [(TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1]
    exact Set.mem_univ _
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) C (inc q) := by
    have hs := (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) hq).mp hσ.contMDiffAt
    exact hs.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) inc q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞) q).mdifferentiableAt (by simp)
  let w := mfderiv (𝓡 4) (𝓡 4) inc q v
  let a : E.AmbientFiber q.val :=
    TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val w
  have ha : E.outer.continuousLinearMapAt ℂ q.val a = mvfderiv (𝓡 4) C q.val w := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hq]
    exact (TrivialAmbientFramedReference.ambientFlatReference_spec.{u} G).2 σ q.val w
  refine (hB (fun p => σ p.val) q v).trans ?_
  have hchain : mvfderiv (𝓡 4) (C ∘ inc) q v =
      E.outer.continuousLinearMapAt ℂ q.val a :=
    (mvfderiv_comp_apply q hc hi v).trans ha.symm
  exact (congrArg (fun z => E.outer.symmL ℂ q.val z) hchain).trans
    (E.outer.symmL_continuousLinearMapAt hq a)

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
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) := ambient_flat_reference_restricts_to_the_actual_flat_complement_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAmbientFlatReferenceRestrictsToTheActualFlatComplementConnection
