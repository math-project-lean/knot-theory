import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open Set Function Bundle Manifold Module InnerProductSpace
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.HermitianFrameTransition
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
universe u

run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:BEGIN:NOT_PASS"; err.flush

noncomputable def frameTransition : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b : Completion.Ambient d), Completion.Ambient d → (SU2Model ≃ₗᵢ[ℂ] SU2Model) := by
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
  try dsimp only
  intro a b q
  exact (HermitianLocalUnitaryFrame.localUnitaryFrame E a q).symm.trans
    (HermitianLocalUnitaryFrame.localUnitaryFrame E b q)

noncomputable def frameTransitionOperator : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b : Completion.Ambient d), Completion.Ambient d → (SU2Model →L[ℂ] SU2Model) := by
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
  try dsimp only
  intro a b q
  exact (frameTransition E a b q).toContinuousLinearEquiv.toContinuousLinearMap

theorem frameTransition_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b : Completion.Ambient d), frameTransition E a b = (fun q => (HermitianLocalUnitaryFrame.localUnitaryFrame E a q).symm.trans (HermitianLocalUnitaryFrame.localUnitaryFrame E b q)) := by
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
  try dsimp only
  intro a b
  rfl
run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:FRAMETRANSITION_FULL_VALUE:NOT_PASS"; err.flush

theorem frameTransitionOperator_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b : Completion.Ambient d), frameTransitionOperator E a b = (fun q => (frameTransition E a b q).toContinuousLinearEquiv.toContinuousLinearMap) := by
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
  try dsimp only
  intro a b
  rfl
run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:FRAMETRANSITIONOPERATOR_FULL_VALUE:NOT_PASS"; err.flush

theorem frameTransition_total_smooth : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b : Completion.Ambient d), ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p : Completion.Ambient d × SU2Model => (p.1, frameTransition E a b p.1 p.2)) ((HermitianLocalUnitaryFrame.frameDomain E a ∩ HermitianLocalUnitaryFrame.frameDomain E b) ×ˢ (Set.univ : Set SU2Model)) := by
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
  try dsimp only
  intro a b
  let U := HermitianLocalUnitaryFrame.frameDomain E a ∩ HermitianLocalUnitaryFrame.frameDomain E b
  have hinv := (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a).2.2.2
  have hfor := (HermitianLocalUnitaryFrame.localUnitaryFrame_spec E b).2.2.1
  have hmap : MapsTo
      (fun p : Completion.Ambient d × SU2Model =>
        (⟨p.1, (HermitianLocalUnitaryFrame.localUnitaryFrame E a p.1).symm p.2⟩ : TotalSpace SU2Model E.AmbientFiber))
      (U ×ˢ (Set.univ : Set SU2Model))
      ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        HermitianLocalUnitaryFrame.frameDomain E b) := by
    intro p hp
    exact hp.1.2
  have hi := hinv.mono (show U ×ˢ (Set.univ : Set SU2Model) ⊆
      HermitianLocalUnitaryFrame.frameDomain E a ×ˢ (Set.univ : Set SU2Model) by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩)
  have hc := hfor.comp hi hmap
  simpa only [Function.comp_def, frameTransition, LinearIsometryEquiv.trans_apply] using hc
run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:FRAMETRANSITION_TOTAL_SMOOTH:NOT_PASS"; err.flush

theorem frameTransitionOperator_smooth : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b : Completion.Ambient d), ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model →L[ℂ] SU2Model) ∞ (frameTransitionOperator E a b) (HermitianLocalUnitaryFrame.frameDomain E a ∩ HermitianLocalUnitaryFrame.frameDomain E b) := by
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
  try dsimp only
  intro a b
  let U := HermitianLocalUnitaryFrame.frameDomain E a ∩ HermitianLocalUnitaryFrame.frameDomain E b
  let basis : Fin 2 → SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ
  let col : Fin 2 → Completion.Ambient d → SU2Model :=
    fun i q => frameTransition E a b q (basis i)
  have hcol (i : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (col i) U := by
    have hins : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun q : Completion.Ambient d => (q, basis i)) U :=
      contMDiffOn_id.prodMk contMDiffOn_const
    have hm : MapsTo (fun q : Completion.Ambient d => (q, basis i)) U
        (U ×ˢ (Set.univ : Set SU2Model)) := by
      intro q hq
      exact ⟨hq, Set.mem_univ _⟩
    have hc := (frameTransition_total_smooth E a b).comp hins hm
    have hs := contMDiff_snd.contMDiffOn.comp hc (Set.subset_preimage_univ)
    simpa only [Function.comp_def, col] using hs
  let coord (i : Fin 2) : SU2Model →L[ℂ] ℂ :=
    PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
  let rank (i : Fin 2) : SU2Model →L[ℝ] (SU2Model →L[ℂ] SU2Model) :=
    ((ContinuousLinearMap.smulRightL ℂ SU2Model SU2Model) (coord i)).restrictScalars ℝ
  have hrank (i : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model →L[ℂ] SU2Model) ∞
      (fun q => rank i (col i q)) U := by
    simpa only [Function.comp_def] using (rank i).contMDiff.comp_contMDiffOn (hcol i)
  have hs := (hrank 0).add (hrank 1)
  have heq (q : Completion.Ambient d) : frameTransitionOperator E a b q =
      rank 0 (col 0 q) + rank 1 (col 1 q) := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : z = z 0 • basis 0 + z 1 • basis 1 := by
      simpa only [basis, EuclideanSpace.basisFun_repr, Fin.sum_univ_two] using
        ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr z).symm
    have hmap := congrArg (frameTransitionOperator E a b q) hz
    simpa [rank, coord, col, frameTransitionOperator, map_add, map_smul] using hmap
  apply hs.congr
  intro q hq
  exact heq q
run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:FRAMETRANSITIONOPERATOR_SMOOTH:NOT_PASS"; err.flush

theorem frameTransition_refl : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a q : Completion.Ambient d), frameTransition E a a q = LinearIsometryEquiv.refl ℂ SU2Model := by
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
  try dsimp only
  intro a q
  ext z
  simp [frameTransition]
run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:FRAMETRANSITION_REFL:NOT_PASS"; err.flush

theorem frameTransition_cocycle : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a b c q : Completion.Ambient d), (frameTransition E a b q).trans (frameTransition E b c q) = frameTransition E a c q := by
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
  try dsimp only
  intro a b c q
  ext z
  simp [frameTransition]
run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:FRAMETRANSITION_COCYCLE:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.HermitianFrameTransition

run_cmd do let err ← IO.getStderr; err.putStrLn "B59_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
