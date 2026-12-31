import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Function Bundle Manifold Module InnerProductSpace
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors

universe u v w
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- Reuse the canonical topology of the fixed Euclidean model explicitly. -/
private def modelCanonicalTopology : TopologicalSpace SU2Model := inferInstance
private instance modelTopologyInstance : TopologicalSpace SU2Model := modelCanonicalTopology
private theorem modelTopologyInstance_value : modelTopologyInstance = modelCanonicalTopology := rfl

/-- The bundle's pointwise normed-group topology, collected as a Pi instance. -/
private instance fiberCanonicalTopology {B : Type v} {F : B → Type w}
    [h : ∀ q, NormedAddCommGroup (F q)] : ∀ q, TopologicalSpace (F q) :=
  fun q => (h q).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem fiberCanonicalTopology_apply {B : Type v} {F : B → Type w}
    [h : ∀ q, NormedAddCommGroup (F q)] (q : B) :
    fiberCanonicalTopology (F := F) q =
      (h q).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := rfl

/-- Ordinary real smoothness of the fixed complex operations. -/
local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

local instance : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_smul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ × SU2Model) ∞
        (@id (ℂ × SU2Model)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × SU2Model => p.1 • p.2) from contDiff_smul).contMDiff.comp h

local instance : ContMDiffConstSMul 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_const_smul c := (contDiff_const_smul (𝕜 := ℝ) (F := SU2Model) c).contMDiff

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := (contDiffAt_inv ℝ hx).contMDiffAt

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:BEGIN:NOT_PASS"; err.flush

/-- The actual squared fiber norm, pulled back by the actual inverse bundle chart.
The chart target records the exact domain where this expression is smooth. -/
private theorem chart_normSquare_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℝ) ∞
        (fun p => ‖(e.toOpenPartialHomeomorph.symm p).snd‖ ^ 2) e.target := by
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
  intro a
  let e := trivializationAt SU2Model E.AmbientFiber a
  have he := e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)
  simpa only [Function.comp_def] using E.bundle.normSquare_smooth.comp_contMDiffOn he

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:CHART_NORM_DRAFT:NOT_PASS"; err.flush

/-- Pullback along a smooth model-coordinate section, on the same chart base. -/
private theorem chart_normSquare_section_smooth :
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
    ∀ (a : Completion.Ambient d) (z : Completion.Ambient d → SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖(e.toOpenPartialHomeomorph.symm (q, z q)).snd‖ ^ 2) e.baseSet := by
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
  intro a z hz
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hz' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (q, z q)) e.baseSet := contMDiffOn_id.prodMk hz
  have hm : MapsTo (fun q => (q, z q)) e.baseSet e.target := by
    intro q hq
    exact e.mem_target.mpr hq
  simpa only [Function.comp_def] using (chart_normSquare_smooth E a).comp hz' hm

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:SECTION_NORM_DRAFT:NOT_PASS"; err.flush
/-- The same smooth squared norm expressed through the complex-linear inverse. -/
private theorem chart_symmL_normSquare_section_smooth :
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
    ∀ (a : Completion.Ambient d) (z : Completion.Ambient d → SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (z q)‖ ^ 2) e.baseSet := by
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
  intro a z hz
  let e := trivializationAt SU2Model E.AmbientFiber a
  apply (chart_normSquare_section_smooth E a z hz).congr
  intro q hq
  have hpair : (⟨q, e.symmL ℂ q (z q)⟩ : TotalSpace SU2Model E.AmbientFiber) =
      e.toOpenPartialHomeomorph.symm (q, z q) := by
    rw [e.symmL_apply hq]
    exact e.mk_symm hq (z q)
  exact congrArg (fun p : TotalSpace SU2Model E.AmbientFiber => ‖p.snd‖ ^ 2) hpair

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:SYMM_L_NORM_DRAFT:NOT_PASS"; err.flush
/-- Complex polarization after pulling the model coordinates into the actual fiber. -/
private theorem chart_inner_polarization :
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
    ∀ (a q : Completion.Ambient d) (z w : SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      inner ℂ (e.symmL ℂ q z) (e.symmL ℂ q w) =
        (((‖e.symmL ℂ q (z + w)‖ : ℂ) ^ 2 -
            (‖e.symmL ℂ q (z - w)‖ : ℂ) ^ 2) +
          ((‖e.symmL ℂ q (z - Complex.I • w)‖ : ℂ) ^ 2 -
            (‖e.symmL ℂ q (z + Complex.I • w)‖ : ℂ) ^ 2) * Complex.I) / 4 := by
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
  intro a q z w
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  simpa only [e, map_add, map_sub, map_smul, hI] using!
    (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (e.symmL ℂ q z) (e.symmL ℂ q w))

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:POLARIZATION_DRAFT:NOT_PASS"; err.flush
/-- A complex-valued version of the pulled-back squared norm. -/
private theorem chart_symmL_normSquare_complex_smooth :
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
    ∀ (a : Completion.Ambient d) (z : Completion.Ambient d → SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun q => ((‖e.symmL ℂ q (z q)‖ ^ 2 : ℝ) : ℂ)) e.baseSet := by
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
  intro a z hz
  have h := Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
    (chart_symmL_normSquare_section_smooth E a z hz)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:COMPLEX_NORM_DRAFT:NOT_PASS"; err.flush
/-- The Hermitian pairing of two smooth model-coordinate sections is smooth.
No independent smoothness assumption on the fiber inner products is used. -/
private theorem chart_inner_section_smooth :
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
    ∀ (a : Completion.Ambient d) (z w : Completion.Ambient d → SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ w e.baseSet →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun q => inner ℂ (e.symmL ℂ q (z q)) (e.symmL ℂ q (w q))) e.baseSet := by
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
  intro a z w hz hw
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hplus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q + w q) e.baseSet := by exact hz.add hw
  have hminus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q - w q) e.baseSet := by exact hz.sub hw
  have himinus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q - Complex.I • w q) e.baseSet := by exact hz.sub (hw.const_smul Complex.I)
  have hiplus : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun q => z q + Complex.I • w q) e.baseSet := by exact hz.add (hw.const_smul Complex.I)
  have h1 := chart_symmL_normSquare_complex_smooth E a (fun q => z q + w q) hplus
  have h2 := chart_symmL_normSquare_complex_smooth E a (fun q => z q - w q) hminus
  have h3 := chart_symmL_normSquare_complex_smooth E a (fun q => z q - Complex.I • w q) himinus
  have h4 := chart_symmL_normSquare_complex_smooth E a (fun q => z q + Complex.I • w q) hiplus
  have hp : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => (((‖e.symmL ℂ q (z q + w q)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (z q - w q)‖ ^ 2 : ℝ) : ℂ) +
        (((‖e.symmL ℂ q (z q - Complex.I • w q)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ q (z q + Complex.I • w q)‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4)
      e.baseSet := by
    exact ((h1.sub h2).add ((h3.sub h4).mul contMDiffOn_const)).div_const 4
  apply hp.congr
  intro q hq
  rw [chart_inner_polarization E a q (z q) (w q)]
  push_cast <;> rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:INNER_SECTION_DRAFT:NOT_PASS"; err.flush
/-- The two inverse-chart model vectors form a complex-linearly independent family. -/
private theorem chart_raw_linearIndependent :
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
    ∀ (a q : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      q ∈ e.baseSet →
      LinearIndependent ℂ (fun i : Fin 2 => e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ i)) := by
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
  intro a q hq
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hb := ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
    (e.linearEquivAt ℂ q hq).symm).linearIndependent
  simpa only [e, Basis.coe_map, Function.comp_def, Bundle.Trivialization.linearEquivAt_symm_apply,
    Bundle.Trivialization.symmL_apply _ hq] using! hb

/-- Neither Gram–Schmidt column vanishes on the original chart domain. -/
private theorem chart_gramSchmidt_ne_zero :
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
    ∀ (a q : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      q ∈ e.baseSet → ∀ i : Fin 2,
      gramSchmidt ℂ (fun j : Fin 2 => e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j)) i ≠ 0 := by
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
  intro a q hq i
  exact gramSchmidt_ne_zero i (chart_raw_linearIndependent E a q hq)

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:GS_NONZERO_DRAFT:NOT_PASS"; err.flush
/-- The pointwise unitary map obtained from the actual chart basis and Gram–Schmidt.
Its smooth dependence has to be established separately. -/
private noncomputable def chart_pointwiseFrame :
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
    ∀ (a q : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      q ∈ e.baseSet → E.AmbientFiber q ≃ₗᵢ[ℂ] SU2Model := by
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
  intro a q hq
  let e := trivializationAt SU2Model E.AmbientFiber a
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map (e.linearEquivAt ℂ q hq).symm
  letI : FiniteDimensional ℂ (E.AmbientFiber q) := Module.Finite.of_basis b
  have hd : Module.finrank ℂ (E.AmbientFiber q) = Fintype.card (Fin 2) :=
    Module.finrank_eq_card_basis b
  exact (gramSchmidtOrthonormalBasis hd
    (fun i : Fin 2 => e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ i))).repr

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:POINTWISE_FRAME_DRAFT:NOT_PASS"; err.flush
/-- Pointwise extension outside the chart; no regularity is asserted there. -/
private noncomputable def chart_pointwiseFrame_extended :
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
    ∀ (a q : Completion.Ambient d), E.AmbientFiber q ≃ₗᵢ[ℂ] SU2Model := by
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
  classical
  exact if hq : q ∈ (trivializationAt SU2Model E.AmbientFiber a).baseSet then
    chart_pointwiseFrame E a q hq
  else chart_pointwiseFrame E q q (mem_baseSet_trivializationAt SU2Model E.AmbientFiber q)

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:EXTENDED_POINTWISE_DRAFT:NOT_PASS"; err.flush
/-- The two normalized Gram–Schmidt vectors are nonzero on the actual chart. -/
private theorem chart_gramSchmidtNormed_ne_zero :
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
    ∀ (a q : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      q ∈ e.baseSet → ∀ i : Fin 2,
      gramSchmidtNormed ℂ (fun j : Fin 2 => e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j)) i ≠ 0 := by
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
  intro a q hq i hzero
  have hnorm := gramSchmidtNormed_unit_length i (chart_raw_linearIndependent E a q hq)
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:GS_NORMED_NONZERO_DRAFT:NOT_PASS"; err.flush
/-- Each Gram coefficient of the two actual chart basis vectors is smooth. -/
private theorem chart_gramEntry_smooth :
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
    ∀ (a : Completion.Ambient d) (i j : Fin 2),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun q => inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ i))
          (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j))) e.baseSet := by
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
  intro a i j
  exact chart_inner_section_smooth E a _ _ contMDiffOn_const contMDiffOn_const

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:GRAM_ENTRY_DRAFT:NOT_PASS"; err.flush
/-- On the chosen chart the extension reduces to its Gram–Schmidt construction. -/
private theorem chart_pointwiseFrame_extended_of_mem :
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
    ∀ (a q : Completion.Ambient d)
      (hq : q ∈ (trivializationAt SU2Model E.AmbientFiber a).baseSet),
      chart_pointwiseFrame_extended E a q = chart_pointwiseFrame E a q hq := by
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
  intro a q hq
  simp only [chart_pointwiseFrame_extended, dif_pos hq]

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:EXTENSION_ON_CHART_DRAFT:NOT_PASS"; err.flush
/-- A nonvanishing smooth coordinate section has smooth actual fiber norm. -/
private theorem chart_symmL_norm_section_smooth :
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
    ∀ (a : Completion.Ambient d) (z : Completion.Ambient d → SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z e.baseSet →
      (∀ q ∈ e.baseSet, e.symmL ℂ q (z q) ≠ 0) →
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (z q)‖) e.baseSet := by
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
  intro a z hz hnz
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hs := chart_symmL_normSquare_section_smooth E a z hz
  have hsqrt : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => Real.sqrt (‖e.symmL ℂ q (z q)‖ ^ 2)) e.baseSet := by
    intro q hq
    have hneq : ‖e.symmL ℂ q (z q)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz q hq))
    simpa only [Function.comp_def] using
      (Real.contDiffAt_sqrt hneq).comp_contMDiffWithinAt (f := fun r => ‖e.symmL ℂ r (z r)‖ ^ 2) (x := q) (hs q hq)
  apply hsqrt.congr
  intro q hq
  exact (Real.sqrt_sq (norm_nonneg (e.symmL ℂ q (z q)))).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:NONZERO_NORM_DRAFT:NOT_PASS"; err.flush
/-- The unnormalized second-column coefficient is smooth on the chart. -/
private theorem chart_gramSchmidt_coefficient_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun q => inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
          (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
          ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) e.baseSet := by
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
  intro a
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hden := chart_symmL_normSquare_complex_smooth E a
    (fun _ => EuclideanSpace.basisFun (Fin 2) ℂ 0) contMDiffOn_const
  apply (chart_gramEntry_smooth E a 0 1).div₀ hden
  intro q hq
  have hv := LinearIndependent.ne_zero 0 (chart_raw_linearIndependent E a q hq)
  have hr : ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  exact_mod_cast hr

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:GS_COEFFICIENT_DRAFT:NOT_PASS"; err.flush
/-- Model coordinates of the unnormalized second Gram–Schmidt column are smooth. -/
private theorem chart_secondColumn_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun q => EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) e.baseSet := by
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
  intro a
  have h := chart_gramSchmidt_coefficient_smooth E a
  exact contMDiffOn_const.sub (h.smul contMDiffOn_const)

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:SECOND_COLUMN_DRAFT:NOT_PASS"; err.flush
/-- The exact second Gram–Schmidt vector for a two-element complex family. -/
private theorem gramSchmidt_finTwo_second {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (f : Fin 2 → V) :
    gramSchmidt ℂ f 1 = f 1 -
      (inner ℂ (f 0) (f 1) / (‖f 0‖ : ℂ) ^ 2) • f 0 := by
  have hI : Finset.Iio (1 : Fin 2) = {0} := by
    ext i
    fin_cases i <;> decide
  have hzero : gramSchmidt ℂ f 0 = f 0 := by
    change gramSchmidt ℂ f (⊥ : Fin 2) = f ⊥
    exact gramSchmidt_bot ℂ f
  have h := gramSchmidt_def'' ℂ f (1 : Fin 2)
  simp only [hI, Finset.sum_singleton, hzero] at h
  exact eq_sub_iff_add_eq.mpr h.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:FIN_TWO_GS_DRAFT:NOT_PASS"; err.flush
/-- The explicit second model-coordinate column represents a nonzero actual vector. -/
private theorem chart_secondColumn_ne_zero :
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
    ∀ (a q : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      q ∈ e.baseSet →
      e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
        (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
          (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
          ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0) ≠ 0 := by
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
  intro a q hq
  have h := chart_gramSchmidt_ne_zero E a q hq 1
  rw [gramSchmidt_finTwo_second] at h
  simpa only [map_sub, map_smul, Complex.ofReal_pow] using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:SECOND_COLUMN_NONZERO_DRAFT:NOT_PASS"; err.flush
/-- Both nonzero unnormalized Gram–Schmidt column norms are smooth. -/
private theorem chart_columnNorms_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖) e.baseSet ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)‖) e.baseSet := by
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
  intro a
  constructor
  · apply chart_symmL_norm_section_smooth E a _ contMDiffOn_const
    intro q hq
    exact LinearIndependent.ne_zero 0 (chart_raw_linearIndependent E a q hq)
  · apply chart_symmL_norm_section_smooth E a _ (chart_secondColumn_smooth E a)
    intro q hq
    exact chart_secondColumn_ne_zero E a q hq

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:COLUMN_NORMS_DRAFT:NOT_PASS"; err.flush
/-- The two positive normalization factors have smooth reciprocals. -/
private theorem chart_columnNorms_inv_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹) e.baseSet ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞
        (fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹) e.baseSet := by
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
  intro a
  constructor
  · apply (chart_columnNorms_smooth E a).1.inv₀
    intro q hq
    exact norm_ne_zero_iff.mpr (LinearIndependent.ne_zero 0 (chart_raw_linearIndependent E a q hq))
  · apply (chart_columnNorms_smooth E a).2.inv₀
    intro q hq
    exact norm_ne_zero_iff.mpr (chart_secondColumn_ne_zero E a q hq)

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:COLUMN_NORM_INVERSES_DRAFT:NOT_PASS"; err.flush
/-- The two explicit normalized model-coordinate columns are smooth. -/
private theorem chart_normalizedColumns_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹ •
          EuclideanSpace.basisFun (Fin 2) ℂ 0) e.baseSet ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞
        (fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹ •
          (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)) e.baseSet := by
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
  intro a
  have hfirst := (chart_columnNorms_inv_smooth E a).1
  have hsecond := (chart_columnNorms_inv_smooth E a).2
  have hcol := chart_secondColumn_smooth E a
  exact ⟨hfirst.smul contMDiffOn_const, hsecond.smul hcol⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:NORMALIZED_COLUMNS_DRAFT:NOT_PASS"; err.flush
/-- The inverse pointwise isometry sends each standard vector to its actual
normalized Gram–Schmidt vector. -/
private theorem chart_pointwiseFrame_symm_basis :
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
    ∀ (a q : Completion.Ambient d)
      (hq : q ∈ (trivializationAt SU2Model E.AmbientFiber a).baseSet) (i : Fin 2),
      (chart_pointwiseFrame E a q hq).symm (EuclideanSpace.basisFun (Fin 2) ℂ i) =
        gramSchmidtNormed ℂ (fun j : Fin 2 =>
          (trivializationAt SU2Model E.AmbientFiber a).symmL ℂ q
            (EuclideanSpace.basisFun (Fin 2) ℂ j)) i := by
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
  intro a q hq i
  let e := trivializationAt SU2Model E.AmbientFiber a
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map (e.linearEquivAt ℂ q hq).symm
  letI : FiniteDimensional ℂ (E.AmbientFiber q) := Module.Finite.of_basis b
  have hd : Module.finrank ℂ (E.AmbientFiber q) = Fintype.card (Fin 2) :=
    Module.finrank_eq_card_basis b
  change (gramSchmidtOrthonormalBasis hd
    (fun j : Fin 2 => e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j))).repr.symm
      (EuclideanSpace.basisFun (Fin 2) ℂ i) = _
  rw [EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_symm_single]
  exact gramSchmidtOrthonormalBasis_apply hd (chart_gramSchmidtNormed_ne_zero E a q hq i)

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:REPR_BASIS_DRAFT:NOT_PASS"; err.flush
/-- The inverse frame is the finite linear combination of its actual GS columns. -/
private theorem chart_pointwiseFrame_symm_sum :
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
    ∀ (a q : Completion.Ambient d)
      (hq : q ∈ (trivializationAt SU2Model E.AmbientFiber a).baseSet) (v : SU2Model),
      (chart_pointwiseFrame E a q hq).symm v =
        ∑ i : Fin 2, v i • gramSchmidtNormed ℂ (fun j : Fin 2 =>
          (trivializationAt SU2Model E.AmbientFiber a).symmL ℂ q
            (EuclideanSpace.basisFun (Fin 2) ℂ j)) i := by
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
  intro a q hq v
  have hv : (∑ i : Fin 2, v i • EuclideanSpace.basisFun (Fin 2) ℂ i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr v
  calc
    (chart_pointwiseFrame E a q hq).symm v =
        (chart_pointwiseFrame E a q hq).symm
          (∑ i : Fin 2, v i • EuclideanSpace.basisFun (Fin 2) ℂ i) := by rw [hv]
    _ = ∑ i : Fin 2, v i • gramSchmidtNormed ℂ (fun j : Fin 2 =>
          (trivializationAt SU2Model E.AmbientFiber a).symmL ℂ q
            (EuclideanSpace.basisFun (Fin 2) ℂ j)) i := by
      simp only [map_sum, map_smul, chart_pointwiseFrame_symm_basis]

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:REPR_SUM_DRAFT:NOT_PASS"; err.flush
/-- The two smooth model-coordinate columns represent the actual ONB columns. -/
private theorem chart_pointwiseFrame_symm_columns :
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
    ∀ (a q : Completion.Ambient d)
      (hq : q ∈ (trivializationAt SU2Model E.AmbientFiber a).baseSet),
      let e := trivializationAt SU2Model E.AmbientFiber a
      (chart_pointwiseFrame E a q hq).symm (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
        e.symmL ℂ q (‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹ •
          EuclideanSpace.basisFun (Fin 2) ℂ 0) ∧
      (chart_pointwiseFrame E a q hq).symm (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
        e.symmL ℂ q (‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹ •
          (EuclideanSpace.basisFun (Fin 2) ℂ 1 -
          (inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
            (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
            ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0)) := by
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
  intro a q hq
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hzero : gramSchmidt ℂ (fun j : Fin 2 => e.symmL ℂ q
      (EuclideanSpace.basisFun (Fin 2) ℂ j)) 0 =
      e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
    change gramSchmidt ℂ (fun j : Fin 2 => e.symmL ℂ q
      (EuclideanSpace.basisFun (Fin 2) ℂ j)) (⊥ : Fin 2) = _
    exact gramSchmidt_bot ℂ _
  simp only [e] at hzero
  constructor
  · rw [chart_pointwiseFrame_symm_basis]
    simp only [gramSchmidtNormed, hzero,
      RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    push_cast <;> rfl
  · rw [chart_pointwiseFrame_symm_basis, gramSchmidtNormed, gramSchmidt_finTwo_second]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sub,
      Complex.ofReal_pow]
    push_cast <;> rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:REPR_COLUMNS_DRAFT:NOT_PASS"; err.flush
/-- Joint smoothness of the inverse total map on the actual chart domain. -/
private theorem chart_inverse_total_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : Completion.Ambient d × SU2Model =>
          (⟨p.1, (chart_pointwiseFrame_extended E a p.1).symm p.2⟩ :
            TotalSpace SU2Model E.AmbientFiber)) (e.baseSet ×ˢ (Set.univ : Set SU2Model)) := by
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
  intro a
  let e := trivializationAt SU2Model E.AmbientFiber a
  let U := e.baseSet ×ˢ (Set.univ : Set SU2Model)
  let alpha := fun q => inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
      ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)
  let raw1 := fun q => EuclideanSpace.basisFun (Fin 2) ℂ 1 - alpha q •
      EuclideanSpace.basisFun (Fin 2) ℂ 0
  let c0 := fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹ •
      EuclideanSpace.basisFun (Fin 2) ℂ 0
  let c1 := fun q => ‖e.symmL ℂ q (raw1 q)‖⁻¹ • raw1 q
  let C := fun p : Completion.Ambient d × SU2Model => p.2 0 • c0 p.1 + p.2 1 • c1 p.1
  have hc0 : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ c0 e.baseSet :=
    (chart_normalizedColumns_smooth E a).1
  have hc1 : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ c1 e.baseSet :=
    (chart_normalizedColumns_smooth E a).2
  have hfst : MapsTo Prod.fst U e.baseSet := by intro p hp; exact hp.1
  have hc0' : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : Completion.Ambient d × SU2Model => c0 p.1) U := hc0.comp contMDiffOn_fst hfst
  have hc1' : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : Completion.Ambient d × SU2Model => c1 p.1) U := hc1.comp contMDiffOn_fst hfst
  have hcoord0 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
      (fun p : Completion.Ambient d × SU2Model => p.2 0) U := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_snd : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model))
          𝓘(ℝ, SU2Model) ∞ Prod.snd U)
  have hcoord1 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
      (fun p : Completion.Ambient d × SU2Model => p.2 1) U := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj 1 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_snd : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model))
          𝓘(ℝ, SU2Model) ∞ Prod.snd U)
  have hC : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ C U := by
    dsimp only [C]
    exact (hcoord0.smul hc0').add (hcoord1.smul hc1')
  have hpair : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p => (p.1, C p)) U :=
    contMDiffOn_fst.prodMk hC
  have htarget : MapsTo (fun p => (p.1, C p)) U e.target := by
    intro p hp
    exact e.mem_target.mpr hp.1
  apply ((e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).comp hpair htarget).congr
  intro p hp
  have hq : p.1 ∈ e.baseSet := hp.1
  rw [chart_pointwiseFrame_extended_of_mem E a p.1 hq]
  have hcolumns := chart_pointwiseFrame_symm_columns E a p.1 hq
  have hfiber : (chart_pointwiseFrame E a p.1 hq).symm p.2 = e.symmL ℂ p.1 (C p) := by
    rw [chart_pointwiseFrame_symm_sum, Fin.sum_univ_two]
    rw [← chart_pointwiseFrame_symm_basis E a p.1 hq 0,
      ← chart_pointwiseFrame_symm_basis E a p.1 hq 1, hcolumns.1, hcolumns.2]
    simp only [C, c0, c1, raw1, alpha, e, map_add, map_smul]
  rw [hfiber, e.symmL_apply hq]
  exact e.mk_symm hq (C p)

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:INVERSE_JOINT_DRAFT:NOT_PASS"; err.flush
/-- Joint smoothness of the actual Hermitian pairing for two smooth model-valued
functions of both base point and model vector. -/
private theorem chart_inner_joint_smooth :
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
    ∀ (a : Completion.Ambient d) (z w : Completion.Ambient d × SU2Model → SU2Model),
      let e := trivializationAt SU2Model E.AmbientFiber a
      let U := e.baseSet ×ˢ (Set.univ : Set SU2Model)
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ z U →
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ w U →
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
        (fun p => inner ℂ (e.symmL ℂ p.1 (z p)) (e.symmL ℂ p.1 (w p))) U := by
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
  intro a z w hz hw
  let e := trivializationAt SU2Model E.AmbientFiber a
  let U := e.baseSet ×ˢ (Set.univ : Set SU2Model)
  have hn (t : Completion.Ambient d × SU2Model → SU2Model)
      (ht : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ t U) :
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
        (fun p => ((‖e.symmL ℂ p.1 (t p)‖ ^ 2 : ℝ) : ℂ)) U := by
    have hpair : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p => (p.1, t p)) U :=
      contMDiffOn_fst.prodMk ht
    have htarget : MapsTo (fun p => (p.1, t p)) U e.target := by
      intro p hp
      exact e.mem_target.mpr hp.1
    have hnreal := (chart_normSquare_smooth E a).comp hpair htarget
    have hncomplex := Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hnreal
    apply hncomplex.congr
    intro p hp
    have hpairEq : (⟨p.1, e.symmL ℂ p.1 (t p)⟩ : TotalSpace SU2Model E.AmbientFiber) =
        e.toOpenPartialHomeomorph.symm (p.1, t p) := by
      rw [e.symmL_apply hp.1]
      exact e.mk_symm hp.1 (t p)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      congrArg (fun p : TotalSpace SU2Model E.AmbientFiber => ((‖p.snd‖ ^ 2 : ℝ) : ℂ)) hpairEq
  have hplus : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p => z p + w p) U := by exact hz.add hw
  have hminus : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p => z p - w p) U := by exact hz.sub hw
  have himinus : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p => z p - Complex.I • w p) U := by exact hz.sub (hw.const_smul Complex.I)
  have hiplus : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p => z p + Complex.I • w p) U := by exact hz.add (hw.const_smul Complex.I)
  have h1 := hn (fun p => z p + w p) hplus
  have h2 := hn (fun p => z p - w p) hminus
  have h3 := hn (fun p => z p - Complex.I • w p) himinus
  have h4 := hn (fun p => z p + Complex.I • w p) hiplus
  have hp : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
      (fun p => (((‖e.symmL ℂ p.1 (z p + w p)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ p.1 (z p - w p)‖ ^ 2 : ℝ) : ℂ) +
        (((‖e.symmL ℂ p.1 (z p - Complex.I • w p)‖ ^ 2 : ℝ) : ℂ) -
          ((‖e.symmL ℂ p.1 (z p + Complex.I • w p)‖ ^ 2 : ℝ) : ℂ)) * Complex.I) / 4) U := by
    exact ((h1.sub h2).add ((h3.sub h4).mul contMDiffOn_const)).div_const 4
  apply hp.congr
  intro p hp'
  rw [chart_inner_polarization E a p.1 (z p) (w p)]
  push_cast <;> rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:INNER_JOINT_DRAFT:NOT_PASS"; err.flush
/-- The forward frame in the old bundle coordinates is jointly smooth. -/
private theorem chart_forward_model_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : Completion.Ambient d × SU2Model =>
          (p.1, (chart_pointwiseFrame_extended E a p.1) (e.symmL ℂ p.1 p.2)))
        (e.baseSet ×ˢ (Set.univ : Set SU2Model)) := by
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
  intro a
  let e := trivializationAt SU2Model E.AmbientFiber a
  let U := e.baseSet ×ˢ (Set.univ : Set SU2Model)
  let alpha := fun q => inner ℂ (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      (e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 1)) /
      ((‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖ ^ 2 : ℝ) : ℂ)
  let raw1 := fun q => EuclideanSpace.basisFun (Fin 2) ℂ 1 - alpha q •
      EuclideanSpace.basisFun (Fin 2) ℂ 0
  let c0 := fun q => ‖e.symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ 0)‖⁻¹ •
      EuclideanSpace.basisFun (Fin 2) ℂ 0
  let c1 := fun q => ‖e.symmL ℂ q (raw1 q)‖⁻¹ • raw1 q
  have hfst : MapsTo Prod.fst U e.baseSet := by intro p hp; exact hp.1
  have hc0 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : Completion.Ambient d × SU2Model => c0 p.1) U :=
    (chart_normalizedColumns_smooth E a).1.comp contMDiffOn_fst hfst
  have hc1 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (fun p : Completion.Ambient d × SU2Model => c1 p.1) U :=
    (chart_normalizedColumns_smooth E a).2.comp contMDiffOn_fst hfst
  have hi0 := chart_inner_joint_smooth E a (fun p => c0 p.1) Prod.snd hc0 contMDiffOn_snd
  have hi1 := chart_inner_joint_smooth E a (fun p => c1 p.1) Prod.snd hc1 contMDiffOn_snd
  let R := fun p : Completion.Ambient d × SU2Model =>
    inner ℂ (e.symmL ℂ p.1 (c0 p.1)) (e.symmL ℂ p.1 p.2) • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
    inner ℂ (e.symmL ℂ p.1 (c1 p.1)) (e.symmL ℂ p.1 p.2) • EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hR : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ R U := by
    dsimp only [R]
    exact (hi0.smul contMDiffOn_const).add (hi1.smul contMDiffOn_const)
  apply (contMDiffOn_fst.prodMk hR).congr
  intro p hp
  have hq : p.1 ∈ e.baseSet := hp.1
  rw [chart_pointwiseFrame_extended_of_mem E a p.1 hq]
  let F := chart_pointwiseFrame E a p.1 hq
  let x := e.symmL ℂ p.1 p.2
  have hcoord (i : Fin 2) : (F x) i = inner ℂ (F.symm (EuclideanSpace.basisFun (Fin 2) ℂ i)) x := by
    have hb : inner ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i) (F x) = (F x) i := by
      simpa only [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 2) ℂ).repr_apply_apply (F x) i).symm
    rw [← hb]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (F.inner_map_map (F.symm
      (EuclideanSpace.basisFun (Fin 2) ℂ i)) x)
  have hsum : F x = (F x) 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
      (F x) 1 • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    simpa only [EuclideanSpace.basisFun_repr, Fin.sum_univ_two] using
      ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr (F x)).symm
  have hcolumns := chart_pointwiseFrame_symm_columns E a p.1 hq
  simp only [R, Prod.mk.injEq, true_and]
  rw [hsum, hcoord 0, hcoord 1, hcolumns.1, hcolumns.2]

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:FORWARD_MODEL_DRAFT:NOT_PASS"; err.flush
/-- Joint smoothness of the forward map on the actual original total space. -/
private theorem chart_forward_total_smooth :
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
    ∀ (a : Completion.Ambient d),
      let e := trivializationAt SU2Model E.AmbientFiber a
      ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p : TotalSpace SU2Model E.AmbientFiber =>
          (p.proj, (chart_pointwiseFrame_extended E a p.proj) p.snd))
        ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹' e.baseSet) := by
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
  intro a
  let e := trivializationAt SU2Model E.AmbientFiber a
  have hmaps : MapsTo e e.source (e.baseSet ×ˢ (Set.univ : Set SU2Model)) := by
    intro p hp
    have ht := e.map_source hp
    simpa only [e.coe_coe, e.target_eq] using ht
  have hsmooth : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : TotalSpace SU2Model E.AmbientFiber =>
        (p.proj, (chart_pointwiseFrame_extended E a p.proj) p.snd)) e.source := by
    apply ((chart_forward_model_smooth E a).comp
      (e.contMDiffOn (IB := 𝓡 4) (n := ∞)) hmaps).congr
    intro p hp
    have hb : p.proj ∈ e.baseSet := e.mem_source.mp hp
    have hf : (e p).1 = p.proj := e.coe_fst hp
    have hv : e.symmL ℂ p.proj (e p).2 = p.snd := by
      rw [e.symmL_apply hb]
      exact e.symm_proj_apply p hb
    simp only [e, Function.comp_def] at hf hv ⊢
    generalize hy : (trivializationAt SU2Model E.AmbientFiber a) p = y at hf hv ⊢
    rcases y with ⟨q, z⟩
    dsimp only at hf hv ⊢
    subst q
    rw [hv]
  simpa only [e.source_eq] using hsmooth

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:FORWARD_TOTAL_DRAFT:NOT_PASS"; err.flush
theorem localUnitaryFrames_exist : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a : Completion.Ambient d), ∃ U : Set (Completion.Ambient d), IsOpen U ∧ a ∈ U ∧ ∃ F : ((q : Completion.Ambient d) → E.AmbientFiber q ≃ₗᵢ[ℂ] SU2Model), ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p : TotalSpace SU2Model E.AmbientFiber => (p.proj, (F p.proj) p.snd)) ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹' U) ∧ ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p : Completion.Ambient d × SU2Model => (⟨p.1, (F p.1).symm p.2⟩ : TotalSpace SU2Model E.AmbientFiber)) (U ×ˢ (Set.univ : Set SU2Model)) := by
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
  intro a
  refine ⟨(trivializationAt SU2Model E.AmbientFiber a).baseSet, ?_, ?_,
    chart_pointwiseFrame_extended E a, ?_, ?_⟩
  · exact (trivializationAt SU2Model E.AmbientFiber a).open_baseSet
  · exact mem_baseSet_trivializationAt SU2Model E.AmbientFiber a
  · exact chart_forward_total_smooth E a
  · exact chart_inverse_total_smooth E a
run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:EXIST_DRAFT:NOT_PASS"; err.flush

noncomputable def frameDomain : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a : Completion.Ambient d), Set (Completion.Ambient d) := by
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
  intro a
  exact Classical.choose (localUnitaryFrames_exist E a)

noncomputable def localUnitaryFrame : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a : Completion.Ambient d), (q : Completion.Ambient d) → E.AmbientFiber q ≃ₗᵢ[ℂ] SU2Model := by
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
  intro a
  exact Classical.choose ((Classical.choose_spec (localUnitaryFrames_exist E a)).2.2)

theorem frameDomain_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a : Completion.Ambient d), frameDomain E a = Classical.choose (localUnitaryFrames_exist E a) := by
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
  intro a
  rfl
theorem localUnitaryFrame_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a : Completion.Ambient d), localUnitaryFrame E a = Classical.choose ((Classical.choose_spec (localUnitaryFrames_exist E a)).2.2) := by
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
  intro a
  rfl
theorem localUnitaryFrame_spec : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), letI := G.ambientCharts; letI := G.ambientManifold; letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber; letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle; letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle; letI := E.bundle.smoothVectorBundle; ∀ (a : Completion.Ambient d), IsOpen (frameDomain E a) ∧ a ∈ frameDomain E a ∧ ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p : TotalSpace SU2Model E.AmbientFiber => (p.proj, ((localUnitaryFrame E a) p.proj) p.snd)) ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹' (frameDomain E a)) ∧ ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (fun p : Completion.Ambient d × SU2Model => (⟨p.1, ((localUnitaryFrame E a) p.1).symm p.2⟩ : TotalSpace SU2Model E.AmbientFiber)) ((frameDomain E a) ×ˢ (Set.univ : Set SU2Model)) := by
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
  intro a
  have h := Classical.choose_spec (localUnitaryFrames_exist E a)
  have hF := Classical.choose_spec h.2.2
  exact ⟨h.1, h.2.1, hF.1, hF.2⟩
run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:WHOLE_DRAFT:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame

run_cmd do let err ← IO.getStderr; err.putStrLn "B57_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
