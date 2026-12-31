import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall

private theorem ball_complement_of_subspace_is_path_connected
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Submodule ℝ V) (hCodim : 1 < Module.rank ℝ (V ⧸ L))
    (center : V) (hCenter : center ∈ L) (radius : ℝ) (hRadius : 0 < radius) :
    IsPathConnected (Metric.ball center radius \ (L : Set V)) := by
  let e := OpenPartialHomeomorph.univBall center radius
  have hValue (x : V) : e x = radius • ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) + center := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.univBall,dite_eq_left hRadius]
    rfl
  have hMem (x : V) : e x ∈ L ↔ x ∈ L := by
    rw [hValue]
    have hSqrt : (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
    exact (L.add_mem_iff_left hCenter).trans
      ((L.smul_mem_iff hRadius.ne').trans (L.smul_mem_iff hSqrt))
  have hImage : e '' (L : Set V)ᶜ = Metric.ball center radius \ (L : Set V) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hxSource : x ∈ e.source := by simp only [e,OpenPartialHomeomorph.univBall_source,mem_univ]
      refine ⟨?_,fun h => hx ((hMem x).mp h)⟩
      have hy := e.map_source hxSource
      simpa only [e,OpenPartialHomeomorph.univBall_target center hRadius] using hy
    · intro hy
      have hyTarget : y ∈ e.target := by
        simpa only [e,OpenPartialHomeomorph.univBall_target center hRadius] using hy.1
      have hRight : e (e.symm y) = y := e.right_inv hyTarget
      refine ⟨e.symm y,?_,hRight⟩
      intro hx
      apply hy.2
      rw [← hRight]
      exact (hMem _).mpr hx
  rw [← hImage]
  exact (isPathConnected_compl_of_one_lt_codim hCodim).image
    (OpenPartialHomeomorph.continuous_univBall center radius)

/-- Removing the actual normal axis from any ball centered on that axis
leaves a path-connected set. This applies at the original chart center,
which need not be zero, and supplies the geometric connectedness needed to
extend its actual locally constant orientation sign across the axis. -/
theorem same_actual_normal_axis_leaves_every_centered_ball_path_connected
    (center : Model 4) (hCenter : ASDGeometry.normalProjection center = 0)
    (radius : ℝ) (hRadius : 0 < radius) :
    IsPathConnected (Metric.ball center radius ∩
      {z : Model 4 | ASDGeometry.normalProjection z ≠ 0}) := by
  let normal : Model 4 →ₗ[ℝ] E2 := ASDGeometry.normalProjection.toLinearMap
  have hSurjective : Function.Surjective normal := by
    intro y
    refine ⟨ASDGeometry.normalInclusion y,?_⟩
    ext i
    fin_cases i <;> simp [normal,ASDGeometry.normalProjection,ASDGeometry.normalInclusion,
      EuclideanSpace.inner_single_left]
  have hRank : Module.rank ℝ (Model 4 ⧸ normal.ker) = Module.rank ℝ E2 :=
    (normal.quotKerEquivOfSurjective hSurjective).rank_eq
  have hCodim : 1 < Module.rank ℝ (Model 4 ⧸ normal.ker) := by
    rw [hRank,← Module.finrank_eq_rank]
    change (1 : Cardinal) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : Cardinal)
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hCenter' : center ∈ normal.ker := hCenter
  change IsPathConnected (Metric.ball center radius \ (normal.ker : Set (Model 4)))
  exact ball_complement_of_subspace_is_path_connected normal.ker hCodim center hCenter' radius hRadius

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall
