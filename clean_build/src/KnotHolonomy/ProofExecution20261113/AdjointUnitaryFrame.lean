import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Mathlib.Analysis.InnerProductSpace.GramMatrix

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
run_cmd do let err ← IO.getStderr; err.putStrLn "B27_BOUNDARY:BEGIN:NOT_PASS"; err.flush

private theorem trace_conjugation {q : ASDGeometry.Complement G}
    (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : E.Fiber q →L[ℂ] E.Fiber q) :
    LinearMap.trace ℂ SU2Model
      (((U.conjStarAlgEquiv T).adjoint.comp (U.conjStarAlgEquiv T)).toLinearMap) =
    LinearMap.trace ℂ (E.Fiber q) ((T.adjoint.comp T).toLinearMap) := by
  have hstar : (U.conjStarAlgEquiv T).adjoint = U.conjStarAlgEquiv T.adjoint := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using (map_star U.conjStarAlgEquiv T).symm
  have hcomp : (U.conjStarAlgEquiv T).adjoint.comp (U.conjStarAlgEquiv T) =
      U.conjStarAlgEquiv (T.adjoint.comp T) := by
    rw [hstar]
    simpa only [ContinuousLinearMap.mul_def] using (map_mul U.conjStarAlgEquiv T.adjoint T).symm
  rw [hcomp]
  have hc : (U.conjStarAlgEquiv (T.adjoint.comp T)).toLinearMap =
      U.toLinearEquiv.conj ((T.adjoint.comp T).toLinearMap) := by
    ext x
    rfl
  rw [hc, LinearMap.trace_conj']

run_cmd do let err ← IO.getStderr; err.putStrLn "B27_BOUNDARY:TRACE_DONE:NOT_PASS"; err.flush

theorem trivialization_norm :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) (T : Fiber E q),
    ‖(trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T‖ = ‖T‖ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a q hq T
  let U := J.unitaryFrame a q hq
  have hv : AdjointFiber.toEnd SU2Model
      ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T) =
      U.conjStarAlgEquiv (AdjointFiber.toEnd _ T) := by
    rw [J.frame_conjugation a q hq T]
    ext x
    rfl
  have hs : ‖(trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T‖ ^ 2 =
      ‖T‖ ^ 2 := by
    rw [AdjointFiber.norm_sq_trace, AdjointFiber.norm_sq_trace, hv, trace_conjugation E U]
  nlinarith [norm_nonneg ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T), norm_nonneg T]

def frameIsometry :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a q : ASDGeometry.Complement G),
      q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet → Fiber E q ≃ₗᵢ[ℝ] AdjointModel := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a q hq
  exact { toLinearEquiv := ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq).toLinearEquiv
          norm_map' := trivialization_norm E J a q hq }

theorem frameIsometry_full_value :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet),
    (frameIsometry E J a q hq : Fiber E q → AdjointModel) =
      ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq : Fiber E q → AdjointModel) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a q hq
  rfl

theorem trivialization_inner :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) (T S : Fiber E q),
    inner ℝ ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T)
      ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq S) = inner ℝ T S := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a q hq T S
  exact (frameIsometry E J a q hq).inner_map_map T S

run_cmd do let err ← IO.getStderr; err.putStrLn "B27_BOUNDARY:FIBERGRAM:NOT_PASS"; err.flush

theorem fiberGram_eq_modelGram :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℝ AdjointModel)
      (q : ASDGeometry.Complement G),
    CovariantSobolev.fiberGram AdjointModel (V := Fiber E) b q = Matrix.gram ℝ b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b q
  ext i j
  change inner ℝ ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q).symm (b i))
    ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q).symm (b j)) = inner ℝ (b i) (b j)
  have h := trivialization_inner E J q q (mem_baseSet_trivializationAt _ _ q)
    ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q).symm (b i))
    ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q).symm (b j))
  change inner ℝ ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q)
      ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q).symm (b i)))
    ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q)
      ((CovariantSobolev.fiberCoordinates AdjointModel (V := Fiber E) q).symm (b j))) = _ at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm
run_cmd do let err ← IO.getStderr; err.putStrLn "B27_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
