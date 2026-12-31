import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open Function
open Filter
open Bundle
open Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open scoped BigOperators Topology ContDiff Manifold

run_cmd do let err ← IO.getStderr; err.putStrLn "B32_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointFirstTensorSmooth
universe u

theorem covariantStep_contMDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U → ContMDiffCovariantDerivativeOn (F := ASDAdjoint.AdjointModel) ∞ D.toFun U → ∀ (X : Fin (p + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)), (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U) → ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞ (fun x => (⟨x, CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D p (fun Y y => T y (fun j => Y j y)) X x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT U hU hD X hX
  classical
  let tail : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := fun i => X i.succ
  let σ : (x : ASDGeometry.Complement G) → ASDAdjoint.Fiber E x := fun x => T x (fun j => tail j x)
  have hσ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU tail (fun j => hX j.succ)
  have hcov := hD.contMDiff (σ := σ) (by simpa using hσ)
  have happ := hcov.clm_bundle_apply (hX 0)
  have hcor (i : Fin p) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
    apply AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU
    intro j
    by_cases hji : j = i
    · subst j
      simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (tail i) (hX 0) (hX i.succ)
    · simpa [Function.update, hji] using hX j.succ
  have hsum : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x, ∑ i : Fin p, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
    apply ContMDiffOn.sum_section
    intro i hi
    exact hcor i
  simpa only [CovariantSobolev.covariantStep, tail, σ, Pi.sub_apply] using happ.sub_section hsum


theorem firstTensor_smooth :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ (g : ASDGeometry.Metric G) (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)) {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), (∀ (U : Set (ASDGeometry.Complement G)), IsOpen U → ContMDiffCovariantDerivativeOn (F := ASDAdjoint.AdjointModel) ∞ D.toFun U) → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => AdjointFirstCovariantTensor.firstTensor E J g D T hT q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT hD
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J
    (fun q => AdjointFirstCovariantTensor.firstTensor E J g D T hT q)).2
  intro U hU X hX
  have hs := covariantStep_contMDiffOn E J g D T hT U hU (hD U hU) X hX
  apply hs.congr
  intro q hq
  have hXq : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    intro i
    exact ((hX i q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  exact congrArg (fun v : ASDAdjoint.Fiber E q =>
    (⟨q, v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
    (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D T hT q X hXq).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B32_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointFirstTensorSmooth
