import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCurvatureTensor
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section
open Bundle Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B210:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2345a7f5029a_B210_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B210" then
    IO.FS.withFile "B210_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector

universe u

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

run_cmd recordBoundary "BEGIN"

-- Keep both argument slots in the order of the original curvature tensor.
private def alternatingPair {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (F : V →L[ℝ] V →L[ℝ] Mat2) (hDiagonal : ∀ v : V, F v v = 0) :
    V [⋀^Fin 2]→ₗ[ℝ] Mat2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  refine
    { toMultilinearMap := MultilinearMap.mk' (fun m => F (m 0) (m 1)) ?_ ?_
      map_eq_zero_of_eq' := ?_ }
  · intro m
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro v w
      simp only [Function.update_self, Function.update_of_ne h10, map_add, add_apply]
    · intro v w
      simp only [Function.update_self, Function.update_of_ne h01, map_add]
  · intro m
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro r v
      simp only [Function.update_self, Function.update_of_ne h10, map_smul, smul_apply]
    · intro r v
      simp only [Function.update_self, Function.update_of_ne h01, map_smul]
  · intro m i j heq hne
    change F (m 0) (m 1) = 0
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact (congrArg (fun z : V => F (m 0) z) heq.symm).trans (hDiagonal (m 0))
    · exact (congrArg (fun z : V => F (m 0) z) heq).trans (hDiagonal (m 0))
    · exact (hne rfl).elim

run_cmd recordBoundary "ALTERNATING_PAIR_DONE"

def fundamentalGaugeCurvatureOnBivectors :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
  (a p : S4StereographicMetric.S4)
  (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
(⋀[ℝ]^2 (TangentSpace (𝓡 4) p)) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := by
  intro E A hA hC a p hp
  let hTensor := S4FundamentalGaugeCurvatureTensor.fundamental_gauge_curvature_tensor_and_action
    E A hA hC a p hp
  let F := Classical.choose hTensor
  have hDiagonal := (Classical.choose_spec hTensor).2.1
  exact exteriorPower.alternatingMapLinearEquiv (alternatingPair F hDiagonal)

run_cmd recordBoundary "BIVECTOR_DATA_DONE"

theorem fundamentalGaugeCurvatureOnBivectors_exact :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
  (a p : S4StereographicMetric.S4)
  (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
let chart := S4LocalTwistedCharts.fundamentalChart E a;
let γ := fun (X : (q : S4StereographicMetric.S4) → TangentSpace (𝓡 4) q)
  (q : S4StereographicMetric.S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
let Φ := fun (X Y : (q : S4StereographicMetric.S4) → TangentSpace (𝓡 4) q) =>
  mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
  S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
    (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
  γ X p * γ Y p - γ Y p * γ X p;
let K := fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp;
  (∀ v w : TangentSpace (𝓡 4) p,
    K (exteriorPower.ιMulti ℝ 2 ![v,w]) = Φ (FiberBundle.extend S4StereographicMetric.E4 v)
              (FiberBundle.extend S4StereographicMetric.E4 w)) ∧
  (∀ v : TangentSpace (𝓡 4) p, K (exteriorPower.ιMulti ℝ 2 ![v,v]) = 0) ∧
  (∀ (X Y : (q : S4StereographicMetric.S4) → TangentSpace (𝓡 4) q),
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4StereographicMetric.S4 => (⟨q, X q⟩ : TangentBundle (𝓡 4) S4StereographicMetric.S4)) p →
    MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4StereographicMetric.S4 => (⟨q, Y q⟩ : TangentBundle (𝓡 4) S4StereographicMetric.S4)) p →
    K (exteriorPower.ιMulti ℝ 2 ![X p,Y p]) = Φ X Y) ∧
  (∀ (X Y : S4NativeGlobalCurvature.SmoothField)
    (σ : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (σ q)) →
    let bracket := _root_.VectorField.mlieBracket (𝓡 4)
      (fun q : S4StereographicMetric.S4 => X q) (fun q : S4StereographicMetric.S4 => Y q) p;
    chart.continuousLinearMapAt ℂ p
      (A (fun q => A σ q (Y q)) p (X p) -
        A (fun q => A σ q (X q)) p (Y p) - A σ p bracket) =
      S4NativeSpinBundles.matrixActionComplex (K (exteriorPower.ιMulti ℝ 2 ![X p,Y p]))
        (chart.continuousLinearMapAt ℂ p (σ p))) := by
  intro E A hA hC a p hp chart γ Φ K
  let hTensor := S4FundamentalGaugeCurvatureTensor.fundamental_gauge_curvature_tensor_and_action
    E A hA hC a p hp
  let F := Classical.choose hTensor
  have hF := Classical.choose_spec hTensor
  have hEval (v w : TangentSpace (𝓡 4) p) :
      K (exteriorPower.ιMulti ℝ 2 ![v,w]) = F v w := by
    change exteriorPower.alternatingMapLinearEquiv
      (alternatingPair F hF.2.1) (exteriorPower.ιMulti ℝ 2 ![v,w]) = F v w
    exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
      (alternatingPair F hF.2.1) ![v,w]).trans rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w
    exact (hEval v w).trans (hF.1 v w)
  · intro v
    exact (hEval v v).trans (hF.2.1 v)
  · intro X Y hX hY
    exact (hEval (X p) (Y p)).trans (hF.2.2.1 X Y hX hY)
  · intro X Y σ hσ bracket
    rw [hEval (X p) (Y p)]
    exact hF.2.2.2 X Y σ hσ

run_cmd recordBoundary "LITERAL_VALUE_AND_ACTION_DONE"

end KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector

run_cmd recordBoundary "SOURCE_EOF"
