import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalCovariantDerivativeOverlap

open Set Filter Manifold
open scoped Topology Manifold ContDiff Matrix.Norms.Operator

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B546:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev F2 := EuclideanSpace ℂ (Fin 2)
private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private def matrixEntries (a : Fin 2 → Fin 2 → ℂ) : M2 := Matrix.of a

private def assemble : (Fin 2 → Fin 2 → ℂ) →L[ℝ] M2 :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] M2 from
    { toFun := matrixEntries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private def act : M2 →L[ℝ] F2 →L[ℝ] F2 :=
  (show M2 →ₗ[ℝ] (F2 →L[ℝ] F2) from
    { toFun := fun a => (Matrix.toEuclideanLin a).toContinuousLinearMap.restrictScalars ℝ
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        change Matrix.toEuclideanLin (a + b) v =
          Matrix.toEuclideanLin a v + Matrix.toEuclideanLin b v
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro r a
        apply ContinuousLinearMap.ext
        intro v
        change Matrix.toEuclideanLin (r • a) v = r • Matrix.toEuclideanLin a v
        calc
          _ = Matrix.toEuclideanLin (algebraMap ℝ ℂ r • a) v := by
            rw [IsScalarTower.algebraMap_smul]
          _ = _ := by
            rw [map_smul, LinearMap.smul_apply]
            exact IsScalarTower.algebraMap_smul ℂ r (Matrix.toEuclideanLin a v) }).toContinuousLinearMap

private theorem act_mul (a b : M2) (v : F2) : act (a * b) v = act a (act b v) := by
  change WithLp.toLp 2 ((a * b).mulVec (WithLp.ofLp v)) =
    WithLp.toLp 2 (a.mulVec (b.mulVec (WithLp.ofLp v)))
  rw [Matrix.mulVec_mulVec]

private theorem act_sub (a b : M2) (v : F2) : act (a - b) v = act a v - act b v :=
  DFunLike.congr_fun (act.map_sub a b) v

private theorem chart_hasMFDerivAt
    {X : Type u} [TopologicalSpace X] [ChartedSpace E4 X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {x : X} {L : E4 →L[ℝ] V} :
    HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, V) f x L ↔
      ContinuousAt f x ∧
      HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E4) x).symm) L (extChartAt 𝓘(ℝ, E4) x x) := by
  simp only [HasMFDerivAt, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp, ModelWithCorners.range_eq_univ,
    hasFDerivWithinAt_univ]
  rfl

run_cmd recordBoundary "ACTUAL_MATRIX_COMPONENT_DERIVATIVE"

private theorem product_derivative
    {X : Type u} [TopologicalSpace X] [ChartedSpace E4 X]
    {h : X → M2} {s : X → F2} {x : X}
    (hh : ∀ i j, MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, ℂ) (fun q => h q i j) x)
    (hs : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, F2) s x) :
    ∃ L : E4 →L[ℝ] F2,
      HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, F2) (fun q => act (h q) (s q)) x L ∧
      ∀ v : TangentSpace 𝓘(ℝ, E4) x,
        L v =
          act (Matrix.of (fun i j => (show ℂ from
            mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℂ) (fun q => h q i j) x v))) (s x) +
          act (h x) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, F2) s x v) := by
  let e := extChartAt 𝓘(ℝ, E4) x
  let d : Fin 2 → Fin 2 → E4 →L[ℝ] ℂ :=
    fun i j => mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℂ) (fun q => h q i j) x
  let D : E4 →L[ℝ] M2 := assemble.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (d i)))
  let S : E4 →L[ℝ] F2 := mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, F2) s x
  have hEntryC : ContinuousAt (fun (q : X) (i j : Fin 2) => h q i j) x :=
    continuousAt_pi.2 (fun i => continuousAt_pi.2 (fun j => (hh i j).continuousAt))
  have hMatC : ContinuousAt h x :=
    assemble.continuous.continuousAt.comp hEntryC
  have hEntryD : HasFDerivAt (fun y i j => h (e.symm y) i j)
      (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (d i))) (e x) :=
    hasFDerivAt_pi.2 (fun i => hasFDerivAt_pi.2 (fun j =>
      (chart_hasMFDerivAt.mp (hh i j).hasMFDerivAt).2))
  have hMatD : HasFDerivAt (h ∘ e.symm) D (e x) :=
    assemble.hasFDerivAt.comp (e x) hEntryD
  have hSecD : HasFDerivAt (s ∘ e.symm) S (e x) :=
    (chart_hasMFDerivAt.mp hs.hasMFDerivAt).2
  have hActD : HasFDerivAt (fun y => act (h (e.symm y))) (act.comp D) (e x) :=
    act.hasFDerivAt.comp (e x) hMatD
  let L : E4 →L[ℝ] F2 := (act (h x)).comp S + (act.comp D).flip (s x)
  have he : e.symm (e x) = x := extChartAt_to_inv x
  have hProduct : HasFDerivAt ((fun q => act (h q) (s q)) ∘ e.symm) L (e x) := by
    simpa only [he, Function.comp_def, L] using hActD.clm_apply hSecD
  refine ⟨L, chart_hasMFDerivAt.mpr ⟨?_, hProduct⟩, ?_⟩
  · exact (act.continuous.continuousAt.comp hMatC).clm_apply hs.continuousAt
  · intro v
    change act (h x) (S v) + act (D v) (s x) = act (D v) (s x) + act (h x) (S v)
    exact add_comm _ _

run_cmd recordBoundary "SAME_FUNDAMENTAL_COVARIANT_OVERLAP"

set_option maxHeartbeats 1500000 in
theorem same_fundamental_transition_equation_gives_covariant_overlap :
  let E := EuclideanSpace ℝ (Fin 4);
  let I := 𝓘(ℝ, E);
  let F := EuclideanSpace ℂ (Fin 2);
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  let action := fun (a : M) (v : F) => Matrix.toEuclideanLin a v;
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
    (O : Set X) (h : X → M)
    (AL AR : (x : X) → TangentSpace I x →L[ℝ] M)
    (sL sR : X → F),
    IsOpen O →
    (∀ (i j : Fin 2) (x : X), x ∈ O →
      MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => h q i j) x) →
    (∀ x : X, x ∈ O → MDifferentiableAt I 𝓘(ℝ, F) sR x) →
    (∀ x : X, x ∈ O → sL x = action (h x) (sR x)) →
    (∀ x : X, x ∈ O → ∀ v : TangentSpace I x,
      Matrix.of (fun i j : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => h q i j) x v)) =
        h x * AR x v - AL x v * h x) →
    (∀ x : X, x ∈ O → MDifferentiableAt I 𝓘(ℝ, F) sL x) ∧
    (∀ x : X, x ∈ O → ∀ v : TangentSpace I x,
      (show F from mfderiv I 𝓘(ℝ, F) sL x v) + action (AL x v) (sL x) =
        action (h x) ((show F from mfderiv I 𝓘(ℝ, F) sR x v) + action (AR x v) (sR x))) := by
  intro E I F M action X instX instChart instMan O h AL AR sL sR hO hh hs hChange hEquation
  have leftDerivative (x : X) (hx : x ∈ O) :=
    product_derivative (fun i j => hh i j x hx) (hs x hx)
  constructor
  · intro x hx
    obtain ⟨L, hL, _⟩ := leftDerivative x hx
    have hEq : sL =ᶠ[𝓝 x] fun q => act (h q) (sR q) :=
      Filter.eventually_of_mem (hO.mem_nhds hx) (fun q hq => hChange q hq)
    exact (hL.congr_of_eventuallyEq_abuse hEq).mdifferentiableAt
  · intro x hx v
    obtain ⟨L, hL, hValue⟩ := leftDerivative x hx
    have hEq : sL =ᶠ[𝓝 x] fun q => act (h q) (sR q) :=
      Filter.eventually_of_mem (hO.mem_nhds hx) (fun q hq => hChange q hq)
    let w : E4 := v
    let dL : F2 := mfderiv I 𝓘(ℝ, F2) sL x v
    let dR : F2 := mfderiv I 𝓘(ℝ, F2) sR x v
    let dH : M2 := Matrix.of (fun i j =>
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => h q i j) x v))
    have hLeft : (show E4 →L[ℝ] F2 from mfderiv I 𝓘(ℝ, F2) sL x) = L :=
      (hL.congr_of_eventuallyEq_abuse hEq).mfderiv
    have hLeftValue : dL = L w := DFunLike.congr_fun hLeft w
    have hFormula : L w = act dH (sR x) + act (h x) dR := hValue v
    have hDelta : dH = h x * AR x v - AL x v * h x := hEquation x hx v
    have hS : sL x = act (h x) (sR x) := hChange x hx
    change dL + act (AL x v) (sL x) = act (h x) (dR + act (AR x v) (sR x))
    rw [hLeftValue, hFormula, hDelta, hS, act_sub, act_mul, act_mul, map_add]
    abel

run_cmd recordBoundary "SAME_FUNDAMENTAL_COVARIANT_OVERLAP_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalCovariantDerivativeOverlap
