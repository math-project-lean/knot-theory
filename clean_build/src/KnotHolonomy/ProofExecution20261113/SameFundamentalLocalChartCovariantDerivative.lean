import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalLocalChartCovariantDerivative

universe u v

open Set
open Filter
open Manifold
open Bundle
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped Matrix.Norms.Operator

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B548:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b03132841458_B548_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B548" then
    IO.FS.withFile "B548_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem same_fundamental_local_matrix_form_gives_smooth_covariant_derivative :
    let E := EuclideanSpace ℝ (Fin 4);
    let I := 𝓘(ℝ, E);
    let F := EuclideanSpace ℂ (Fin 2);
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
      (V : X → Type v) [∀ x : X, NormedAddCommGroup (V x)] [∀ x : X, NormedSpace ℝ (V x)]
      [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
      [ContMDiffVectorBundle ∞ F V I]
      (e : Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → X))
      [MemTrivializationAtlas e] [e.IsLinear ℝ]
      (a : Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ),
      (∀ j k : Fin 2, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
        (fun x : X => (⟨x, a j k x⟩ :
          Bundle.TotalSpace (E →L[ℝ] ℂ) (fun x : X => TangentSpace I x →L[ℝ] ℂ))) e.baseSet) →
      ∃ C : ((x : X) → V x) → (x : X) → TangentSpace I x →L[ℝ] V x,
        IsCovariantDerivativeOn F C e.baseSet ∧
        ContMDiffCovariantDerivativeOn F ∞ C e.baseSet ∧
        ∀ (σ : (x : X) → V x) (x : X), x ∈ e.baseSet →
          MDifferentiableAt I (I.prod 𝓘(ℝ, F))
            (fun y : X => (⟨y, σ y⟩ : Bundle.TotalSpace F V)) x →
          ∀ u : TangentSpace I x,
            (e (⟨x, C σ x u⟩ : Bundle.TotalSpace F V)).2 =
              (show F from mfderiv I 𝓘(ℝ, F)
                (fun y : X => (e (⟨y, σ y⟩ : Bundle.TotalSpace F V)).2) x u) +
              Matrix.toEuclideanLin (Matrix.of (fun j k : Fin 2 => a j k x u))
                ((e (⟨x, σ x⟩ : Bundle.TotalSpace F V)).2) := by
  intro E I F X _ _ _ V _ _ _ _ _ _ e _ _ a ha
  classical
  let s (σ : (x : X) → V x) (x : X) : F := (e (⟨x, σ x⟩ : Bundle.TotalSpace F V)).2
  let realMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
  let pack : (Fin 2 → ℂ) →L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap
  let embed (j : Fin 2) : ℂ →L[ℝ] F :=
    pack.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℂ) j)
  let project (k : Fin 2) : F →L[ℝ] ℂ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) k
  let correction (x : X) (z : F) : TangentSpace I x →L[ℝ] F :=
    ∑ j : Fin 2, ∑ k : Fin 2, (embed j).comp ((realMul (project k z)).comp (a j k x))
  have correctionValue (x : X) (z : F) (u : TangentSpace I x) :
      correction x z u = Matrix.toEuclideanLin (Matrix.of (fun j k : Fin 2 => a j k x u)) z := by
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun j k => a j k x u)
    change correction x z u = Matrix.toLpLin 2 2 M z
    rw [Matrix.toLpLin_apply]
    change correction x z u = pack (M.mulVec (WithLp.ofLp z))
    have rowValue (j : Fin 2) :
        (∑ k : Fin 2, embed j (realMul (project k z) (a j k x u))) =
          embed j ((M.mulVec (WithLp.ofLp z)) j) := by
      rw [← map_sum]
      apply congrArg (embed j)
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro k _
      change z k * a j k x u = a j k x u * z k
      exact mul_comm _ _
    simp only [correction, sum_apply, ContinuousLinearMap.comp_apply, rowValue]
    exact ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin 2 => ℂ) pack _
  let model (σ : (x : X) → V x) (x : X) : TangentSpace I x →L[ℝ] F :=
    mvfderiv I (s σ) x + correction x (s σ x)
  let C (σ : (x : X) → V x) (x : X) : TangentSpace I x →L[ℝ] V x :=
    (e.symmL ℝ x).comp (model σ x)
  have sectionValue (σ : (x : X) → V x) (x : X) (hx : x ∈ e.baseSet) :
      e.continuousLinearMapAt ℝ x (σ x) = s σ x :=
    e.continuousLinearMapAt_apply_of_mem ℝ hx (σ x)
  have sectionAdd (σ τ : (x : X) → V x) (x : X) (hx : x ∈ e.baseSet) :
      s (σ + τ) x = s σ x + s τ x := by
    rw [← sectionValue _ x hx, ← sectionValue σ x hx, ← sectionValue τ x hx]
    exact map_add _ _ _
  have sectionSmul (g : X → ℝ) (σ : (x : X) → V x) (x : X) (hx : x ∈ e.baseSet) :
      s (g • σ) x = g x • s σ x := by
    rw [← sectionValue _ x hx, ← sectionValue σ x hx]
    exact map_smul _ _ _
  have sectionDifferentiable (σ : (x : X) → V x) (x : X) (hx : x ∈ e.baseSet)
      (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y : X => (⟨y, σ y⟩ : Bundle.TotalSpace F V)) x) :
      MDifferentiableAt I 𝓘(ℝ, F) (s σ) x :=
    (e.mdifferentiableAt_section_iff I σ hx).mp hσ
  have derivativeCongr (f g : X → F) (x : X) (h : f =ᶠ[𝓝 x] g) :
      mvfderiv I f x = mvfderiv I g x := by
    ext1 u
    have hD := h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, F))
    exact congrArg (fun (L : TangentSpace I x →L[ℝ] F) => L u) hD
  have matrixRealSmul (M : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) (z : F) :
      Matrix.toEuclideanLin M (r • z) = r • Matrix.toEuclideanLin M z :=
    ((Matrix.toEuclideanLin M).restrictScalars ℝ).map_smul r z
  run_tac do
    liftM (recordBoundary "ACTUAL_MODEL_CONNECTION")
  refine ⟨C, ?_, ?_, ?_⟩
  · constructor
    · intro σ τ x hσ hτ hx
      have near : s (σ + τ) =ᶠ[𝓝 x] s σ + s τ :=
        Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) (fun y hy => sectionAdd σ τ y hy)
      have dAdd := mvfderiv_add (sectionDifferentiable σ x hx hσ) (sectionDifferentiable τ x hx hτ)
      ext1 u
      simp only [C, model, ContinuousLinearMap.comp_apply, add_apply,
        derivativeCongr _ _ x near, dAdd, sectionAdd σ τ x hx, correctionValue, map_add]
      ac_rfl
    · intro σ g x hσ hg hx
      have near : s (g • σ) =ᶠ[𝓝 x] g • s σ :=
        Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) (fun y hy => sectionSmul g σ y hy)
      have dSmul := mvfderiv_smul hg (sectionDifferentiable σ x hx hσ)
      have inverseValue : e.symmL ℝ x (s σ x) = σ x := by
        rw [← sectionValue σ x hx, e.symmL_continuousLinearMapAt hx]
      ext1 u
      simp only [C, model, ContinuousLinearMap.comp_apply, add_apply,
        derivativeCongr _ _ x near, dSmul, sectionSmul g σ x hx, correctionValue, matrixRealSmul,
        smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        inverseValue, smul_add]
      exact add_right_comm _ _ _
  · run_tac do
      liftM (recordBoundary "COVARIANT_DERIVATIVE_LAWS")
    constructor
    intro σ hσ x₀ hx₀
    let t := trivializationAt E (TangentSpace I : X → Type) x₀
    let liftTangent (y : X) : E →L[ℝ] TangentSpace I y := t.symmL ℝ y
    have hs : ContMDiffAt I 𝓘(ℝ, F) ∞ (s σ) x₀ :=
      (e.contMDiffAt_section_iff hx₀).mp (hσ.contMDiffAt (e.open_baseSet.mem_nhds hx₀))
    have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
        (fun y => (mvfderiv I (s σ) y).comp (liftTangent y)) x₀ := by
      have hDerivCoord := hs.mfderiv_const (m := ∞) (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl)
      refine hDerivCoord.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      change (mfderiv I 𝓘(ℝ, F) (s σ) y).comp (liftTangent y) = _
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
        TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.one_def, liftTangent, t]
      ext1 u
      rfl
    have haCoord (j k : Fin 2) : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℂ) ∞
        (fun y => (a j k y).comp (liftTangent y)) x₀ := by
      have hy := (ha j k).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
      rw [contMDiffAt_section] at hy
      refine hy.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      change (a j k y).comp (liftTangent y) =
        ((trivializationAt ℂ (Bundle.Trivial X ℂ) x₀).continuousLinearMapAt ℝ y).comp
          ((a j k y).comp (liftTangent y))
      simp only [Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
    have hTerm (j k : Fin 2) : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
        (fun y => (embed j).comp ((realMul (project k (s σ y))).comp
          ((a j k y).comp (liftTangent y)))) x₀ := by
      have hRead := (project k).contMDiffAt.comp x₀ hs
      have hMul := realMul.contMDiffAt.comp x₀ hRead
      exact (contMDiffAt_const (c := embed j)).clm_comp (hMul.clm_comp (haCoord j k))
    have hSum : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
        (fun y => ∑ j : Fin 2, ∑ k : Fin 2,
          (embed j).comp ((realMul (project k (s σ y))).comp ((a j k y).comp (liftTangent y)))) x₀ :=
      contMDiffAt_finsetSum fun j _ => contMDiffAt_finsetSum fun k _ => hTerm j k
    have hCorr : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
        (fun y => (correction y (s σ y)).comp (liftTangent y)) x₀ := by
      refine hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      ext1 u
      simp only [correction, ContinuousLinearMap.comp_apply, sum_apply]
    let homChart := t.continuousLinearMap (RingHom.id ℝ) e
    have hHom : x₀ ∈ homChart.baseSet :=
      ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀, hx₀⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (homChart.contMDiffAt_section_iff hHom).mpr
    refine (hD.add hCorr).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    change ((t.continuousLinearMap (RingHom.id ℝ) e)
      (⟨y, C σ y⟩ : Bundle.TotalSpace (E →L[ℝ] F)
        (fun p : X => TangentSpace I p →L[ℝ] V p))).2 = _
    rw [Bundle.Trivialization.continuousLinearMap_apply]
    ext1 u
    simp only [C, model, ContinuousLinearMap.comp_apply, add_apply,
      e.continuousLinearMapAt_symmL hy, liftTangent, Pi.add_apply]
  · run_tac do
      liftM (recordBoundary "SMOOTH_IN_NATIVE_HOM_CHART")
    intro σ x hx _ u
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
    change e.continuousLinearMapAt ℝ x (e.symmL ℝ x (model σ x u)) = _
    rw [e.continuousLinearMapAt_symmL hx]
    change mvfderiv I (s σ) x u + correction x (s σ x) u = _
    rw [correctionValue]
    rfl

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalLocalChartCovariantDerivative


