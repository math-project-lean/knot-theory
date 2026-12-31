import KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothCovariantDerivativeGlue
import KnotHolonomy.ProofExecution20261113.SameFundamentalCovariantDerivativeOverlap
import KnotHolonomy.ProofExecution20261113.SameFundamentalLocalChartCovariantDerivative
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothConnectionFromCocycle

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff Matrix.Norms.Operator

universe u v

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B550:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private def assemble : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
    { toFun := fun a => Matrix.of a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

run_cmd recordBoundary "SAME_FUNDAMENTAL_SMOOTH_CONNECTION"

set_option maxHeartbeats 1800000 in
theorem same_fundamental_cocycle_gives_true_smooth_connection :
  let E := EuclideanSpace ℝ (Fin 4);
  let I := 𝓘(ℝ, E);
  let F := EuclideanSpace ℂ (Fin 2);
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
    (ι : Type v) (Z : VectorBundleCore ℝ X F ι) (sm : Z.IsContMDiff I ∞)
    (h : ι → ι → X → M)
    (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ),
    letI : Z.IsContMDiff I ∞ := sm;
    letI : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
      fun _ => inferInstanceAs (NormedAddCommGroup F);
    letI : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
      fun _ => inferInstanceAs (NormedSpace ℝ F);
    let form := fun (i : ι) (x : X) (u : TangentSpace I x) =>
      Matrix.of (fun j k : Fin 2 => a i j k x u);
    (∀ i j x (v : F),
      Z.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) →
    (∀ (i : ι) (j k : Fin 2), ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun x : X => (⟨x, a i j k x⟩ :
        Bundle.TotalSpace (E →L[ℝ] ℂ) (fun x : X => TangentSpace I x →L[ℝ] ℂ))) (Z.baseSet i)) →
    (∀ (i j : ι) (l r : Fin 2), ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun x => h i j x l r) (Z.baseSet i ∩ Z.baseSet j)) →
    (∀ (i j : ι) (x : X), x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ u : TangentSpace I x,
      Matrix.of (fun l r : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => h i j q l r) x u)) =
        h i j x * form j x u - form i x u * h i j x) →
    ∃ A : CovariantDerivative I F Z.Fiber,
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
      ∀ (i : ι) (σ : (x : X) → Z.Fiber x) (x : X), x ∈ Z.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x →
        ∀ u : TangentSpace I x,
          ((Z.localTriv i) (⟨x, A σ x u⟩ : Z.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ, F)
              (fun y : X => ((Z.localTriv i) (⟨y, σ y⟩ : Z.TotalSpace)).2) x u) +
            Matrix.toEuclideanLin (form i x u) (((Z.localTriv i) (⟨x, σ x⟩ : Z.TotalSpace)).2) := by
  intro E I F M X instX instChart instMan ι Z sm h a
  let _ : Z.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  dsimp only
  intro hChange hForms hEntries hTransition
  let form (i : ι) (x : X) : TangentSpace I x →L[ℝ] M :=
    assemble.comp (ContinuousLinearMap.pi (fun l => ContinuousLinearMap.pi (fun r => a i l r x)))
  let read (i : ι) (x : X) (v : Z.Fiber x) : F :=
    ((Z.localTriv i) (⟨x, v⟩ : Z.TotalSpace)).2
  let coord (i : ι) (σ : (x : X) → Z.Fiber x) : X → F := fun x => read i x (σ x)
  have chartAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
    ⟨⟨i, rfl⟩⟩
  have localConnection (i : ι) :=
    let _ : MemTrivializationAtlas (Z.localTriv i) := chartAtlas i
    SameFundamentalLocalChartCovariantDerivative.same_fundamental_local_matrix_form_gives_smooth_covariant_derivative
      X Z.Fiber (Z.localTriv i) (a i) (hForms i)
  let C (i : ι) : ((x : X) → Z.Fiber x) → (x : X) → TangentSpace I x →L[ℝ] Z.Fiber x :=
    Classical.choose (localConnection i)
  have hCov (i : ι) : IsCovariantDerivativeOn F (C i) (Z.baseSet i) :=
    (Classical.choose_spec (localConnection i)).1
  have hSmooth (i : ι) : ContMDiffCovariantDerivativeOn F ∞ (C i) (Z.baseSet i) :=
    (Classical.choose_spec (localConnection i)).2.1
  have hValue (i : ι) (σ : (x : X) → Z.Fiber x) (x : X) (hx : x ∈ Z.baseSet i)
      (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x) (w : TangentSpace I x) :
      read i x (C i σ x w) =
        (show F from mfderiv I 𝓘(ℝ, F) (coord i σ) x w) +
          Matrix.toEuclideanLin (form i x w) (coord i σ x) :=
    (Classical.choose_spec (localConnection i)).2.2 σ x hx hσ w
  have hCoord (i j : ι) (x : X) (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j)
      (z : Z.Fiber x) :
      read i x z = Matrix.toEuclideanLin (h i j x) (read j x z) := by
    let v : F := z
    change Z.coordChange (Z.indexAt x) i x v =
      Matrix.toEuclideanLin (h i j x) (Z.coordChange (Z.indexAt x) j x v)
    calc
      _ = Z.coordChange j i x (Z.coordChange (Z.indexAt x) j x v) :=
        (Z.coordChange_comp (Z.indexAt x) j i x ⟨⟨Z.mem_baseSet_at x, hj⟩, hi⟩ v).symm
      _ = _ := hChange j i x _
  have hAgree (i j : ι) (σ : (x : X) → Z.Fiber x) (x : X)
      (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j)
      (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x) :
      C i σ x = C j σ x := by
    let O := Z.baseSet i ∩ Z.baseSet j
    have hO : IsOpen O := (Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)
    have hx : x ∈ O := ⟨hi, hj⟩
    -- The constant right-chart section has the same value as the given section at x.
    let τ (y : X) : Z.Fiber y := (Z.localTriv j).symm y (coord j σ x)
    have hτx : τ x = σ x := (Z.localTriv j).symm_apply_apply_mk hj (σ x)
    have hτCoord (y : X) (hy : y ∈ Z.baseSet j) : coord j τ y = coord j σ x := by
      have hPair := (Z.localTriv j).apply_mk_symm hy (coord j σ x)
      have hSecond := congrArg Prod.snd hPair
      exact hSecond
    have hτRight (y : X) (hy : y ∈ Z.baseSet j) :
        MDifferentiableAt I 𝓘(ℝ, F) (coord j τ) y := by
      have hConst : MDifferentiableAt I 𝓘(ℝ, F) (fun _ : X => coord j σ x) y :=
        mdifferentiableAt_const
      exact hConst.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((Z.isOpen_baseSet j).mem_nhds hy) hτCoord)
    have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y : X => (⟨y, τ y⟩ : Z.TotalSpace)) x := by
      let _ : MemTrivializationAtlas (Z.localTriv j) := chartAtlas j
      exact ((Z.localTriv j).mdifferentiableAt_section_iff I τ hj).mpr (hτRight x hj)
    have hEntry (l r : Fin 2) (y : X) (hy : y ∈ O) :
        MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => h i j q l r) y :=
      ((hEntries i j l r y hy).contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
    have hEq :=
      SameFundamentalCovariantDerivativeOverlap.same_fundamental_transition_equation_gives_covariant_overlap
        X O (h i j) (form i) (form j) (coord i τ) (coord j τ)
        hO hEntry (fun y hy => hτRight y hy.2)
        (fun y hy => hCoord i j y hy.1 hy.2 (τ y))
        (fun y hy w => hTransition i j y hy.1 hy.2 w)
    have hEqualOnConstant : C i τ x = C j τ x := by
      apply ContinuousLinearMap.ext
      intro w
      have hRead : read i x (C i τ x w) = read i x (C j τ x w) := by
        calc
          _ = (show F from mfderiv I 𝓘(ℝ, F) (coord i τ) x w) +
              Matrix.toEuclideanLin (form i x w) (coord i τ x) := hValue i τ x hi hτ w
          _ = Matrix.toEuclideanLin (h i j x)
              ((show F from mfderiv I 𝓘(ℝ, F) (coord j τ) x w) +
                Matrix.toEuclideanLin (form j x w) (coord j τ x)) := hEq.2 x hx w
          _ = Matrix.toEuclideanLin (h i j x) (read j x (C j τ x w)) :=
            congrArg (fun f : F => Matrix.toEuclideanLin (h i j x) f) (hValue j τ x hj hτ w).symm
          _ = _ := (hCoord i j x hi hj (C j τ x w)).symm
      calc
        _ = (Z.localTriv i).symm x (read i x (C i τ x w)) :=
          ((Z.localTriv i).symm_apply_apply_mk hi (C i τ x w)).symm
        _ = (Z.localTriv i).symm x (read i x (C j τ x w)) :=
          congrArg ((Z.localTriv i).symm x) hRead
        _ = _ := (Z.localTriv i).symm_apply_apply_mk hi (C j τ x w)
    -- The difference of the two connections is tensorial at x.
    have hiCov : IsCovariantDerivativeOn F (C i) O := (hCov i).mono inter_subset_left
    have hjCov : IsCovariantDerivativeOn F (C j) O := (hCov j).mono inter_subset_right
    apply sub_eq_zero.mp
    calc
      C i σ x - C j σ x = hiCov.difference hjCov x (σ x) :=
        (hiCov.difference_apply hjCov hx hσ).symm
      _ = hiCov.difference hjCov x (τ x) :=
        congrArg (fun z : Z.Fiber x => hiCov.difference hjCov x z) hτx.symm
      _ = C i τ x - C j τ x := hiCov.difference_apply hjCov hx hτ
      _ = 0 := sub_eq_zero.mpr hEqualOnConstant
  obtain ⟨A, hASmooth, hLocal⟩ :=
    SameFundamentalSmoothCovariantDerivativeGlue.same_fundamental_smooth_covariant_derivative_glues
      X Z.Fiber ι Z.baseSet Z.indexAt C Z.isOpen_baseSet Z.mem_baseSet_at hCov hSmooth hAgree
  refine ⟨A, hASmooth, ?_⟩
  intro i σ x hx hσ w
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] Z.Fiber x => read i x (L w))
    (hLocal i σ x hx hσ)).trans (hValue i σ x hx hσ w)

run_cmd recordBoundary "SAME_FUNDAMENTAL_SMOOTH_CONNECTION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothConnectionFromCocycle
