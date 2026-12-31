import KnotHolonomy.ProofExecution20261113.SameFundamentalCovariantDerivativeOverlap
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameFundamentalDeckLiftPreservesConnection

open Set Filter Function Manifold Bundle
open scoped Topology ContDiff Manifold Matrix.Norms.Operator

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B559:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_87f5ac8af1d7_B559_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B559" then
    IO.FS.withFile "B559_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def assemble :
    (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (show (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
    { toFun := fun a => Matrix.of a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

private theorem push_total_eq {X : Type u} {G : Type w} [Group G] [MulAction G X]
    (Z : X → Type) {F : Type} (g : G) (v : F)
    (pack : X → F → Bundle.TotalSpace F Z) (x : X) :
    pack x v = pack (g • (g⁻¹ • x)) v :=
  congrArg (fun y : X => pack y v) (smul_inv_smul g x).symm

run_cmd recordBoundary "ORIGINAL_DECK_AND_MATRIX_INPUTS"


theorem same_fundamental_deck_lift_intertwines_original_connection :
  let E := EuclideanSpace ℝ (Fin 4);
let I₀ := 𝓘(ℝ, E);
let F := EuclideanSpace ℂ (Fin 2);
let M := Matrix (Fin 2) (Fin 2) ℂ;
∀ (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I₀ ∞ X]
  (I : Type v) (G : Type w) [Group G] [MulAction G X] [MulAction G I]
  (Zℝ : VectorBundleCore ℝ X F I) (Zℂ : VectorBundleCore ℂ X F I)
  (sm : Zℝ.IsContMDiff I₀ ∞)
  (k : G → I → X → M)
  (a : I → Fin 2 → Fin 2 → (x : X) → TangentSpace I₀ x →L[ℝ] ℂ)
  (D : (g : G) → (x : X) → Zℂ.Fiber x →L[ℂ] Zℂ.Fiber (g • x)),
  letI : Zℝ.IsContMDiff I₀ ∞ := sm;
  letI : ∀ x : X, NormedAddCommGroup (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F);
  letI : ∀ x : X, NormedSpace ℝ (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F);
  let form := fun (i : I) (x : X) (v : TangentSpace I₀ x) =>
    Matrix.of (fun j l : Fin 2 => a i j l x v);
  let base := fun (g : G) (x : X) => g • x;
  let lift := fun (g : G) (x : X) (v : F) => (show F from D g x v);
  let total := fun (g : G) (p : Zℝ.TotalSpace) =>
    (⟨base g p.1, lift g p.1 p.2⟩ : Zℝ.TotalSpace);
  let coord := fun (i : I) (σ : (x : X) → Zℝ.Fiber x) (x : X) =>
    ((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2;
  let push := fun (g : G) (σ : (x : X) → Zℝ.Fiber x) (x : X) =>
    (show Zℝ.Fiber x from lift g (base g⁻¹ x) (σ (base g⁻¹ x)));
  ∀ C : CovariantDerivative I₀ F Zℝ.Fiber,
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore →
    (∀ g i x, x ∈ Zℝ.baseSet i → base g x ∈ Zℝ.baseSet (g • i)) →
    (∀ g : G, ContMDiff I₀ I₀ ∞ (base g)) →
    (∀ g : G, ContMDiff (I₀.prod 𝓘(ℝ, F)) (I₀.prod 𝓘(ℝ, F)) ∞ (total g)) →
    (∀ (g : G) (i : I) (x : X) (v : F), x ∈ Zℝ.baseSet i →
      ((Zℝ.localTriv (g • i)) (total g ⟨x,v⟩)).2 =
        Matrix.toEuclideanLin (k g i x) ((Zℝ.localTriv i ⟨x,v⟩).2)) →
    (∀ (g : G) (i : I) (j l : Fin 2),
      ContMDiffOn I₀ 𝓘(ℝ, ℂ) ∞ (fun x => k g i x j l) (Zℝ.baseSet i)) →
    (∀ (g : G) (i : I) (x : X), x ∈ Zℝ.baseSet i → ∀ v : TangentSpace I₀ x,
      Matrix.of (fun j l : Fin 2 =>
        (show ℂ from mfderiv I₀ 𝓘(ℝ, ℂ) (fun q => k g i q j l) x v)) =
        k g i x * form i x v -
          form (g • i) (base g x) (mfderiv I₀ I₀ (base g) x v) * k g i x) →
    (∀ (i : I) (σ : (x : X) → Zℝ.Fiber x) (x : X), x ∈ Zℝ.baseSet i →
      MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
      ∀ v : TangentSpace I₀ x,
        ((Zℝ.localTriv i) (⟨x, C σ x v⟩ : Zℝ.TotalSpace)).2 =
          (show F from mfderiv I₀ 𝓘(ℝ, F) (coord i σ) x v) +
          Matrix.toEuclideanLin (form i x v) (coord i σ x)) →
    ∀ (g : G) (σ : (x : X) → Zℝ.Fiber x),
      ContMDiff I₀ (I₀.prod 𝓘(ℝ, F)) ∞ (fun x => (⟨x, σ x⟩ : Zℝ.TotalSpace)) →
      ContMDiff I₀ (I₀.prod 𝓘(ℝ, F)) ∞ (fun x => (⟨x, push g σ x⟩ : Zℝ.TotalSpace)) ∧
      ∀ (x : X) (v : TangentSpace I₀ x),
        C (push g σ) (base g x) (mfderiv I₀ I₀ (base g) x v) = lift g x (C σ x v) := by
  intro E I₀ F M X _ _ _ I G _ _ _ Zℝ Zℂ sm k a D
  let _ : Zℝ.IsContMDiff I₀ ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  dsimp only
  intro C _hShared hMove hBase hTotal hDeck hEntries hK hChart g σ hσ
  let base (d : G) (y : X) : X := d • y
  let lift (d : G) (y : X) (s : F) : F := D d y s
  let total (d : G) (p : Zℝ.TotalSpace) : Zℝ.TotalSpace := ⟨base d p.1, lift d p.1 p.2⟩
  let push (d : G) (s : (y : X) → Zℝ.Fiber y) (y : X) : Zℝ.Fiber y :=
    lift d (base d⁻¹ y) (s (base d⁻¹ y))
  let sectionTotal (s : (y : X) → Zℝ.Fiber y) (y : X) : Zℝ.TotalSpace := ⟨y, s y⟩
  let coord (j : I) (s : (y : X) → Zℝ.Fiber y) (y : X) : F :=
    (Zℝ.localTriv j (sectionTotal s y)).2
  let form (j : I) (y : X) (d : TangentSpace I₀ y) : M :=
    Matrix.of (fun l r => a j l r y d)
  have hPushFormula : sectionTotal (push g σ) = total g ∘ (sectionTotal σ ∘ base g⁻¹) := by
    funext y
    exact push_total_eq Zℝ.Fiber g (lift g (base g⁻¹ y) (σ (base g⁻¹ y)))
      (fun q s => (⟨q, s⟩ : Zℝ.TotalSpace)) y
  have hPush : ContMDiff I₀ (I₀.prod 𝓘(ℝ, F)) ∞ (sectionTotal (push g σ)) := by
    rw [hPushFormula]
    exact (hTotal g).comp (hσ.comp (hBase g⁻¹))
  refine ⟨hPush, ?_⟩
  intro x v
  let i := Zℝ.indexAt x
  let O := Zℝ.baseSet i
  let j := g • i
  have hx : x ∈ O := Zℝ.mem_baseSet_at x
  have hO : IsOpen O := Zℝ.isOpen_baseSet i
  have hx' : base g x ∈ Zℝ.baseSet j := hMove g i x hx
  let _ : MemTrivializationAtlas (Zℝ.localTriv i) := ⟨⟨i, rfl⟩⟩
  let _ : MemTrivializationAtlas (Zℝ.localTriv j) := ⟨⟨j, rfl⟩⟩
  let sR : X → F := coord i σ
  let t : X → F := coord j (push g σ)
  let sL : X → F := t ∘ base g
  let AR (y : X) : TangentSpace I₀ y →L[ℝ] M :=
    assemble.comp (ContinuousLinearMap.pi (fun l => ContinuousLinearMap.pi (fun r => a i l r y)))
  let AL (y : X) : TangentSpace I₀ y →L[ℝ] M :=
    (assemble.comp (ContinuousLinearMap.pi (fun l =>
      ContinuousLinearMap.pi (fun r => a j l r (base g y))))).comp
      (mfderiv I₀ I₀ (base g) y)
  have hSRDiff (y : X) (hy : y ∈ O) : MDifferentiableAt I₀ 𝓘(ℝ, F) sR y :=
    ((Zℝ.localTriv i).mdifferentiableAt_section_iff I₀ σ hy).mp
      ((hσ y).mdifferentiableAt (by simp))
  have hShiftFormula (y : X) (hy : y ∈ O) :
      sL y = Matrix.toEuclideanLin (k g i y) (sR y) := by
    have hp : push g σ (base g y) = lift g y (σ y) := by
      change lift g (g⁻¹ • g • y) (σ (g⁻¹ • g • y)) = lift g y (σ y)
      rw [inv_smul_smul]
    change (Zℝ.localTriv j (⟨base g y, push g σ (base g y)⟩ : Zℝ.TotalSpace)).2 = _
    rw [hp]
    exact hDeck g i y (σ y) hy
  have hOverlap :=
    SameFundamentalCovariantDerivativeOverlap.same_fundamental_transition_equation_gives_covariant_overlap
      X O (k g i) AL AR sL sR hO
      (fun l r y hy => ((hEntries g i l r).contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp))
      hSRDiff hShiftFormula (fun y hy d => hK g i y hy d)
  have hσDiff : MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, F)) (sectionTotal σ) x :=
    (hσ x).mdifferentiableAt (by simp)
  have hPushDiff : MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, F))
      (sectionTotal (push g σ)) (base g x) :=
    (hPush (base g x)).mdifferentiableAt (by simp)
  have htDiff : MDifferentiableAt I₀ 𝓘(ℝ, F) t (base g x) :=
    ((Zℝ.localTriv j).mdifferentiableAt_section_iff I₀ (push g σ) hx').mp hPushDiff
  have hChain :
      mfderiv I₀ 𝓘(ℝ, F) sL x v =
        mfderiv I₀ 𝓘(ℝ, F) t (base g x) (mfderiv I₀ I₀ (base g) x v) :=
    mfderiv_comp_apply x htDiff ((hBase g x).mdifferentiableAt (by simp)) v
  let pL : Zℝ.TotalSpace :=
    ⟨base g x, C (push g σ) (base g x) (mfderiv I₀ I₀ (base g) x v)⟩
  let pR : Zℝ.TotalSpace := total g ⟨x, C σ x v⟩
  have hSourceRead :
      (Zℝ.localTriv i (⟨x, C σ x v⟩ : Zℝ.TotalSpace)).2 =
        (show F from mfderiv I₀ 𝓘(ℝ, F) sR x v) +
          Matrix.toEuclideanLin (AR x v) (sR x) :=
    hChart i σ x hx hσDiff v
  have hTargetRead :
      (Zℝ.localTriv j pL).2 =
        (show F from mfderiv I₀ 𝓘(ℝ, F) sL x v) +
          Matrix.toEuclideanLin (AL x v) (sL x) := by
    rw [hChain]
    exact hChart j (push g σ) (base g x) hx' hPushDiff (mfderiv I₀ I₀ (base g) x v)
  have hImages : Zℝ.localTriv j pL = Zℝ.localTriv j pR := by
    refine Prod.ext rfl ?_
    rw [hTargetRead, hOverlap.2 x hx v, ← hSourceRead]
    exact (hDeck g i x (C σ x v) hx).symm
  have hpL : pL ∈ (Zℝ.localTriv j).source := (Zℝ.mem_localTriv_source j pL).2 hx'
  have hpR : pR ∈ (Zℝ.localTriv j).source := (Zℝ.mem_localTriv_source j pR).2 hx'
  have hPoints : pL = pR := (Zℝ.localTriv j).toOpenPartialHomeomorph.injOn hpL hpR hImages
  exact congrArg (fun p : Zℝ.TotalSpace => (show F from p.2)) hPoints

run_cmd recordBoundary "SAME_DECK_CONNECTION_OVERLAP_AND_CHAIN_RULE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameFundamentalDeckLiftPreservesConnection
