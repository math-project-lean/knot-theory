import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.NativeSU2BundleFromSameFundamentalCocycle
import KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothConnectionFromCocycle
import KnotHolonomy.ProofExecution20261113.SameFundamentalComplexCovariantLeibniz
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.NativeSU2ConnectionFromSameFundamentalCocycle

open Set Filter Manifold Bundle
open scoped _root_.Topology Manifold ContDiff Matrix.Norms.Operator InnerProductSpace

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B552:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e26d96ecc966_B552_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B552" then
    IO.FS.withFile "B552_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev BaseModel := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev FiberModel := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model

private structure ConnectionContext (X : Type) [TopologicalSpace X] where
  fiber : X → Type
  [normed : ∀ x, NormedAddCommGroup (fiber x)]
  [realNormed : ∀ x, NormedSpace ℝ (fiber x)]
  [hermitian : ∀ x, InnerProductSpace ℂ (fiber x)]
  [totalTopology : TopologicalSpace (TotalSpace FiberModel fiber)]
  [fiberBundle : FiberBundle FiberModel fiber]
  [realBundle : VectorBundle ℝ FiberModel fiber]

private theorem family_heq {X : Type} {P Q : X → Type}
    (f : ∀ x, P x) (g : ∀ x, Q x) (h : ∀ x, HEq (f x) (g x)) : HEq f g := by
  have hTypes : P = Q := funext fun x => type_eq_of_heq (h x)
  subst Q
  exact heq_of_eq (funext fun x => eq_of_heq (h x))

private theorem context_eq {X : Type} [TopologicalSpace X] (C D : ConnectionContext X)
    (hFiber : C.fiber = D.fiber) (hNormed : HEq C.normed D.normed)
    (hReal : HEq C.realNormed D.realNormed) (hHermitian : HEq C.hermitian D.hermitian)
    (hTopology : HEq C.totalTopology D.totalTopology)
    (hAtlas : HEq C.fiberBundle D.fiberBundle) : C = D := by
  cases C
  cases D
  cases hFiber
  cases hNormed
  cases hReal
  cases hHermitian
  cases hTopology
  cases hAtlas
  rfl

private abbrev ConnectionContext.Connection {X : Type} [TopologicalSpace X]
    [ChartedSpace BaseModel X] (C : ConnectionContext X) :=
  letI := C.normed
  letI := C.realNormed
  letI := C.totalTopology
  letI := C.fiberBundle
  CovariantDerivative 𝓘(ℝ, BaseModel) FiberModel C.fiber

private abbrev ConnectionContext.Smooth {X : Type} [TopologicalSpace X]
    [ChartedSpace BaseModel X] [IsManifold 𝓘(ℝ, BaseModel) ∞ X]
    (C : ConnectionContext X) (A : C.Connection) : Prop :=
  letI := C.normed
  letI := C.realNormed
  letI := C.totalTopology
  letI := C.fiberBundle
  letI := C.realBundle
  CovariantDerivative.ContMDiffCovariantDerivative A ∞

private abbrev ConnectionContext.ComplexLeibniz {X : Type} [TopologicalSpace X]
    [ChartedSpace BaseModel X] (C : ConnectionContext X) (A : C.Connection) : Prop :=
  letI := C.normed
  letI := C.realNormed
  letI := C.hermitian
  letI := C.totalTopology
  letI := C.fiberBundle
  ∀ (f : X → ℂ) (σ : (x : X) → C.fiber x),
    ContMDiff 𝓘(ℝ, BaseModel) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff 𝓘(ℝ, BaseModel) (𝓘(ℝ, BaseModel).prod 𝓘(ℝ, FiberModel)) ∞
      (fun x => Bundle.TotalSpace.mk' FiberModel x (σ x)) →
    ∀ (x : X) (v : TangentSpace 𝓘(ℝ, BaseModel) x),
      A (fun y => f y • σ y) x v =
        f x • A σ x v + (mvfderiv 𝓘(ℝ, BaseModel) f x v) • σ x

private theorem transport_connection {X : Type} [TopologicalSpace X]
    [ChartedSpace BaseModel X] [IsManifold 𝓘(ℝ, BaseModel) ∞ X]
    (C D : ConnectionContext X) (h : C = D) (A : D.Connection)
    (hSmooth : D.Smooth A) (hLeibniz : D.ComplexLeibniz A) :
    ∃ B : C.Connection, HEq B A ∧ C.Smooth B ∧ C.ComplexLeibniz B := by
  subst C
  exact ⟨A, HEq.rfl, hSmooth, hLeibniz⟩

run_cmd recordBoundary "DEPENDENT_CONNECTION_TRANSPORT"


theorem same_fundamental_cocycle_builds_native_SU2_connection :
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4;
let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model;
let M := Matrix (Fin 2) (Fin 2) ℂ;
∀ (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (ι : Type v) (U : ι → Set X) (indexAt : X → ι) (h : ι → ι → X → M)
  (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ),
  (∀ i, IsOpen (U i)) →
  (∀ x, x ∈ U (indexAt x)) →
  (∀ i x, x ∈ U i → h i i x = 1) →
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x) →
  (∀ i j (a b : Fin 2), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
    (fun x => h i j x a b) (U i ∩ U j)) →
  (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
  let I := 𝓘(ℝ, E);
  let form := fun (i : ι) (x : X) (v : TangentSpace I x) =>
    Matrix.of (fun j k : Fin 2 => a i j k x v);
  (∀ (i : ι) (j k : Fin 2), ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
    (fun x : X => (⟨x, a i j k x⟩ :
      Bundle.TotalSpace (E →L[ℝ] ℂ) (fun x : X => TangentSpace I x →L[ℝ] ℂ))) (U i)) →
  (∀ (i j : ι) (x : X), x ∈ U i → x ∈ U j → ∀ v : TangentSpace I x,
    Matrix.of (fun l r : Fin 2 =>
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (fun q => h i j q l r) x v)) =
      h i j x * form j x v - form i x v * h i j x) →
  ∃ (Zℝ : VectorBundleCore ℝ X F ι) (Zℂ : VectorBundleCore ℂ X F ι),
    Zℝ.baseSet = U ∧ Zℂ.baseSet = U ∧
    Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
    (∀ i j x, Zℂ.coordChange i j x = (Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap) ∧
    (∀ i j x, Zℝ.coordChange i j x = (Zℂ.coordChange i j x).restrictScalars ℝ) ∧
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
    ∃ sm : Zℝ.IsContMDiff 𝓘(ℝ, E) ∞, ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
      (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
      Δ ≠ 0 ∧
      (∀ v w : F, ‖Δ ![v,w]‖ ^ 2 =
        ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → ∀ v w : F,
        inner ℂ (Zℂ.coordChange i j x v) (Zℂ.coordChange i j x w) = inner ℂ v w ∧
        Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w])
      ∧ ∃ N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} X,
        N.Fiber = Zℝ.Fiber ∧
        HEq N.totalTopology Zℝ.toTopologicalSpace ∧
        HEq N.fiberBundle Zℝ.fiberBundle ∧
        HEq N.realVectorBundle Zℝ.vectorBundle ∧
        HEq N.complexVectorBundle Zℂ.vectorBundle ∧
        (∀ x : X, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) ∧
        (∀ x : X, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) ∧
        (∀ x : X, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) ∧
        (∀ x : X, HEq (N.determinant x) Δ) ∧
        ∃ A : CovariantDerivative I F N.Fiber,
          CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
          (∀ (f : X → ℂ) (σ : (x : X) → N.Fiber x),
            ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
            ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
              (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
            ∀ (x : X) (v : TangentSpace I x),
              A (fun y => f y • σ y) x v =
                f x • A σ x v + (mvfderiv I f x v) • σ x) ∧
          (letI : Zℝ.IsContMDiff I ∞ := sm;
           letI : ∀ x : X, NormedAddCommGroup (Zℝ.Fiber x) :=
             fun _ => inferInstanceAs (NormedAddCommGroup F);
           letI : ∀ x : X, NormedSpace ℝ (Zℝ.Fiber x) :=
             fun _ => inferInstanceAs (NormedSpace ℝ F);
           ∃ AZ : CovariantDerivative I F Zℝ.Fiber,
             HEq A AZ ∧
             CovariantDerivative.ContMDiffCovariantDerivative AZ ∞ ∧
             ∀ (i : ι) (σ : (x : X) → Zℝ.Fiber x) (x : X), x ∈ U i →
               MDifferentiableAt I (I.prod 𝓘(ℝ, F))
                 (fun y : X => (⟨y, σ y⟩ : Zℝ.TotalSpace)) x →
               ∀ v : TangentSpace I x,
                 ((Zℝ.localTriv i) (⟨x, AZ σ x v⟩ : Zℝ.TotalSpace)).2 =
                   (show F from mfderiv I 𝓘(ℝ, F)
                     (fun y : X => ((Zℝ.localTriv i) (⟨y, σ y⟩ : Zℝ.TotalSpace)).2) x v) +
                   Matrix.toEuclideanLin (form i x v)
                     (((Zℝ.localTriv i) (⟨x, σ x⟩ : Zℝ.TotalSpace)).2)) := by
  intro E F M X _ _ _ ι U indexAt h a hOpen hAt hOne hComp hEntries hSU I form hForms hOverlap
  obtain ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, sm,
      Δ, hDelta, hNonzero, hGram, hPres, N, hFiber, hTopo, hAtlas, hRealBundle,
      hComplexBundle, hNormed, hHermitian, hRealNormed, hDetValue⟩ :=
    NativeSU2BundleFromSameFundamentalCocycle.same_fundamental_cocycle_builds_native_SU2_bundle
      X ι U indexAt h hOpen hAt hOne hComp hEntries hSU
  let _ : Zℝ.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  let _ : ∀ x : X, InnerProductSpace ℂ (Zℝ.Fiber x) :=
    fun _ => inferInstanceAs (InnerProductSpace ℂ F)
  have hChange (i j : ι) (x : X) (v : F) :
      Zℝ.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v := by
    rw [hCoordℝ i j x, hCoordℂ i j x]
    rfl
  obtain ⟨AZ, hAZSmooth, hAZChart⟩ :=
    SameFundamentalSmoothConnectionFromCocycle.same_fundamental_cocycle_gives_true_smooth_connection
      X ι Zℝ sm h a hChange
      (fun i j k => by simpa only [hBaseℝ] using hForms i j k)
      (fun i j l r => by simpa only [hBaseℝ] using hEntries i j l r)
      (fun i j x hi hj => hOverlap i j x (by rwa [← hBaseℝ]) (by rwa [← hBaseℝ]))
  have hAZLeibniz :=
    SameFundamentalComplexCovariantLeibniz.same_fundamental_chart_connection_has_complex_leibniz
      X ι Zℝ sm h a AZ hChange hAZChart
  let ZContext : ConnectionContext X :=
    { fiber := Zℝ.Fiber
      normed := fun _ => inferInstanceAs (NormedAddCommGroup F)
      realNormed := fun _ => inferInstanceAs (NormedSpace ℝ F)
      hermitian := fun _ => inferInstanceAs (InnerProductSpace ℂ F)
      totalTopology := Zℝ.toTopologicalSpace
      fiberBundle := Zℝ.fiberBundle
      realBundle := Zℝ.vectorBundle }
  let NContext : ConnectionContext X :=
    { fiber := N.Fiber
      normed := N.normedFiber
      realNormed := N.realNormedFiber
      hermitian := N.hermitianFiber
      totalTopology := N.totalTopology
      fiberBundle := N.fiberBundle
      realBundle := N.realVectorBundle }
  have hContexts : NContext = ZContext :=
    context_eq NContext ZContext hFiber
      (family_heq _ _ hNormed) (family_heq _ _ hRealNormed) (family_heq _ _ hHermitian)
      hTopo hAtlas
  have hAZGlobal : ZContext.ComplexLeibniz AZ := by
    intro f σ hf hσ x v
    exact hAZLeibniz f σ x ((hf x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) v
  obtain ⟨A, hSame, hASmooth, hAComplex⟩ :=
    transport_connection NContext ZContext hContexts AZ hAZSmooth hAZGlobal
  refine ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, sm,
      Δ, hDelta, hNonzero, hGram, hPres, N, hFiber, hTopo, hAtlas, hRealBundle, hComplexBundle,
      hNormed, hHermitian, hRealNormed, hDetValue, A, hASmooth, hAComplex,
      AZ, hSame, hAZSmooth, ?_⟩
  intro i σ x hx hσ v
  exact hAZChart i σ x (by rwa [hBaseℝ]) hσ v

run_cmd recordBoundary "SAME_NATIVE_CONNECTION_SMOOTH_COMPLEX_LEIBNIZ"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeSU2ConnectionFromSameFundamentalCocycle
