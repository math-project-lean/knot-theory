import KnotHolonomy.ProofExecution20261113.SameFundamentalConnectionPreservesSU2
import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Normed.Module.Alternating.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeFundamentalConnectionPreservesSU2

open Set Filter Function Manifold Bundle KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Matrix.Norms.Operator InnerProductSpace

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B556:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ee7649d28085_B556_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B556" then
    IO.FS.withFile "B556_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem same_native_fundamental_connection_preserves_hermitian_and_determinant :
  let X := S4StereographicMetric.S4;
let E := S4StereographicMetric.E4;
let I := 𝓘(ℝ, E);
let F := ASDSectors.SU2Model;
let M := Matrix (Fin 2) (Fin 2) ℂ;
∀ (ι : Type v) (N : ASDSectors.NativeSU2Bundle.{0} X)
  (Z : VectorBundleCore ℝ X F ι) (sm : Z.IsContMDiff I ∞)
  (h : ι → ι → X → M)
  (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ)
  (Δ : F [⋀^Fin 2]→L[ℂ] ℂ)
  (A : CovariantDerivative I F N.Fiber),
  letI : Z.IsContMDiff I ∞ := sm;
  letI : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F);
  letI : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F);
  let form := fun (i : ι) (x : X) (u : TangentSpace I x) =>
    Matrix.of (fun j k : Fin 2 => a i j k x u);
  ∀ AZ : CovariantDerivative I F Z.Fiber,
    N.Fiber = Z.Fiber →
    HEq N.totalTopology Z.toTopologicalSpace →
    HEq N.fiberBundle Z.fiberBundle →
    HEq N.realVectorBundle Z.vectorBundle →
    (∀ x : X, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup F)) →
    (∀ x : X, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ F)) →
    (∀ x : X, HEq (N.realNormedFiber x) (inferInstance : NormedSpace ℝ F)) →
    HEq A AZ →
    (∀ i j x (v : F), Z.coordChange i j x v = Matrix.toEuclideanLin (h j i x) v) →
    (∀ (i : ι) (σ : (x : X) → Z.Fiber x) (x : X), x ∈ Z.baseSet i →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x →
      ∀ u : TangentSpace I x,
        ((Z.localTriv i) (⟨x, AZ σ x u⟩ : Z.TotalSpace)).2 =
          (show F from mfderiv I 𝓘(ℝ, F)
            (fun y : X => ((Z.localTriv i) (⟨y, σ y⟩ : Z.TotalSpace)).2) x u) +
          Matrix.toEuclideanLin (form i x u)
            (((Z.localTriv i) (⟨x, σ x⟩ : Z.TotalSpace)).2)) →
    (∀ x : X, HEq (N.determinant x) Δ) →
    (∀ v w : F, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) →
    (∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j →
      h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ (i : ι) (x : X), x ∈ Z.baseSet i → ∀ u : TangentSpace I x,
      (form i x u).conjTranspose + form i x u = 0 ∧ Matrix.trace (form i x u) = 0) →
    ∀ (σ τ : (x : X) → N.Fiber x),
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => Bundle.TotalSpace.mk' F y (σ y)) →
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => Bundle.TotalSpace.mk' F y (τ y)) →
      ∀ (x : X) (u : TangentSpace I x),
        (mvfderiv I (fun y => inner ℂ (σ y) (τ y)) x u =
          inner ℂ (A σ x u) (τ x) + inner ℂ (σ x) (A τ x u)) ∧
        (mvfderiv I (fun y => N.determinant y ![σ y, τ y]) x u =
          N.determinant x ![A σ x u, τ x] + N.determinant x ![σ x, A τ x u]) := by
  intro X E I F M ι N Z sm h a Δ A
  let _ : Z.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  let _ : ∀ x : X, InnerProductSpace ℂ (Z.Fiber x) :=
    fun _ => inferInstanceAs (InnerProductSpace ℂ F)
  dsimp only
  intro AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hA hCoord hLocal
    hDetValue hDelta hSU hLie
  rcases N with @⟨V, nNorm, nHerm, nRealNorm, nTower, nTopology, nBundle, nComplex, nReal,
    nSmooth, nNormSmooth, nDet, nDetNonzero, nDetNorm, nDetSmooth⟩
  dsimp only at hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hA hDetValue
  subst V
  have hNormFamily : nNorm = (fun _ : X => inferInstanceAs (NormedAddCommGroup F)) :=
    funext fun x => eq_of_heq (hNorm x)
  subst nNorm
  have hRealNormFamily : nRealNorm = (fun _ : X => inferInstanceAs (NormedSpace ℝ F)) :=
    funext fun x => eq_of_heq (hRealNorm x)
  subst nRealNorm
  have hHermitianFamily : nHerm = (fun _ : X => inferInstanceAs (InnerProductSpace ℂ F)) :=
    funext fun x => eq_of_heq (hHerm x)
  subst nHerm
  have hTop : nTopology = Z.toTopologicalSpace := eq_of_heq hTopology
  subst nTopology
  have hFib : nBundle = Z.fiberBundle := eq_of_heq hBundle
  subst nBundle
  have hRealBundle : nReal = Z.vectorBundle := eq_of_heq hReal
  subst nReal
  have hSameConnection : A = AZ := eq_of_heq hA
  subst A
  have hD (y : X) : nDet y = Δ := eq_of_heq (hDetValue y)
  intro σ τ hσ hτ x u
  have hσDiff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x :=
    (hσ x).mdifferentiableAt (by simp)
  have hτDiff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y : X => (⟨y, τ y⟩ : Z.TotalSpace)) x :=
    (hτ x).mdifferentiableAt (by simp)
  obtain ⟨hInner, hDet⟩ :=
    SameFundamentalConnectionPreservesSU2.same_fundamental_connection_preserves_hermitian_and_determinant
      X ι Z sm h a Δ AZ hCoord hLocal hDelta hSU hLie σ τ x hσDiff hτDiff u
  refine ⟨hInner, ?_⟩
  change mvfderiv I (fun y => nDet y ![σ y, τ y]) x u =
    nDet x ![AZ σ x u, τ x] + nDet x ![σ x, AZ τ x u]
  have hDetFamily : nDet = (fun _ : X => Δ) := funext hD
  rw [hDetFamily]
  exact hDet

run_cmd recordBoundary "SAME_NATIVE_CONNECTION_HERMITIAN_AND_DETERMINANT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeFundamentalConnectionPreservesSU2
