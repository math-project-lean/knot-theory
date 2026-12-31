import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.SameFundamentalHermitianDeterminantTransitions
import KnotHolonomy.ProofExecution20261113.SameFundamentalSmoothNormAndDeterminant
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.NativeSU2BundleFromSameFundamentalCocycle

open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B544:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_025c696fef65_B544_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B544" then
    IO.FS.withFile "B544_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Model := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model

private abbrev ComplexBundleOn {X : Type} [TopologicalSpace X] {ι : Type v}
    (C : FiberBundleCore ι X Model) : Prop :=
  letI : TopologicalSpace C.TotalSpace := C.toTopologicalSpace
  letI : FiberBundle Model C.Fiber := C.fiberBundle
  letI : ∀ x, AddCommMonoid (C.Fiber x) := fun _ => inferInstanceAs (AddCommMonoid Model)
  letI : ∀ x, Module ℂ (C.Fiber x) := fun _ => inferInstanceAs (Module ℂ Model)
  VectorBundle ℂ Model C.Fiber

private theorem complexBundleOnRealCore {X : Type} [TopologicalSpace X] {ι : Type v}
    (Zℝ : VectorBundleCore ℝ X Model ι) (Zℂ : VectorBundleCore ℂ X Model ι)
    (h : Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore) :
    ∃ c : ComplexBundleOn Zℝ.toFiberBundleCore, HEq c Zℂ.vectorBundle := by
  let c₀ : ComplexBundleOn Zℂ.toFiberBundleCore := Zℂ.vectorBundle
  let hType := congrArg (fun C => ComplexBundleOn C) h.symm
  exact ⟨cast hType c₀, cast_heq hType c₀⟩

run_cmd recordBoundary "SAME_COMPLEX_ATLAS_TRANSPORT"


theorem same_fundamental_cocycle_builds_native_SU2_bundle :
  let E := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4;
let F := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model;
let M := Matrix (Fin 2) (Fin 2) ℂ;
∀ (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (ι : Type v) (U : ι → Set X) (indexAt : X → ι) (h : ι → ι → X → M),
  (∀ i, IsOpen (U i)) →
  (∀ x, x ∈ U (indexAt x)) →
  (∀ i x, x ∈ U i → h i i x = 1) →
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x * h j k x = h i k x) →
  (∀ i j (a b : Fin 2), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
    (fun x => h i j x a b) (U i ∩ U j)) →
  (∀ i j x, x ∈ U i → x ∈ U j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
  ∃ (Zℝ : VectorBundleCore ℝ X F ι) (Zℂ : VectorBundleCore ℂ X F ι),
    Zℝ.baseSet = U ∧ Zℂ.baseSet = U ∧
    Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
    (∀ i j x, Zℂ.coordChange i j x = (Matrix.toEuclideanLin (h j i x)).toContinuousLinearMap) ∧
    (∀ i j x, Zℝ.coordChange i j x = (Zℂ.coordChange i j x).restrictScalars ℝ) ∧
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧
    Zℝ.IsContMDiff 𝓘(ℝ, E) ∞    ∧ ∃ Δ : F [⋀^Fin 2]→L[ℂ] ℂ,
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
        (∀ x : X, HEq (N.determinant x) Δ) := by
  intro E F M X _ _ _ ι U indexAt h hOpen hAt hOne hComp hEntries hSU
  obtain ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, hSmooth,
      Δ, hDelta, hNonzero, hGram, hPres⟩ :=
    SameFundamentalHermitianDeterminantTransitions.same_fundamental_cores_preserve_hermitian_and_normalized_determinant
      X ι U indexAt h hOpen hAt hOne hComp hEntries hSU
  obtain ⟨hNormSmooth, hDetSmooth⟩ :=
    SameFundamentalSmoothNormAndDeterminant.same_smooth_bundle_norm_square_and_normalized_determinant_are_smooth
      X ι Zℝ Zℂ hSmooth Δ hCore hCoordℝ hDelta
      (fun i j x hi hj => hPres i j x (by rwa [← hBaseℝ]) (by rwa [← hBaseℝ]))
  obtain ⟨complexBundle, hComplex⟩ := complexBundleOnRealCore Zℝ Zℂ hCore
  have : Zℝ.IsContMDiff 𝓘(ℝ, E) ∞ := hSmooth
  let N : KnotHolonomy.FullContracts20261013.ASDSectors.NativeSU2Bundle.{0} X :=
    { Fiber := Zℝ.Fiber
      normedFiber := fun _ => inferInstanceAs (NormedAddCommGroup Model)
      hermitianFiber := fun _ => inferInstanceAs (InnerProductSpace ℂ Model)
      realNormedFiber := fun _ => inferInstanceAs (NormedSpace ℝ Model)
      scalarTower := fun _ => inferInstanceAs (IsScalarTower ℝ ℂ Model)
      totalTopology := Zℝ.toTopologicalSpace
      fiberBundle := Zℝ.fiberBundle
      complexVectorBundle := complexBundle
      realVectorBundle := Zℝ.vectorBundle
      smoothVectorBundle := inferInstanceAs (ContMDiffVectorBundle ∞ Model Zℝ.Fiber 𝓘(ℝ, E))
      normSquare_smooth := hNormSmooth
      determinant := fun _ => Δ
      determinant_nonzero := fun _ => hNonzero
      determinant_normalized := fun _ v w => hGram v w
      determinant_smooth := hDetSmooth }
  exact ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, hSmooth,
    Δ, hDelta, hNonzero, hGram, hPres,
    N, rfl, HEq.rfl, HEq.rfl, HEq.rfl, hComplex,
    fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl⟩

run_cmd recordBoundary "NATIVE_SU2_ON_SAME_FUNDAMENTAL_CORES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeSU2BundleFromSameFundamentalCocycle
