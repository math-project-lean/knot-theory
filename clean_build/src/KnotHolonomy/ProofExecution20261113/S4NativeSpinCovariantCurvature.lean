import KnotHolonomy.ProofExecution20261113.S4NativeGlobalCurvature
import KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantDerivativeSmooth

noncomputable section

open Set Function Filter Bundle Manifold Module Topology
open scoped BigOperators Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantCurvature

open KnotHolonomy.ProofExecution20261113

private abbrev S4 := S4NativeSpinBundles.S4
private abbrev H2 := S4NativeSpinBundles.H2
private abbrev H4 := S4NativeSpinBundles.H4
private abbrev NativePlus := S4NativeSpinBundles.NativePlus
private abbrev NativeMinus := S4NativeSpinBundles.NativeMinus
private abbrev SmoothField := S4NativeGlobalCurvature.SmoothField
private abbrev SecPlus := S4NativeGlobalCurvature.SecPlus
private abbrev SecMinus := S4NativeGlobalCurvature.SecMinus
private abbrev NativeVectorField := S4NativeGlobalCurvature.NativeVectorField

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B192:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e821aa226f2e_B192_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B192" then
    IO.FS.withFile "B192_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem plus_covariantAlong_smooth (Y : SmoothField) (s : SecPlus) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (S4NativeSpinCovariantDerivative.spinConnectionPlus (fun r : S4 => s r) q (Y q))) := by
  have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) Set.univ := by
    simpa using s.contMDiff.contMDiffOn
  have hHom := contMDiffOn_univ.mp
    (S4NativeSpinCovariantDerivativeSmooth.native_spin_hom_smooth.1 (fun q : S4 => s q) hsOn)
  exact hHom.clm_bundle_apply Y.contMDiff

run_cmd recordBoundary "PLUS_FIRST_SMOOTH_END"

theorem spinConnectionPlusCurvature_finite :
∀ (X Y : S4NativeGlobalCurvature.SmoothField)
  (s : S4NativeGlobalCurvature.SecPlus) (p : S4NativeSpinBundles.S4),
let D := S4NativeSpinCovariantDerivative.spinConnectionPlus;
let σ := fun q : S4NativeSpinBundles.S4 => s q;
let x := fun q : S4NativeSpinBundles.S4 => X q;
let y := fun q : S4NativeSpinBundles.S4 => Y q;
let bracket := VectorField.mlieBracket (𝓡 4) x y p;
let R : S4NativeSpinBundles.NativePlus p :=
  D (fun q : S4NativeSpinBundles.S4 => D σ q (Y q)) p (X p) -
  D (fun q : S4NativeSpinBundles.S4 => D σ q (X q)) p (Y p) - D σ p bracket;
(R : S4NativeSpinBundles.H4) =
  S4GrassmannConnection.act (S4ChiralCurvatureSelector.finiteCurvature p (X p) (Y p))
    (s p : S4NativeSpinBundles.H4) := by
  intro X Y s p
  dsimp only
  let x : NativeVectorField := fun q => X q
  let y : NativeVectorField := fun q => Y q
  let σ : (q : S4) → NativePlus q := fun q => s q
  let ψ : S4 → H4 := fun q => (s q : H4)
  let DX : (q : S4) → NativePlus q := fun q => S4NativeSpinCovariantDerivative.spinConnectionPlus σ q (X q)
  let DY : (q : S4) → NativePlus q := fun q => S4NativeSpinCovariantDerivative.spinConnectionPlus σ q (Y q)
  let bracket := VectorField.mlieBracket (𝓡 4) x y
  have hFirst (W : NativeVectorField) :
      (fun q => (S4NativeSpinCovariantDerivative.spinConnectionPlus σ q (W q) : H4)) = S4NativeGlobalCurvature.nativeCovariantAlong W ψ := by
    funext q
    exact S4NativeSpinCovariantDerivative.native_spin_local_agreement.1 σ q
      (s.contMDiff.mdifferentiableAt (by simp)) (W q)
  have hXY : (S4NativeSpinCovariantDerivative.spinConnectionPlus DY p (X p) : H4) =
      S4NativeGlobalCurvature.nativeCovariantAlong x (S4NativeGlobalCurvature.nativeCovariantAlong y ψ) p := by
    exact (S4NativeSpinCovariantDerivative.native_spin_local_agreement.1 DY p
      ((plus_covariantAlong_smooth Y s).mdifferentiableAt (by simp)) (X p)).trans
        (congrArg (S4GrassmannConnection.covariant p (X p)) (hFirst y))
  have hYX : (S4NativeSpinCovariantDerivative.spinConnectionPlus DX p (Y p) : H4) =
      S4NativeGlobalCurvature.nativeCovariantAlong y (S4NativeGlobalCurvature.nativeCovariantAlong x ψ) p := by
    exact (S4NativeSpinCovariantDerivative.native_spin_local_agreement.1 DX p
      ((plus_covariantAlong_smooth X s).mdifferentiableAt (by simp)) (Y p)).trans
        (congrArg (S4GrassmannConnection.covariant p (Y p)) (hFirst x))
  have hBracket : (S4NativeSpinCovariantDerivative.spinConnectionPlus σ p (bracket p) : H4) =
      S4NativeGlobalCurvature.nativeCovariantAlong bracket ψ p :=
    congrFun (hFirst bracket) p
  change ((S4NativeSpinCovariantDerivative.spinConnectionPlus DY p (X p) - S4NativeSpinCovariantDerivative.spinConnectionPlus DX p (Y p) -
    S4NativeSpinCovariantDerivative.spinConnectionPlus σ p (bracket p) : NativePlus p) : H4) = _
  calc
    _ = S4NativeGlobalCurvature.nativeCurvature x y ψ p := by
      simp only [Submodule.coe_sub, S4NativeGlobalCurvature.nativeCurvature, hXY, hYX, hBracket]
      rfl
    _ = _ := (S4NativeGlobalCurvature.native_chiral_curvature.1 X Y s p).2

run_cmd recordBoundary "PLUS_CURVATURE_END"

private theorem minus_covariantAlong_smooth (Y : SmoothField) (s : SecMinus) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (S4NativeSpinCovariantDerivative.spinConnectionMinus (fun r : S4 => s r) q (Y q))) := by
  have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) (∞ + 1)
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (s q)) Set.univ := by
    simpa using s.contMDiff.contMDiffOn
  have hHom := contMDiffOn_univ.mp
    (S4NativeSpinCovariantDerivativeSmooth.native_spin_hom_smooth.2 (fun q : S4 => s q) hsOn)
  exact hHom.clm_bundle_apply Y.contMDiff

run_cmd recordBoundary "MINUS_FIRST_SMOOTH_END"

theorem spinConnectionMinusCurvature_finite :
∀ (X Y : S4NativeGlobalCurvature.SmoothField)
  (s : S4NativeGlobalCurvature.SecMinus) (p : S4NativeSpinBundles.S4),
let D := S4NativeSpinCovariantDerivative.spinConnectionMinus;
let σ := fun q : S4NativeSpinBundles.S4 => s q;
let x := fun q : S4NativeSpinBundles.S4 => X q;
let y := fun q : S4NativeSpinBundles.S4 => Y q;
let bracket := VectorField.mlieBracket (𝓡 4) x y p;
let R : S4NativeSpinBundles.NativeMinus p :=
  D (fun q : S4NativeSpinBundles.S4 => D σ q (Y q)) p (X p) -
  D (fun q : S4NativeSpinBundles.S4 => D σ q (X q)) p (Y p) - D σ p bracket;
(R : S4NativeSpinBundles.H4) =
  S4GrassmannConnection.act (S4ChiralCurvatureSelector.finiteCurvature p (X p) (Y p))
    (s p : S4NativeSpinBundles.H4) := by
  intro X Y s p
  dsimp only
  let x : NativeVectorField := fun q => X q
  let y : NativeVectorField := fun q => Y q
  let σ : (q : S4) → NativeMinus q := fun q => s q
  let ψ : S4 → H4 := fun q => (s q : H4)
  let DX : (q : S4) → NativeMinus q := fun q => S4NativeSpinCovariantDerivative.spinConnectionMinus σ q (X q)
  let DY : (q : S4) → NativeMinus q := fun q => S4NativeSpinCovariantDerivative.spinConnectionMinus σ q (Y q)
  let bracket := VectorField.mlieBracket (𝓡 4) x y
  have hFirst (W : NativeVectorField) :
      (fun q => (S4NativeSpinCovariantDerivative.spinConnectionMinus σ q (W q) : H4)) = S4NativeGlobalCurvature.nativeCovariantAlong W ψ := by
    funext q
    exact S4NativeSpinCovariantDerivative.native_spin_local_agreement.2 σ q
      (s.contMDiff.mdifferentiableAt (by simp)) (W q)
  have hXY : (S4NativeSpinCovariantDerivative.spinConnectionMinus DY p (X p) : H4) =
      S4NativeGlobalCurvature.nativeCovariantAlong x (S4NativeGlobalCurvature.nativeCovariantAlong y ψ) p := by
    exact (S4NativeSpinCovariantDerivative.native_spin_local_agreement.2 DY p
      ((minus_covariantAlong_smooth Y s).mdifferentiableAt (by simp)) (X p)).trans
        (congrArg (S4GrassmannConnection.covariant p (X p)) (hFirst y))
  have hYX : (S4NativeSpinCovariantDerivative.spinConnectionMinus DX p (Y p) : H4) =
      S4NativeGlobalCurvature.nativeCovariantAlong y (S4NativeGlobalCurvature.nativeCovariantAlong x ψ) p := by
    exact (S4NativeSpinCovariantDerivative.native_spin_local_agreement.2 DX p
      ((minus_covariantAlong_smooth X s).mdifferentiableAt (by simp)) (Y p)).trans
        (congrArg (S4GrassmannConnection.covariant p (Y p)) (hFirst x))
  have hBracket : (S4NativeSpinCovariantDerivative.spinConnectionMinus σ p (bracket p) : H4) =
      S4NativeGlobalCurvature.nativeCovariantAlong bracket ψ p :=
    congrFun (hFirst bracket) p
  change ((S4NativeSpinCovariantDerivative.spinConnectionMinus DY p (X p) - S4NativeSpinCovariantDerivative.spinConnectionMinus DX p (Y p) -
    S4NativeSpinCovariantDerivative.spinConnectionMinus σ p (bracket p) : NativeMinus p) : H4) = _
  calc
    _ = S4NativeGlobalCurvature.nativeCurvature x y ψ p := by
      simp only [Submodule.coe_sub, S4NativeGlobalCurvature.nativeCurvature, hXY, hYX, hBracket]
      rfl
    _ = _ := (S4NativeGlobalCurvature.native_chiral_curvature.2 X Y s p).2

run_cmd recordBoundary "MINUS_CURVATURE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSpinCovariantCurvature
