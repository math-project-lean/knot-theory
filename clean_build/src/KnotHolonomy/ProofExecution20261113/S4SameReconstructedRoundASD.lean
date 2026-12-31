import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector
import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
import KnotHolonomy.ProofExecution20261113.S4StereographicRoundASD
import KnotHolonomy.ProofExecution20261113.S4SameReconstructedFundamentalGamma
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicGaugeCurvature
import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace KnotHolonomy.ProofExecution20261113.S4SameReconstructedRoundASD

universe v

open Set
open Filter
open Function
open Manifold
open Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology
open scoped ContDiff
open scoped Manifold
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped Bundle

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B557:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7ff046f0a2d0_B557_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B557" then
    IO.FS.withFile "B557_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem same_reconstructed_connection_round_asd_of_original_flat_curvature :
    let X := S4StereographicMetric.S4;
    let E := S4StereographicMetric.E4;
    let I := 𝓘(ℝ, E);
    let F := ASDSectors.SU2Model;
    let M := Matrix (Fin 2) (Fin 2) ℂ;
    ∀ (ι : Type v) (N : ASDSectors.NativeSU2Bundle.{0} X)
      (Z : VectorBundleCore ℝ X F ι) (sm : Z.IsContMDiff I ∞)
      (h : ι → ι → X → M)
      (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ)
      (A : CovariantDerivative I F N.Fiber)
      (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
      (hC : ∀ (f : X → ℂ) (σ : (x : X) → N.Fiber x),
        ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
        ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => Bundle.TotalSpace.mk' F x (σ x)) →
        ∀ (x : X) (v : TangentSpace I x),
          A (fun y => f y • σ y) x v =
            f x • A σ x v + (mvfderiv I f x v) • σ x),
      letI : Z.IsContMDiff I ∞ := sm;
      letI : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedAddCommGroup F);
      letI : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
        fun _ => inferInstanceAs (NormedSpace ℝ F);
      let form := fun (i : ι) (x : X) (u : TangentSpace I x) =>
        Matrix.of (fun j k : Fin 2 => a i j k x u);
      let coeff := fun (i : ι) (c : Bool) (j : Fin 4) (y : E) =>
        form i (S4StereographicMetric.sphereMap c y)
          (S4StereographicMetric.nativeTangent c y (S4StereographicMetric.basis j));
      let flatCurv := fun (i : ι) (c : Bool) (k : Fin 6) (y : E) =>
        let j := ASDGeometry.pairFirst k;
        let l := ASDGeometry.pairSecond k;
        fderiv ℝ (coeff i c l) y (S4StereographicMetric.basis j) -
          fderiv ℝ (coeff i c j) y (S4StereographicMetric.basis l) +
          coeff i c j y * coeff i c l y - coeff i c l y * coeff i c j y;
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
        (∀ (i : ι) (p : X), p ∈ Z.baseSet i →
          ∃ (c : Bool) (x : E), S4StereographicMetric.sphereMap c x = p ∧
            ∀ k : Fin 6, flatCurv i c k x + flatCurv i c (ASDGeometry.complementaryPair k) x = 0) →
        ∀ (a p : X) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet),
          S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt N A hA hC a p hp = 0 := by
  intro X E I F M ι N Z sm h a A hA hC
  let _ : Z.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  dsimp only
  intro AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hSameA hTransition hLocal
    hFlat center p hp
  have hNativeGamma :=
    S4SameReconstructedFundamentalGamma.same_native_fundamental_gamma_is_original_chart_form
      ι N Z sm h a A AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hSameA
      hTransition hLocal center
  let i := Z.indexAt center
  have hBase : (S4LocalTwistedCharts.fundamentalChart N center).baseSet = Z.baseSet i :=
    hNativeGamma.1
  have hpCore : p ∈ Z.baseSet i := hBase ▸ hp
  obtain ⟨c, x, hPoint, hFlatHere⟩ := hFlat i p hpCore
  subst p
  run_tac do
    liftM (recordBoundary "ACTUAL_NATIVE_CHART_AND_COEFFICIENT")
  let tangent (j : Fin 4) (y : E) : TangentSpace I (S4StereographicMetric.sphereMap c y) :=
    S4StereographicMetric.nativeTangent c y (S4StereographicMetric.basis j)
  let gamma (j : Fin 4) (y : E) : M :=
    S4FundamentalConnectionCoordinates.fundamentalGamma N A center
      (S4StereographicMetric.sphereMap c y) (tangent j y)
  let coeff (j : Fin 4) (y : E) : M :=
    Matrix.of (fun l r : Fin 2 => a i l r (S4StereographicMetric.sphereMap c y) (tangent j y))
  have hOpen : IsOpen (S4StereographicMetric.sphereMap c ⁻¹' Z.baseSet i) :=
    (Z.isOpen_baseSet i).preimage (S4StereographicMetric.sphereMap_smooth c ∞).continuous
  have hNeighborhood : (S4StereographicMetric.sphereMap c ⁻¹' Z.baseSet i) ∈ 𝓝 x :=
    hOpen.mem_nhds hpCore
  have hGerm (j : Fin 4) : gamma j =ᶠ[𝓝 x] coeff j :=
    Filter.eventuallyEq_of_mem hNeighborhood fun y hy =>
      hNativeGamma.2 (S4StereographicMetric.sphereMap c y) hy (tangent j y)
  have hDeriv (j : Fin 4) : fderiv ℝ (gamma j) x = fderiv ℝ (coeff j) x :=
    (hGerm j).fderiv_eq
  have hValue (j : Fin 4) : gamma j x = coeff j x := (hGerm j).eq_of_nhds
  let flat (k : Fin 6) : M :=
    let j := ASDGeometry.pairFirst k
    let l := ASDGeometry.pairSecond k
    fderiv ℝ (coeff l) x (S4StereographicMetric.basis j) -
      fderiv ℝ (coeff j) x (S4StereographicMetric.basis l) +
      coeff j x * coeff l x - coeff l x * coeff j x
  have hFlatPair (k : Fin 6) : flat k + flat (ASDGeometry.complementaryPair k) = 0 :=
    hFlatHere k
  let K := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC center
    (S4StereographicMetric.sphereMap c x) hp
  let w (k : Fin 6) :=
    exteriorPower.ιMulti ℝ 2 ![tangent (ASDGeometry.pairFirst k) x, tangent (ASDGeometry.pairSecond k) x]
  have hCartan :=
    S4NativeStereographicGaugeCurvature.original_native_gauge_curvature_in_stereographic_coordinates
      N A hA hC center c x hp
  have hCurvature (k : Fin 6) : K (w k) = flat k := by
    let j := ASDGeometry.pairFirst k
    let l := ASDGeometry.pairSecond k
    have hCalc := hCartan j l
    change K (w k) =
      fderiv ℝ (gamma l) x (S4StereographicMetric.basis j) -
        fderiv ℝ (gamma j) x (S4StereographicMetric.basis l) +
        gamma j x * gamma l x - gamma l x * gamma j x at hCalc
    rw [hDeriv l, hDeriv j, hValue j, hValue l] at hCalc
    exact hCalc
  run_tac do
    liftM (recordBoundary "ACTUAL_NATIVE_CARTAN_CURVATURE")
  apply (S4StereographicRoundASD.nativeRoundGaugeSelfDualAt_stereographic_iff
    N A hA hC center c x hp).mpr
  intro k
  change K (w k) + K (w (ASDGeometry.complementaryPair k)) = 0
  rw [hCurvature k, hCurvature (ASDGeometry.complementaryPair k)]
  exact hFlatPair k

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameReconstructedRoundASD





