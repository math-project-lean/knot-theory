import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.ProofExecution20261113.S4FundamentalConnectionCoordinates
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4SameReconstructedFundamentalGamma

open Set Filter Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff Matrix.Norms.Operator

universe v

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B553:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem basis_action_entry (a : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (Matrix.toEuclideanLin a ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) i = a i j := by
  rw [EuclideanSpace.basisFun_apply]
  change (a.mulVec (Pi.single j 1)) i = a i j
  exact congrFun (Matrix.mulVec_single_one a j) i

run_cmd recordBoundary "SAME_NATIVE_FUNDAMENTAL_GAMMA"

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem same_native_fundamental_gamma_is_original_chart_form :
  let X := S4StereographicMetric.S4;
  let E := S4StereographicMetric.E4;
  let I := 𝓘(ℝ, E);
  let F := ASDSectors.SU2Model;
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  ∀ (ι : Type v) (N : ASDSectors.NativeSU2Bundle.{0} X)
    (Z : VectorBundleCore ℝ X F ι) (sm : Z.IsContMDiff I ∞)
    (h : ι → ι → X → M)
    (a : ι → Fin 2 → Fin 2 → (x : X) → TangentSpace I x →L[ℝ] ℂ)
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
      ∀ c : X,
        (S4LocalTwistedCharts.fundamentalChart N c).baseSet = Z.baseSet (Z.indexAt c) ∧
        ∀ (x : X), x ∈ Z.baseSet (Z.indexAt c) → ∀ u : TangentSpace I x,
          S4FundamentalConnectionCoordinates.fundamentalGamma N A c x u =
            form (Z.indexAt c) x u := by
  intro X E I F M ι N Z sm h a A
  let _ : Z.IsContMDiff I ∞ := sm
  let _ : ∀ x : X, NormedAddCommGroup (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ x : X, NormedSpace ℝ (Z.Fiber x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  dsimp only
  intro AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hA hCoord hLocal c
  let form (i : ι) (x : X) (w : TangentSpace I x) : M :=
    Matrix.of (fun j k : Fin 2 => a i j k x w)
  rcases N with @⟨V, nNorm, nHerm, nRealNorm, nTower, nTopology, nBundle, nComplex, nReal,
    nSmooth, nNormSmooth, nDet, nDetNonzero, nDetNorm, nDetSmooth⟩
  dsimp only at hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hA
  subst V
  have hNormFamily : nNorm = (fun _ : X => inferInstanceAs (NormedAddCommGroup F)) :=
    funext fun x => eq_of_heq (hNorm x)
  subst nNorm
  have hRealNormFamily : nRealNorm = (fun _ : X => inferInstanceAs (NormedSpace ℝ F)) :=
    funext fun x => eq_of_heq (hRealNorm x)
  subst nRealNorm
  have hTop : nTopology = Z.toTopologicalSpace := eq_of_heq hTopology
  subst nTopology
  have hFib : nBundle = Z.fiberBundle := eq_of_heq hBundle
  subst nBundle
  have hRealBundle : nReal = Z.vectorBundle := eq_of_heq hReal
  subst nReal
  have hSameConnection : A = AZ := eq_of_heq hA
  subst A
  let native : ASDSectors.NativeSU2Bundle.{0} X :=
    @ASDSectors.NativeSU2Bundle.mk X _ _ Z.Fiber
      (fun _ => inferInstanceAs (NormedAddCommGroup F)) nHerm
      (fun _ => inferInstanceAs (NormedSpace ℝ F)) nTower Z.toTopologicalSpace Z.fiberBundle
      nComplex Z.vectorBundle nSmooth nNormSmooth nDet nDetNonzero nDetNorm nDetSmooth
  let k := Z.indexAt c
  let chart := S4LocalTwistedCharts.fundamentalChart native c
  have hChart : chart = Z.localTriv k := rfl
  have hBase : chart.baseSet = Z.baseSet k := rfl
  change chart.baseSet = Z.baseSet k ∧
    ∀ (x : X), x ∈ Z.baseSet k → ∀ w : TangentSpace I x,
      S4FundamentalConnectionCoordinates.fundamentalGamma native AZ c x w = form k x w
  refine ⟨hBase, ?_⟩
  let _ : ∀ y : X, InnerProductSpace ℂ (Z.Fiber y) := nHerm
  let _ : VectorBundle ℂ F Z.Fiber := nComplex
  let _ : MemTrivializationAtlas chart := ⟨⟨k, hChart.symm⟩⟩
  intro x hx w
  have hxChart : x ∈ chart.baseSet := hBase.symm ▸ hx
  apply Matrix.ext
  intro i j
  let b : F := (EuclideanSpace.basisFun (Fin 2) ℂ) j
  let σ (y : X) : Z.Fiber y := chart.symmL ℂ y b
  let s (y : X) : F := (chart (⟨y, σ y⟩ : Z.TotalSpace)).2
  have hConst (y : X) (hy : y ∈ chart.baseSet) : s y = b := by
    have hPair := chart.apply_mk_symm hy b
    have hSecond := congrArg Prod.snd hPair
    change (chart (⟨y, chart.symmL ℂ y b⟩ : Z.TotalSpace)).2 = b
    rw [chart.symmL_apply hy]
    exact hSecond
  have hGerm : s =ᶠ[𝓝 x] fun _ => b :=
    Filter.eventually_of_mem (chart.open_baseSet.mem_nhds hxChart) hConst
  have hConstDiff : MDifferentiableAt I 𝓘(ℝ, F) (fun _ : X => b) x := mdifferentiableAt_const
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y : X => (⟨y, σ y⟩ : Z.TotalSpace)) x :=
    (chart.mdifferentiableAt_section_iff I σ hxChart).mpr (hConstDiff.congr_of_eventuallyEq hGerm)
  let d : F := mfderiv I 𝓘(ℝ, F) s x w
  have hd : d = 0 := by
    have hD := hGerm.mfderiv_eq (I := I) (I' := 𝓘(ℝ, F))
    rw [mfderiv_const] at hD
    exact congrArg (fun L : TangentSpace I x →L[ℝ] F => L w) hD
  have hLocalValue :
      (chart (⟨x, AZ σ x w⟩ : Z.TotalSpace)).2 =
        d + Matrix.toEuclideanLin (form k x w) (s x) :=
    hLocal k σ x hx hσ w
  have hColumn :
      (chart (⟨x, AZ σ x w⟩ : Z.TotalSpace)).2 = Matrix.toEuclideanLin (form k x w) b := by
    rw [hLocalValue, hd, zero_add, hConst x hxChart]
  change (chart.continuousLinearMapAt ℂ x (AZ σ x w)) i = form k x w i j
  rw [chart.continuousLinearMapAt_apply_of_mem ℂ hxChart, hColumn]
  exact basis_action_entry (form k x w) i j

run_cmd recordBoundary "SAME_NATIVE_FUNDAMENTAL_GAMMA_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameReconstructedFundamentalGamma
