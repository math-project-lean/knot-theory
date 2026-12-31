import KnotHolonomy.ProofExecution20261113.S4TwistedFiniteCoordinateProjector
import Mathlib.Analysis.InnerProductSpace.TensorProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothTotalSpace

universe u

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B567:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb155f10f7e4_B567_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B567" then
    IO.FS.withFile "B567_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem smooth_weighted_sum_at
    {H : Type*} [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F]
    (geom : ModelWithCorners ℝ E H) {q : M} {n : ℕ}
    (a : Fin n → M → ℂ) (b : Fin n → M → F)
    (ha : ∀ j, ContMDiffAt geom 𝓘(ℝ, ℂ) ∞ (a j) q)
    (hb : ∀ j, ContMDiffAt geom 𝓘(ℝ, F) ∞ (b j) q) :
    ContMDiffAt geom 𝓘(ℝ, F) ∞ (fun x => ∑ j : Fin n, a j x • b j x) q := by
  have hMul : ContDiff ℝ ∞ (fun z : ℂ × F => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  have hTerm (j : Fin n) : ContMDiffAt geom 𝓘(ℝ, F) ∞
      (fun x => a j x • b j x) q := by
    have hPair : ContMDiffAt geom 𝓘(ℝ, ℂ × F) ∞ (fun x => (a j x, b j x)) q :=
      (ha j).prodMk_space (hb j)
    exact hMul.comp_contMDiffAt hPair
  exact contMDiffAt_finsetSum (I := 𝓘(ℝ, F)) (I' := geom)
    (t := Finset.univ) (f := fun j x => a j x • b j x) (fun j _ => hTerm j)
set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem smooth_total_from_finite_coordinates
    {V : S4StereographicMetric.S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    (R : S4StereographicMetric.S4 → S4StereographicMetric.S4)
    (hR : ContMDiff (𝓡 4) (𝓡 4) ∞ R)
    (L : ∀ p, V p →ₗ[ℂ] V (R p))
    (hSections : ∀ σ : ∀ p, V p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p))))
    (n : ℕ)
    (I : ∀ p, V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (J : ∀ p, EuclideanSpace ℂ (Fin n) →ₗ[ℂ] V p)
    (hJI : ∀ p (z : V p), J p (I p z) = z)
    (hI : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (hJ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin n)))
      ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun a : S4StereographicMetric.S4 × EuclideanSpace ℂ (Fin n) =>
        Bundle.TotalSpace.mk' TensorModel a.1 (J a.1 a.2))) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : Bundle.TotalSpace TensorModel V =>
        Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) := by
  run_tac do
    liftM (recordBoundary "HELPER_ENTER")
  classical
  let B := S4StereographicMetric.S4
  let Model := EuclideanSpace ℂ (Fin n)
  let Total := Bundle.TotalSpace TensorModel V
  let basis := EuclideanSpace.basisFun (Fin n) ℂ
  let σ (j : Fin n) (p : B) : V p := J p (basis j)
  have hσ (j : Fin n) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p => Bundle.TotalSpace.mk' TensorModel p (σ j p)) :=
    hJ.comp (contMDiff_id.prodMk (contMDiff_const (c := basis j)))
  run_tac do
    liftM (recordBoundary "BASIS_SECTIONS")
  let coord (j : Fin n) (y : Total) : ℂ := I y.proj y.snd j
  have hCoord (j : Fin n) : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, ℂ) ∞ (coord j) := by
    let read : Model →L[ℝ] ℂ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℂ) j
    exact read.contMDiff.comp hI
  have hExpand (y : Total) : (∑ j : Fin n, coord j y • σ j y.proj) = y.snd := by
    have hBasis : (∑ j : Fin n, coord j y • basis j) = I y.proj y.snd :=
      basis.sum_repr (I y.proj y.snd)
    calc
      _ = J y.proj (∑ j : Fin n, coord j y • basis j) := by simp only [map_sum, map_smul, σ]
      _ = J y.proj (I y.proj y.snd) := congrArg (J y.proj) hBasis
      _ = _ := hJI y.proj y.snd
  have hImage (y : Total) :
      L y.proj y.snd = ∑ j : Fin n, coord j y • L y.proj (σ j y.proj) := by
    calc
      _ = L y.proj (∑ j : Fin n, coord j y • σ j y.proj) := congrArg (L y.proj) (hExpand y).symm
      _ = _ := by simp only [map_sum, map_smul]
  run_tac do
    liftM (recordBoundary "COORDINATE_EXPANSION")
  have hProjection : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (𝓡 4) ∞
      (fun y : Total => y.proj) := Bundle.contMDiff_proj V
  have hBase : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (𝓡 4) ∞
      (fun y : Total => R y.proj) := hR.comp hProjection
  let pushed (j : Fin n) (y : Total) : Total :=
    Bundle.TotalSpace.mk' TensorModel (R y.proj) (L y.proj (σ j y.proj))
  have hPushed (j : Fin n) :
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ (pushed j) :=
    (hSections (σ j) (hσ j)).comp hProjection
  run_tac do
    liftM (recordBoundary "PUSHED_SECTIONS")
  let column (j : Fin n) (y : Total) : Model := I (R y.proj) (L y.proj (σ j y.proj))
  have hColumn (j : Fin n) :
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Model) ∞ (column j) :=
    hI.comp (hPushed j)
  run_tac do
    liftM (recordBoundary "TARGET_COORDINATES")
  let out (y : Total) : Model := ∑ j : Fin n, coord j y • column j y
  have hOut : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Model) ∞ out :=
    fun q => smooth_weighted_sum_at ((𝓡 4).prod 𝓘(ℝ, TensorModel)) coord column
      (fun j => hCoord j q) (fun j => hColumn j q)
  run_tac do
    liftM (recordBoundary "FINITE_SUM_FIELDS")
  have hPair : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun y : Total => (R y.proj, out y)) := hBase.prodMk hOut
  have hEncoded (y : Total) : I (R y.proj) (L y.proj y.snd) = out y := by
    calc
      _ = I (R y.proj) (∑ j : Fin n, coord j y • L y.proj (σ j y.proj)) :=
        congrArg (I (R y.proj)) (hImage y)
      _ = _ := by simp only [map_sum, map_smul, out, column]
  have hExact (y : Total) : J (R y.proj) (out y) = L y.proj y.snd :=
    (congrArg (J (R y.proj)) (hEncoded y).symm).trans (hJI (R y.proj) (L y.proj y.snd))
  have hResult : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : Total => Bundle.TotalSpace.mk' TensorModel (R y.proj) (J (R y.proj) (out y))) :=
    hJ.comp hPair
  have hFun : (fun y : Total => Bundle.TotalSpace.mk' TensorModel (R y.proj) (J (R y.proj) (out y))) =
      (fun y : Total => Bundle.TotalSpace.mk' TensorModel (R y.proj) (L y.proj y.snd)) :=
    funext fun y => congrArg (Bundle.TotalSpace.mk' TensorModel (R y.proj)) (hExact y)
  rw [hFun] at hResult
  exact hResult

run_cmd recordBoundary "FINITE_COORDINATE_RECONSTRUCTION"

theorem same_smooth_plus_rotation_sections_give_smooth_total_action :
    let S4 := S4StereographicMetric.S4;
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      let R := RoundS4CyclicGeometry.sphereRotate θ;
      ∀ (L : ∀ p : S4, TwistedPlus E p →ₗ[ℂ] TwistedPlus E (R p)),
        (∀ (σ : ∀ p : S4, TwistedPlus E p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
            Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) := by
  intro S4 E θ
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro L hSections
  obtain ⟨n, embedding, insertion, _, _, _, _, hLeft, _, hI, hJ, _⟩ := S4TwistedFiniteCoordinateProjector.exists_twisted_finite_coordinate_projectors E
  exact smooth_total_from_finite_coordinates (V := TwistedPlus E) (RoundS4CyclicGeometry.sphereRotate θ)
    (RoundS4CyclicGeometry.sphereRotate_smooth θ) L hSections n
    embedding insertion hLeft hI hJ

run_cmd recordBoundary "SAME_PLUS_TOTAL_ACTION"

theorem same_smooth_minus_rotation_sections_give_smooth_total_action :
    let S4 := S4StereographicMetric.S4;
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      let R := RoundS4CyclicGeometry.sphereRotate θ;
      ∀ (L : ∀ p : S4, TwistedMinus E p →ₗ[ℂ] TwistedMinus E (R p)),
        (∀ (σ : ∀ p : S4, TwistedMinus E p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (R p) (L p (σ p)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
            Bundle.TotalSpace.mk' TensorModel (R q.proj) (L q.proj q.snd)) := by
  intro S4 E θ
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro L hSections
  obtain ⟨n, _, _, embedding, insertion, _, _, _, _, _, _, _, _, _, _, hLeft, _, hI, hJ, _⟩ := S4TwistedFiniteCoordinateProjector.exists_twisted_finite_coordinate_projectors E
  exact smooth_total_from_finite_coordinates (V := TwistedMinus E) (RoundS4CyclicGeometry.sphereRotate θ)
    (RoundS4CyclicGeometry.sphereRotate_smooth θ) L hSections n
    embedding insertion hLeft hI hJ

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeTwistedRotationSmoothTotalSpace








