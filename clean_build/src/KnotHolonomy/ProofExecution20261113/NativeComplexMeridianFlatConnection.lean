import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback
import KnotHolonomy.Dots.Development.ManifoldConnections.Pullback
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.NativeComplexMeridianFlatConnection

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B702:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4b53772a37ab_B702_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"


private def diagonalCoefficient (omega : ℝ) : ℂ →L[ℝ] (ℂ →L[ℝ] Matrix2) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ Matrix2
    ((-omega) • (Complex.imCLM.smulRight H))).comp (ContinuousLinearMap.mul ℝ ℂ)

private theorem diagonalCoefficient_apply (omega : ℝ) (z v : ℂ) :
    diagonalCoefficient omega z v = (-omega * (z * v).im) • H := by
  simp [diagonalCoefficient, smul_smul]

private theorem diagonalCoefficient_tangent_smooth_on
    (M : ℂ → ℂ →L[ℝ] Matrix2) (hM : ContDiffOn ℝ ∞ M ({0}ᶜ : Set ℂ)) :
    ContMDiffOn (𝓘(ℝ,ℂ)).tangent 𝓘(ℝ,Matrix2) ∞
      (fun v : TangentBundle 𝓘(ℝ,ℂ) ℂ => M v.proj v.2) {v | v.proj ∈ ({0}ᶜ : Set ℂ)} := by
  have hp : ContMDiff (𝓘(ℝ,ℂ)).tangent 𝓘(ℝ,ℂ) ∞
      (fun v : TangentBundle 𝓘(ℝ,ℂ) ℂ => v.proj) :=
    Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ,ℂ))
  have hv : ContMDiff (𝓘(ℝ,ℂ)).tangent 𝓘(ℝ,ℂ) ∞
      (fun v : TangentBundle 𝓘(ℝ,ℂ) ℂ => v.2) :=
    contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ,ℂ)
  exact (hM.contMDiffOn.comp hp.contMDiffOn (fun _ hv => hv)).clm_apply hv.contMDiffOn

private theorem complement_pullback_flat
    (K : Representative) (zeta : Complement K → ℂ)
    (hzeta : ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ zeta)
    (hNonzero : ∀ p, zeta p ≠ 0)
    (M : ℂ → ℂ →L[ℝ] Matrix2)
    (hFlat : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ M z ∧
      ∀ u v : ℂ, matrixFormCurvature M z u v = 0)
    (p : Complement K) :
    complementCurvature K (manifoldPullback (𝓡 3) 𝓘(ℝ,ℂ) M zeta) p = 0 := by
  let c := (extChartAt (𝓡 3) p).symm
  let x := extChartAt (𝓡 3) p p
  let φ := zeta ∘ c
  have hx : x ∈ (extChartAt (𝓡 3) p).target := mem_extChartAt_target p
  have hφ : ContDiffAt ℝ 2 φ x :=
    (hzeta.contMDiffAt.comp x (complementChartInverse_contMDiffAt K p hx)).contDiffAt.of_le (by simp)
  have hGerm :
      complementChartForm K (manifoldPullback (𝓡 3) 𝓘(ℝ,ℂ) M zeta) p
        =ᶠ[𝓝 x] pullbackForm φ M := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds hx] with y hy
    have hc := (complementChartInverse_contMDiffAt K p hy).mdifferentiableAt (by simp)
    have hm := hzeta.mdifferentiableAt (x := c y) (by simp)
    have hChain := mfderiv_comp y hm hc
    change mfderiv 𝓘(ℝ,ComplementCoordinates) 𝓘(ℝ,ℂ) φ y = _ at hChain
    rw [mfderiv_eq_fderiv] at hChain
    apply ContinuousLinearMap.ext
    intro v
    change M (φ y)
      (mfderiv (𝓡 3) 𝓘(ℝ,ℂ) zeta (c y)
        (mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) c y v)) =
      M (φ y) (fderiv ℝ φ y v)
    exact congrArg (M (φ y)) (DFunLike.congr_fun hChain v).symm
  have hAt : φ x ≠ 0 := hNonzero (c x)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [complementCurvature_apply, matrixFormCurvature_congr_of_eventuallyEq hGerm,
    matrixFormCurvature_pullback φ M x _ _ (hFlat (φ x) hAt).1 hφ]
  exact (hFlat (φ x) hAt).2 _ _

run_cmd recordBoundary "ACTUAL_COMPLEMENT_CHART_GERM_AND_CURVATURE_NATURALITY"

set_option linter.unusedTactic false in
theorem the_native_meridian_argument_constructs_the_original_diagonal_flat_connection :
  ∀ (K : Representative) (zeta : Complement K → ℂ),
    ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ zeta → (∀ p : Complement K, zeta p ≠ 0) →
  ∀ omega : ℝ,
  let H := KnotHolonomy.Analysis.SU2AngularConnection.H;
  let darg := fun z : ℂ => Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹);
  let M := fun z : ℂ => ((-omega) • darg z).smulRight H;
    (∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ M z ∧
      ∀ u v : ℂ, KnotHolonomy.Dots.Development.GaugeGeometry.matrixFormCurvature M z u v = 0) ∧
    ∃ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K,
      A.val = manifoldPullback (𝓡 3) 𝓘(ℝ,ℂ) M zeta ∧
      (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        A.val p v = (-omega * ((zeta p)⁻¹ * mvfderiv (𝓡 3) zeta p v).im) • H) ∧
      (∀ p : Complement K, complementCurvature K A.val p = 0)
:= by
  intro K zeta hzeta hNonzero omega h darg M
  let L := diagonalCoefficient omega
  have hValue (z v : ℂ) : M z v = (-omega * (z⁻¹ * v).im) • h := rfl
  have hM : M = fun z => L z⁻¹ := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [hValue, diagonalCoefficient_apply]
  have hFlat (z : ℂ) (hz : z ≠ 0) :
      DifferentiableAt ℝ M z ∧ ∀ u v : ℂ, matrixFormCurvature M z u v = 0 := by
    let J : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ
    have hInv : HasFDerivAt (fun w : ℂ => w⁻¹) J z :=
      (hasFDerivAt_inv hz).restrictScalars ℝ
    have hDeriv : HasFDerivAt M (L.comp J) z := by
      rw [hM]
      exact L.hasFDerivAt.comp z hInv
    refine ⟨hDeriv.differentiableAt, fun u v => ?_⟩
    have hSymm : fderiv ℝ M z u v = fderiv ℝ M z v u := by
      rw [hDeriv.fderiv]
      change L (u * -(z ^ 2)⁻¹) v = L (v * -(z ^ 2)⁻¹) u
      dsimp [L]
      rw [diagonalCoefficient_apply, diagonalCoefficient_apply]
      rw [show (u * -(z ^ 2)⁻¹) * v = (v * -(z ^ 2)⁻¹) * u by ring]
    have hComm : M z u * M z v = M z v * M z u := by
      rw [hValue, hValue]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [mul_comm (-omega * (z⁻¹ * u).im) (-omega * (z⁻¹ * v).im)]
    simp only [matrixFormCurvature, hSymm, hComm, sub_self, add_zero]
  run_tac do liftM (recordBoundary "PUNCTURED_COMPLEX_FORM_SMOOTH_AND_CURVATURE_ZERO")
  refine ⟨hFlat, ?_⟩
  have hMSmooth : ContDiffOn ℝ ∞ M ({0}ᶜ : Set ℂ) := by
    rw [hM]
    exact L.contDiff.comp_contDiffOn (contDiffOn_inv ℝ)
  let A₀ := manifoldPullback (𝓡 3) 𝓘(ℝ,ℂ) M zeta
  have hActualValue (p : Complement K) (v : TangentSpace (𝓡 3) p) :
      A₀ p v = (-omega * ((zeta p)⁻¹ * mvfderiv (𝓡 3) zeta p v).im) • h := rfl
  have hSU₂ (p : Complement K) (v : TangentSpace (𝓡 3) p) : A₀ p v ∈ su2 := by
    rw [hActualValue]
    exact su2.smul_mem _ H_mem_su2
  have hSmooth : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun v : TangentBundle (𝓡 3) (Complement K) => A₀ v.proj v.2) := by
    have hMap : MapsTo zeta Set.univ ({0}ᶜ : Set ℂ) := fun p _ => hNonzero p
    have hPullback :=
      manifoldPullback_contMDiffOn (𝓡 3) 𝓘(ℝ,ℂ) M zeta isOpen_univ
        hzeta.contMDiffOn hMap (diagonalCoefficient_tangent_smooth_on M hMSmooth)
    exact contMDiffOn_univ.mp (by simpa only [Set.mem_univ, Set.ofPred_true] using hPullback)
  let A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K :=
    ⟨A₀, hSU₂, hSmooth⟩
  run_tac do liftM (recordBoundary "ACTUAL_SMOOTH_SU2_CONNECTION_AND_EXACT_VALUE")
  exact ⟨A, rfl, hActualValue, complement_pullback_flat K zeta hzeta hNonzero M hFlat⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeComplexMeridianFlatConnection
