import KnotHolonomy.ProofExecution20261113.S4OriginalBivectorCurvatureInTheSameNormalHeatPatch
import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive

universe u

open Module S4StereographicMetric

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B792:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6d594514beaa_B792_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

private theorem projected_ambient_chart (c : Bool) (x v : E4) :
    S4NativeProjectedConnection.tangentProjection (sphereMap c x) (ambientDerivative c x v) =
      nativeTangent c x v := by
  have hCol : S4OutwardNativeOrientation.ambientColumn (sphereMap c x)
      (nativeTangent c x v) = ambientDerivative c x v :=
    (native_metric c x v v).1
  rw [← hCol, S4NativeProjectedConnection.projection_values.2]

private theorem outward_normalized_chart_basis (c : Bool) (y : E4)
    :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (sphereMap c y)),
      (∀ i, B i = (conformalFactor y)⁻¹ • nativeTangent c y (basis i)) ∧
      B.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (sphereMap c y) ∧
      (∀ i j, S4StereographicMetric.roundInner (sphereMap c y) (B i) (B j) = if i = j then 1 else 0) := by
  let dilation := S4StereographicMetric.conformalFactor y
  have hDilation : 0 < dilation := S4StereographicMetric.conformalFactor_positive y
  let e := S4OutwardNativeOrientation.chartTangentBasis c y
  let s : ℝˣ := Units.mk0 (dilation⁻¹) (inv_ne_zero hDilation.ne')
  let B := e.unitsSMul (fun _ => s)
  have hB (i : Fin 4) :
      B i = dilation⁻¹ • S4StereographicMetric.nativeTangent c y (S4StereographicMetric.basis i) := by
    change e.unitsSMul (fun _ => s) i = _
    rw [Basis.unitsSMul_apply, Units.smul_def]
    change dilation⁻¹ • e i = _
    rw [S4OutwardNativeOrientation.chartTangentBasis_apply]
  refine ⟨B, hB, ?_, ?_⟩
  · have hDet : 0 < e.det B := by
      change 0 < e.det (e.unitsSMul (fun _ => s))
      rw [Basis.det_unitsSMul_self]
      exact Finset.prod_pos (fun _ _ => inv_pos.mpr hDilation)
    exact ((e.orientation_eq_iff_det_pos B).2 hDet).symm.trans
      (S4OutwardNativeOrientation.chart_orientation c y)
  · intro i j
    rw [hB i, hB j]
    simp only [S4StereographicMetric.roundInner, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    change dilation⁻¹ * (dilation⁻¹ * S4StereographicMetric.roundInner _ _ _) = _
    rw [(native_metric c y _ _).2.2]
    have hStd : inner ℝ (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
        if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)) i j
    rw [hStd]
    calc
      _ = (dilation⁻¹ * dilation) * (dilation⁻¹ * dilation) * (if i = j then 1 else 0) := by
        change dilation⁻¹ * (dilation⁻¹ * (dilation^2 * _)) = _
        ring
      _ = _ := by rw [inv_mul_cancel₀ hDilation.ne', one_mul, one_mul]

private theorem original_volume_on_chart_columns (c : Bool) (x : E4) :
    S4OutwardRoundVolume.outwardRoundVolume (sphereMap c x)
      (fun i => nativeTangent c x (basis i)) = conformalFactor x ^ 4 := by
  obtain ⟨B, hB, hOrient, hOrtho⟩ := outward_normalized_chart_basis c x
  have hCols : (fun i => nativeTangent c x (basis i)) = fun i => conformalFactor x • B i := by
    funext i
    rw [hB i, smul_smul, mul_inv_cancel₀ (conformalFactor_positive x).ne', one_smul]
  change (S4OutwardRoundVolume.outwardRoundVolume (sphereMap c x)).toAlternatingMap
    (fun i => nativeTangent c x (basis i)) = _
  rw [hCols, AlternatingMap.map_smul_univ,
    (S4OutwardRoundVolume.outwardRoundVolume_exact (sphereMap c x)).2 B hOrient hOrtho,
    B.det_self]
  simp

run_cmd recordBoundary "ORIGINAL_OUTWARD_VOLUME_ON_THE_NATIVE_COLUMNS"
run_cmd recordBoundary "ORIGINAL_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_same_outward_curvature_density_has_its_actual_local_chern_simons_primitive :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
∀ (a : S4) (c : Bool),
  let E4 := S4StereographicMetric.E4;
  let Mat := Matrix (Fin 2) (Fin 2) ℂ;
  let b := S4StereographicMetric.basis;
  let q := S4StereographicMetric.sphereMap c;
  let O := q ⁻¹' (S4LocalTwistedCharts.fundamentalChart E a).baseSet;
  let col := fun (i : Fin 4) (x : E4) => S4StereographicMetric.nativeTangent c x (b i);
  let Γ := fun (i : Fin 4) (x : E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q x) (col i x);
  let d := fun (i : Fin 4) (f : E4 → Mat) (x : E4) => fderiv ℝ f x (b i);
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
  let da := fun (i j : Fin 4) (x : E4) => d i (Γ j) x - d j (Γ i) x;
  let cubic := fun (i j k : Fin 4) (x : E4) =>
    Γ i x * Γ j x * Γ k x + Γ j x * Γ k x * Γ i x + Γ k x * Γ i x * Γ j x -
      Γ i x * Γ k x * Γ j x - Γ k x * Γ j x * Γ i x - Γ j x * Γ i x * Γ k x;
  let CS := fun (i j k : Fin 4) (x : E4) => Matrix.trace
    (Γ i x * da j k x + Γ j x * da k i x + Γ k x * da i j x + (2 / 3 : ℂ) • cubic i j k x);
  let dCS := fun x : E4 =>
    dc 0 (CS 1 2 3) x - dc 1 (CS 0 2 3) x + dc 2 (CS 0 1 3) x - dc 3 (CS 0 1 2) x;
  IsOpen O ∧
  (∀ i, ContDiffOn ℝ ∞ (Γ i) O) ∧
  (∀ (i j k : Fin 4), ContDiffOn ℝ ∞ (CS i j k) O) ∧
  ∀ x ∈ O,
    dCS x = ((S4StereographicMetric.conformalFactor x ^ 4 : ℝ) : ℂ) * density (q x)
:= by
  run_tac do liftM (recordBoundary "ORIGINAL_PROOF_ENTER")
  intro E A hA hC S4 V K wedge wedgeForm density hWedge hDensity a c E4 Mat b q O col Γ d dc da cubic CS dCS
  have hO : IsOpen O :=
    (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet.preimage (sphereMap_smooth c ∞).continuous
  let Ω := O ×ˢ (Set.univ : Set E4)
  let N : E4 × E4 → S4 := fun z => q z.1
  have hF : ContDiffOn ℝ ∞ (Prod.fst : E4 × E4 → E4) Ω := contDiff_fst.contDiffOn
  have hBivector :=
    S4OriginalBivectorCurvatureInTheSameNormalHeatPatch.the_original_bivector_curvature_is_the_same_normal_heat_curvature.{u}
      E A hA hC a c Ω N Prod.fst (hO.prod isOpen_univ) hF
      (fun _ _ => rfl) (fun _ hz => hz.1)
  let tangentRaw (i : Fin 4) (x : E4) : TangentSpace (𝓡 4) (q x) :=
    S4NativeProjectedConnection.tangentProjection (q x) (ambientDerivative c x (b i))
  let gammaRaw (i : Fin 4) (x : E4) : Mat :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q x) (tangentRaw i x)
  have hTangent (i : Fin 4) (x : E4) : tangentRaw i x = col i x :=
    projected_ambient_chart c x (b i)
  have hRaw (i : Fin 4) : gammaRaw i = Γ i := by
    funext x
    exact congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q x)) (hTangent i x)
  have hSlice : MapsTo (fun x : E4 => (x, (0 : E4))) O Ω := fun x hx => ⟨hx, mem_univ _⟩
  have hSliceSmooth : ContDiff ℝ ∞ (fun x : E4 => (x, (0 : E4))) :=
    contDiff_id.prodMk contDiff_const
  have hGamma (i : Fin 4) : ContDiffOn ℝ ∞ (Γ i) O := by
    have hRawSmooth : ContDiffOn ℝ ∞ (gammaRaw i) O :=
      (hBivector.1 i).comp hSliceSmooth.contDiffOn hSlice
    rwa [hRaw i] at hRawSmooth
  run_tac do liftM (recordBoundary "ACTUAL_B765_AND_SAME_NATIVE_CONNECTION")

  let F (i j : Fin 4) (x : E4) : Mat := da i j x + Γ i x * Γ j x - Γ j x * Γ i x
  have hCurvature (x : E4) (hx : x ∈ O) (i j : Fin 4) :
      K a (q x) hx (col i x) (col j x) = F i j x := by
    have hg := hBivector.2 (x,0) (hSlice hx) hx i j
    change K a (q x) hx (tangentRaw i x) (tangentRaw j x) =
      d i (gammaRaw j) x - d j (gammaRaw i) x + gammaRaw i x * gammaRaw j x -
        gammaRaw j x * gammaRaw i x at hg
    rw [hTangent i, hTangent j, hRaw i, hRaw j] at hg
    exact hg
  run_tac do liftM (recordBoundary "SAME_B210_CURVATURE_IN_ALL_COORDINATE_DIRECTIONS")
  have hCS :=
    OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square
      O Γ hO hGamma
  refine ⟨hO, hGamma, hCS.1, ?_⟩
  intro x hx
  calc
    dCS x = (2 : ℂ) * Matrix.trace
        (F 0 1 x * F 2 3 x - F 0 2 x * F 1 3 x + F 0 3 x * F 1 2 x) := hCS.2 x hx
    _ = wedge a (q x) hx (fun i => col i x) := by
      change _ = (2 : ℂ) * Matrix.trace
        (K a (q x) hx (col 0 x) (col 1 x) * K a (q x) hx (col 2 x) (col 3 x) -
          K a (q x) hx (col 0 x) (col 2 x) * K a (q x) hx (col 1 x) (col 3 x) +
          K a (q x) hx (col 0 x) (col 3 x) * K a (q x) hx (col 1 x) (col 2 x))
      rw [hCurvature x hx 0 1, hCurvature x hx 2 3, hCurvature x hx 0 2,
        hCurvature x hx 1 3, hCurvature x hx 0 3, hCurvature x hx 1 2]
    _ = wedgeForm (q x) (fun i => col i x) := (hWedge a (q x) hx (fun i => col i x)).symm
    _ = (S4OutwardRoundVolume.outwardRoundVolume (q x) (fun i => col i x) : ℂ) *
        density (q x) := hDensity (q x) (fun i => col i x)
    _ = _ := congrArg (fun t : ℝ => (t : ℂ) * density (q x)) (original_volume_on_chart_columns c x)

run_cmd recordBoundary "SAME_LOCAL_CHERN_SIMONS_AND_OUTWARD_DENSITY_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive
