import KnotHolonomy.ProofExecution20261113.S4OriginalBivectorCurvatureInTheSameNormalHeatPatch
import KnotHolonomy.ProofExecution20261113.S4ActualNormalChartsMatchTheFixedAxisTube

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open Module KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisCurvatureInItsOrientedDisks

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B780:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B765_AND_B734_IMPORTS"

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def planeIndex (i : Fin 2) : Fin 4 := i.castLE (by decide)

private def planeEmbed : E2 →L[ℝ] E4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0, PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1, 0, 0])

private theorem planeEmbed_apply (x : E2) : planeEmbed x = (!₂[x 0,x 1,0,0] : E4) := by
  ext i
  fin_cases i <;> rfl

private theorem planeEmbed_basis (i : Fin 2) :
    planeEmbed (EuclideanSpace.single i (1 : ℝ) : E2) = basis (planeIndex i) := by
  rw [planeEmbed_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [planeIndex, basis]

private theorem projected_ambient_chart (c : Bool) (x v : E4) :
    S4NativeProjectedConnection.tangentProjection (sphereMap c x) (ambientDerivative c x v) =
      nativeTangent c x v := by
  have hCol : S4OutwardNativeOrientation.ambientColumn (sphereMap c x)
      (nativeTangent c x v) = ambientDerivative c x v :=
    (native_metric c x v v).1
  rw [← hCol, S4NativeProjectedConnection.projection_values.2]

private theorem plane_column (c : Bool) (emb : E2 → E4)
    (hEmb : (planeEmbed : E2 → E4) = emb) (x : E2) (i : Fin 2) :
    mfderiv 𝓘(ℝ, E2) (𝓡 4) (fun y : E2 => sphereMap c (emb y)) x
        (EuclideanSpace.single i (1 : ℝ) : E2) =
      nativeTangent c (emb x) (basis (planeIndex i)) := by
  subst emb
  have hS := (sphereMap_smooth c 1).mdifferentiableAt (by simp) (x := planeEmbed x)
  have hL : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E4) planeEmbed x :=
    (planeEmbed.hasFDerivAt (x := x)).differentiableAt.mdifferentiableAt
  have h := mfderiv_comp_apply x hS hL (EuclideanSpace.single i (1 : ℝ) : E2)
  rw [mfderiv_eq_fderiv, planeEmbed.hasFDerivAt.fderiv] at h
  change _ = nativeTangent c (planeEmbed x)
    (planeEmbed (EuclideanSpace.single i (1 : ℝ) : E2)) at h
  rw [planeEmbed_basis] at h
  exact h

private theorem bivector_uniform_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℝ) (v w : V) :
    exteriorPower.ιMulti ℝ 2 ![s • v,s • w] = s^2 • exteriorPower.ιMulti ℝ 2 ![v,w] := by
  have hVec : (![s • v,s • w] : Fin 2 → V) = fun i => s • (![v,w] : Fin 2 → V) i := by
    funext i
    fin_cases i <;> rfl
  rw [hVec, AlternatingMap.map_smul_univ]
  simp [pow_two]

private theorem outward_normalized_chart_basis (c : Bool) (y : E4)
    :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (sphereMap c y)),
      (∀ i, B i = (conformalFactor y)⁻¹ • nativeTangent c y (basis i)) ∧
      (∀ i, S4OutwardNativeOrientation.ambientColumn (sphereMap c y) (B i) =
        (S4StereographicMetric.conformalFactor y)⁻¹ •
          S4StereographicMetric.ambientDerivative c y (S4StereographicMetric.basis i)) ∧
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
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · intro i
    rw [hB i]
    simp only [S4OutwardNativeOrientation.ambientColumn, map_smul]
    exact congrArg (fun v : E5 => dilation⁻¹ • v)
      (S4OutwardNativeOrientation.actual_chart_column c y i)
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

private abbrev W := ℝ × ℝ
private abbrev n₁ : E5 := EuclideanSpace.single 3 (1 : ℝ)
private abbrev n₂ : E5 := EuclideanSpace.single 4 (1 : ℝ)

private def normal (z : W) : E5 := z.1 • n₁ + z.2 • n₂
private def arg (z : W) : E4 := !₂[0,0,z.1,z.2]

private theorem arg_basis_two : arg (1,0) = basis 2 := by
  ext i
  fin_cases i <;> simp [arg, basis]

private theorem arg_basis_three : arg (0,1) = basis 3 := by
  ext i
  fin_cases i <;> simp [arg, basis]

private def reflected (c : Bool) (v : E4) : E4 := if c then reflection v else v

private theorem candidate_head (c : Bool) (y v : E4) :
    derivativeCandidate c y v 0 =
      (if c then 4 * inner ℝ y v / denominator y ^ 2
       else -4 * inner ℝ y v / denominator y ^ 2) := by
  cases c <;> rfl

private theorem candidate_tail (c : Bool) (y v : E4) (i : Fin 4) :
    (derivativeCandidate c y v) i.succ = 2 * (reflected c v) i / denominator y -
      4 * inner ℝ y v * (reflected c y) i / denominator y ^ 2 := by
  cases c <;> rfl

private theorem reflected_away_first (c : Bool) (v : E4) (i : Fin 4) (hi : i ≠ 0) :
    reflected c v i = v i := by
  cases c <;> simp [reflected, reflection, hi]

private theorem normal_derivative (c : Bool) (y : E4) (h2 : y 2 = 0) (h3 : y 3 = 0)
    (D : E4 →L[ℝ] E5) (hD : ∀ v, D v = derivativeCandidate c y v) (z : W) :
    (conformalFactor y)⁻¹ • D (arg z) = normal z := by
  have hi : inner ℝ y (arg z) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, arg, h2, h3]
  have hRef i : reflected c (arg z) i = arg z i := by
    cases c <;> fin_cases i <;> simp [reflected, reflection, arg]
  have hTail (i : Fin 4) : normal z i.succ = arg z i := by
    fin_cases i <;> simp [normal, arg, n₁, n₂]
  have hh : D (arg z) = conformalFactor y • normal z := by
    rw [hD (arg z)]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change derivativeCandidate c y (arg z) 0 = conformalFactor y * normal z 0
      rw [candidate_head, hi]
      cases c <;> simp [normal, n₁, n₂]
    · change derivativeCandidate c y (arg z) i.succ = conformalFactor y * normal z i.succ
      rw [candidate_tail, hi, hRef i, hTail i]
      simp [conformalFactor, div_eq_mul_inv]
      ring
  rw [hh, smul_smul, inv_mul_cancel₀ (conformalFactor_positive y).ne', one_smul]

set_option linter.unusedTactic false in
theorem the_original_fixed_axis_curvature_pulls_back_with_its_exact_area_factor :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a : S4StereographicMetric.S4) (c : Bool),
  let E2 := EuclideanSpace ℝ (Fin 2);
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let emb := fun x : E2 => (!₂[x 0,x 1,0,0] : E4);
  let q := fun x : E2 => sphereMap c (emb x);
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  let O := q ⁻¹' chart.baseSet;
  let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2);
  let col := fun (i : Fin 2) (x : E2) => mfderiv 𝓘(ℝ, E2) (𝓡 4) q x (b i);
  let Γ := fun (i : Fin 2) (x : E2) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q x) (col i x);
  let d := fun (i : Fin 2) (f : E2 → K) (x : E2) => fderiv ℝ f x (b i);
  let Ω := fun x : E2 => d 0 (Γ 1) x - d 1 (Γ 0) x + Γ 0 x * Γ 1 x - Γ 1 x * Γ 0 x;
  let scale := fun x : E2 => conformalFactor (emb x);
  IsOpen O ∧ (∀ i : Fin 2, ContDiffOn ℝ ∞ (Γ i) O) ∧
  ∀ x : E2, ∀ hp : q x ∈ chart.baseSet,
    let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a (q x) hp;
    q x ∈ RoundS4CyclicGeometry.axis ∧
    F (exteriorPower.ιMulti ℝ 2 ![col 0 x,col 1 x]) = Ω x ∧
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (q x)),
      B.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (q x) ∧
      (∀ i j, roundInner (q x) (B i) (B j) = if i = j then 1 else 0) ∧
      S4OutwardNativeOrientation.ambientColumn (q x) (B 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
      S4OutwardNativeOrientation.ambientColumn (q x) (B 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5) ∧
      col 0 x = scale x • B 0 ∧ col 1 x = scale x • B 1 ∧
      ∀ P : K, Matrix.trace (P * Ω x) =
        (scale x ^ 2) • Matrix.trace (P * F (exteriorPower.ιMulti ℝ 2 ![B 0,B 1])) := by
  intro E A hA hC a c E2 K emb q chart O b col Γ d Ω scale
  have hEmb : (planeEmbed : E2 → E4) = emb := funext planeEmbed_apply
  have hEmbSmooth : ContDiff ℝ ∞ emb := hEmb ▸ planeEmbed.contDiff
  have hEmbDeriv (x : E2) : HasFDerivAt emb planeEmbed x :=
    hEmb ▸ planeEmbed.hasFDerivAt
  have hCol (i : Fin 2) (x : E2) :
      col i x = nativeTangent c (emb x) (basis (planeIndex i)) :=
    plane_column c emb hEmb x i
  let O₄ := sphereMap c ⁻¹' chart.baseSet
  let Ω₄ := O₄ ×ˢ (Set.univ : Set E4)
  let N : E4 × E4 → S4 := fun z => sphereMap c z.1
  have hO₄ : IsOpen O₄ := chart.open_baseSet.preimage (sphereMap_smooth c ∞).continuous
  have hO : IsOpen O := hO₄.preimage hEmbSmooth.continuous
  have hF₄ : ContDiffOn ℝ ∞ (Prod.fst : E4 × E4 → E4) Ω₄ :=
    contDiff_fst.contDiffOn
  have hBivector :=
    S4OriginalBivectorCurvatureInTheSameNormalHeatPatch.the_original_bivector_curvature_is_the_same_normal_heat_curvature
      E A hA hC a c Ω₄ N Prod.fst (hO₄.prod isOpen_univ) hF₄
        (fun _ _ => rfl) (fun _ hz => hz.1)
  let tangentRaw (i : Fin 4) (y : E4) : TangentSpace (𝓡 4) (sphereMap c y) :=
    S4NativeProjectedConnection.tangentProjection (sphereMap c y) (ambientDerivative c y (basis i))
  let gammaRaw (i : Fin 4) (y : E4) : K :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (sphereMap c y) (tangentRaw i y)
  let gammaChart (i : Fin 4) (y : E4) : K :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (sphereMap c y)
      (nativeTangent c y (basis i))
  have hRawTangent (i : Fin 4) (y : E4) : tangentRaw i y = nativeTangent c y (basis i) :=
    projected_ambient_chart c y (basis i)
  have hGammaRaw (i : Fin 4) : gammaRaw i = gammaChart i := by
    funext y
    exact congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a (sphereMap c y))
      (hRawTangent i y)
  have hSlice : MapsTo (fun y : E4 => (y, (0 : E4))) O₄ Ω₄ :=
    fun _ hy => ⟨hy, mem_univ _⟩
  have hSliceSmooth : ContDiff ℝ ∞ (fun y : E4 => (y, (0 : E4))) :=
    contDiff_id.prodMk contDiff_const
  have hGammaChart (i : Fin 4) : ContDiffOn ℝ ∞ (gammaChart i) O₄ := by
    have hG : ContDiffOn ℝ ∞ (gammaRaw i) O₄ :=
      (hBivector.1 i).comp hSliceSmooth.contDiffOn hSlice
    rw [hGammaRaw i] at hG
    exact hG
  have hGamma (i : Fin 2) : Γ i = (gammaChart (planeIndex i)) ∘ emb := by
    funext x
    exact congrArg (S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q x)) (hCol i x)
  have hGammaSmooth (i : Fin 2) : ContDiffOn ℝ ∞ (Γ i) O := by
    rw [hGamma i]
    exact (hGammaChart (planeIndex i)).comp hEmbSmooth.contDiffOn (fun _ hy => hy)
  run_tac do liftM (recordBoundary "ACTUAL_PLANAR_COLUMNS_AND_GAMMA")
  refine ⟨hO, hGammaSmooth, ?_⟩
  intro x hp F
  have hx₄ : emb x ∈ O₄ := hp
  have hDerivative (i j : Fin 2) :
      d i (Γ j) x = fderiv ℝ (gammaChart (planeIndex j)) (emb x) (basis (planeIndex i)) := by
    have hDiff : DifferentiableAt ℝ (gammaChart (planeIndex j)) (emb x) :=
      ((hGammaChart (planeIndex j)).differentiableOn (by simp) _ hx₄).differentiableAt
        (hO₄.mem_nhds hx₄)
    have hChain := hDiff.hasFDerivAt.comp x (hEmbDeriv x)
    change fderiv ℝ (Γ j) x (b i) = _
    rw [hGamma j]
    calc
      _ = fderiv ℝ (gammaChart (planeIndex j)) (emb x) (planeEmbed (b i)) :=
        DFunLike.congr_fun hChain.fderiv (b i)
      _ = _ := congrArg (fderiv ℝ (gammaChart (planeIndex j)) (emb x)) (planeEmbed_basis i)
  have hCurvRaw := hBivector.2 (emb x,0) (hSlice hx₄) hp 0 1
  change F (exteriorPower.ιMulti ℝ 2 ![tangentRaw 0 (emb x),tangentRaw 1 (emb x)]) =
      fderiv ℝ (gammaRaw 1) (emb x) (basis 0) - fderiv ℝ (gammaRaw 0) (emb x) (basis 1) +
        gammaRaw 0 (emb x) * gammaRaw 1 (emb x) - gammaRaw 1 (emb x) * gammaRaw 0 (emb x)
    at hCurvRaw
  rw [hRawTangent 0, hRawTangent 1, hGammaRaw 0, hGammaRaw 1] at hCurvRaw
  have hCurvature : F (exteriorPower.ιMulti ℝ 2 ![col 0 x,col 1 x]) = Ω x := by
    rw [hCol 0 x, hCol 1 x]
    refine hCurvRaw.trans ?_
    symm
    change d 0 (Γ 1) x - d 1 (Γ 0) x + Γ 0 x * Γ 1 x - Γ 1 x * Γ 0 x = _
    rw [hDerivative 0 1, hDerivative 1 0]
    have hIndex0 : planeIndex (0 : Fin 2) = (0 : Fin 4) := rfl
    have hIndex1 : planeIndex (1 : Fin 2) = (1 : Fin 4) := rfl
    simp only [hGamma, Function.comp_apply, hIndex0, hIndex1]
  have hAxis : q x ∈ RoundS4CyclicGeometry.axis := by
    change sigma c (emb x) (2 : Fin 4).succ = 0 ∧ sigma c (emb x) (3 : Fin 4).succ = 0
    have hTail (i : Fin 4) (hi : i ≠ 0) :
        sigma c (emb x) i.succ = 2 * (emb x) i / denominator (emb x) := by
      cases c <;> simp [sigma, sigmaZero, sigmaInfinity, reflection, hi]
    have hPlane2 : (emb x) 2 = 0 := rfl
    have hPlane3 : (emb x) 3 = 0 := rfl
    rw [hTail 2 (by decide), hTail 3 (by decide), hPlane2, hPlane3]
    simp
  run_tac do liftM (recordBoundary "SAME_B765_BIVECTOR_AND_PLANAR_CURL")
  obtain ⟨B, hB, hBAmbient, hOrientation, hOrtho⟩ := outward_normalized_chart_basis c (emb x)
  have hColumn2 : S4OutwardNativeOrientation.ambientColumn (q x) (B 2) =
      (EuclideanSpace.single 3 (1 : ℝ) : E5) := by
    rw [hBAmbient 2, ← arg_basis_two]
    simpa only [normal, one_smul, zero_smul, add_zero] using
      normal_derivative c (emb x) (by rfl) (by rfl)
        (ambientDerivative c (emb x)) (ambient_derivative c (emb x)).2 (1,0)
  have hColumn3 : S4OutwardNativeOrientation.ambientColumn (q x) (B 3) =
      (EuclideanSpace.single 4 (1 : ℝ) : E5) := by
    rw [hBAmbient 3, ← arg_basis_three]
    simpa only [normal, one_smul, zero_smul, zero_add] using
      normal_derivative c (emb x) (by rfl) (by rfl)
        (ambientDerivative c (emb x)) (ambient_derivative c (emb x)).2 (0,1)
  have hScaleNe : scale x ≠ 0 := (conformalFactor_positive (emb x)).ne'
  have hScale0 : col 0 x = scale x • B 0 := by
    rw [hB 0, hCol 0 x]
    change _ = scale x • ((scale x)⁻¹ • nativeTangent c (emb x) (basis 0))
    rw [smul_smul, mul_inv_cancel₀ hScaleNe, one_smul]
    rfl
  have hScale1 : col 1 x = scale x • B 1 := by
    rw [hB 1, hCol 1 x]
    change _ = scale x • ((scale x)⁻¹ • nativeTangent c (emb x) (basis 1))
    rw [smul_smul, mul_inv_cancel₀ hScaleNe, one_smul]
    rfl
  refine ⟨hAxis, hCurvature, B, hOrientation, hOrtho, hColumn2, hColumn3, hScale0, hScale1, ?_⟩
  intro P
  rw [← hCurvature, hScale0, hScale1, bivector_uniform_smul, map_smul,
    mul_smul_comm, Matrix.trace_smul]

run_cmd recordBoundary "ACTUAL_OUTWARD_BASIS_AND_EXACT_AREA_FACTOR"

end KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisCurvatureInItsOrientedDisks
