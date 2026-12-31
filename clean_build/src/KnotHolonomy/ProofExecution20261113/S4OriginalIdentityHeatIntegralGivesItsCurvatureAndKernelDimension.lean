import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
import KnotHolonomy.ProofExecution20261113.S4SameAmbientHeatTraceExpansionAndRemainder

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 MeasureTheory Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalIdentityHeatIntegralGivesItsCurvatureAndKernelDimension

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B772:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a08db105e158_B772_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B772" then
    IO.FS.withFile "B772_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Ambient (d : ℕ) := EuclideanSpace ℂ (Fin d)
private abbrev AmbientMap (d : ℕ) := Ambient d →L[ℂ] Ambient d

private theorem continuousTraceFromImages {X : Type*} [TopologicalSpace X]
    {d : ℕ} (G : AmbientMap d) (L : X → AmbientMap d)
    (hL : ∀ v : Ambient d, Continuous (fun p => L p v)) :
    Continuous (fun p => LinearMap.trace ℂ (Ambient d) (G.toLinearMap.comp (L p).toLinearMap)) := by
  let basis := EuclideanSpace.basisFun (Fin d) ℂ
  have hRead (p : X) : LinearMap.trace ℂ (Ambient d) (G.toLinearMap.comp (L p).toLinearMap) =
      ∑ i : Fin d, inner ℂ (basis i) (G (L p (basis i))) := by
    change LinearMap.trace ℂ (Ambient d) (G.toLinearMap.comp (L p).toLinearMap) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ basis.toBasis, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    change basis.repr (G (L p (basis i))) i = _
    exact basis.repr_apply_apply _ _
  simp_rw [hRead]
  apply continuous_finsetSum
  intro i _
  exact continuous_const.inner (G.continuous.comp (hL (basis i)))

run_cmd recordBoundary "ACTUAL_AMBIENT_TRACE_FROM_FINITE_VECTOR_IMAGES"



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_identity_heat_integral_gives_its_curvature_and_kernel_dimension :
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
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
∀ (n k : ℕ),
  let Famb := EuclideanSpace ℂ (Fin (n+n));
  let M := Famb →L[ℂ] Famb;
  ∀ (Ga : M) (Heat : ℝ → S4 × S4 → M)
    (ρ : Fin k → S4 → ℝ) (Uloc : Fin k → ℕ → S4 × S4 → M),
    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) →
    (∀ x : S4, ∑ i : Fin k, ρ i x = 1) →
    (∀ (i : Fin k) (j : ℕ) (v : Famb),
      ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => Uloc i j w v)) →
    ContinuousOn (fun z : ℝ × (S4 × S4) => Heat z.1 z.2) {z | 0 < z.1} →
    let tr := fun L : M => LinearMap.trace ℂ Famb (Ga.toLinearMap.comp L.toLinearMap);
    (∀ (i : Fin k) (x : S4), ρ i x ≠ 0 →
      ∃ (a : S4) (ha : x ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
        (b : Basis (Fin 4) ℝ (V x)),
        b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation x ∧
        (∀ s t, S4StereographicMetric.roundInner x (b s) (b t) = if s = t then 1 else 0) ∧
        tr (Uloc i 0 (x,x)) = 0 ∧ tr (Uloc i 1 (x,x)) = 0 ∧
        tr (Uloc i 2 (x,x)) / ((4 * (Real.pi : ℂ))^2) =
          -wedge a x ha b / (8 * (Real.pi : ℂ)^2)) →
    let α := fun (j : ℕ) (x : S4) => ∑ i : Fin k, ρ i x • Uloc i j (x,x);
    let rem := fun (t : ℝ) (x : S4) =>
      (4 * Real.pi * t)^2 • Heat t (x,x) - (α 0 x + t • α 1 x + t^2 • α 2 x);
    ∀ (B : ℝ), 0 ≤ B →
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : S4,
      Heat t (x,x) = ((4 * Real.pi * t)^2)⁻¹ • (α 0 x + t • α 1 x + t^2 • α 2 x + rem t x) ∧
      ‖rem t x‖ ≤ B * t^3) →
    ∀ (ν : ℕ) (Vneg : Type u) [AddCommGroup Vneg] [Module ℂ Vneg] [FiniteDimensional ℂ Vneg]
      (rep : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vneg),
    let heatIntegral := fun t : ℝ => ∫ x : S4, tr (Heat t (x,x)) ∂μ;
    (∀ t : ℝ, 0 < t →
      heatIntegral t = -LinearMap.trace ℂ Vneg (rep (Multiplicative.ofAdd (0 : ZMod (2 * ν))))) →
    ∃ (wedgeForm : (x : S4) → AlternatingMap ℝ (V x) ℂ (Fin 4)) (density : S4 → ℂ),
      (∀ (a x : S4) (ha : x ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (e : Fin 4 → V x),
        wedgeForm x e = wedge a x ha e) ∧
      (∀ (x : S4) (e : Fin 4 → V x),
        wedgeForm x e = (S4OutwardRoundVolume.outwardRoundVolume x e : ℂ) * density x) ∧
      Continuous density ∧ Integrable density μ ∧
      (∀ x : S4, tr (α 0 x) = 0 ∧ tr (α 1 x) = 0 ∧
        tr (α 2 x) / ((4 * (Real.pi : ℂ))^2) = -density x / (8 * (Real.pi : ℂ)^2)) ∧
      Tendsto heatIntegral (𝓝[Set.Ioi 0] 0) (𝓝 (-(∫ x : S4, density x ∂μ) / (8 * (Real.pi : ℂ)^2))) ∧
      (Module.finrank ℂ Vneg : ℂ) = (∫ x : S4, density x ∂μ) / (8 * (Real.pi : ℂ)^2) ∧
      ∀ t : ℝ, 0 < t → heatIntegral t = -(Module.finrank ℂ Vneg : ℂ) := by
  intro E A hA hC S4 V K wedge
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  intro μ n k Famb M Ga Heat ρ Uloc hρ hPartition hU hHeatCont tr hPatch α rem
    B hB hRemainder ν Vneg _ _ _ rep heatIntegral hSpectral
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  obtain ⟨wedgeForm, density, hWedge, hVolume, hFrame⟩ :=
    S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity.the_original_curvature_has_its_intrinsic_outward_heat_density
      E A hA hC
  let g (p : S4) : ℂ := -density p / (8 * (Real.pi : ℂ)^2)
  have hLocal (i : Fin k) (p : S4) (hi : ρ i p ≠ 0) :
      tr (Uloc i 0 (p,p)) = 0 ∧ tr (Uloc i 1 (p,p)) = 0 ∧
        tr (Uloc i 2 (p,p)) / ((4 * (Real.pi : ℂ))^2) = g p := by
    obtain ⟨a, ha, frame, hOrientation, hOrtho, hZero, hOne, hTwo⟩ := hPatch i p hi
    have hDensity : density p = wedge a p ha frame := hFrame a p ha frame hOrientation hOrtho
    have hNormalize : -wedge a p ha frame / (8 * (Real.pi : ℂ)^2) = g p :=
      congrArg (fun w : ℂ => -w / (8 * (Real.pi : ℂ)^2)) hDensity.symm
    exact ⟨hZero, hOne, hTwo.trans hNormalize⟩
  run_tac do liftM (recordBoundary "SAME_ACTUAL_CURVATURE_ON_EACH_ACTIVE_PATCH")
  have hWeighted (p : S4) :
      (∑ i : Fin k, (ρ i p : ℂ) * tr (Uloc i 2 (p,p))) / ((4 * (Real.pi : ℂ))^2) = g p := by
    rw [Finset.sum_div]
    calc
      _ = ∑ i : Fin k, (ρ i p : ℂ) * g p := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i p = 0
        · simp [hi]
        · rw [mul_div_assoc, (hLocal i p hi).2.2]
      _ = g p := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hPartition p, Complex.ofReal_one, one_mul]
  have hTraceLocal (i : Fin k) (j : ℕ) :
      Continuous (fun p : S4 => tr (Uloc i j (p,p))) :=
    continuousTraceFromImages Ga (fun p => Uloc i j (p,p))
      (fun v => (hU i j v).continuous.comp (continuous_id.prodMk continuous_id))
  have hGCont : Continuous g := by
    rw [← funext hWeighted]
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact (Complex.continuous_ofReal.comp (hρ i).continuous).mul (hTraceLocal i 2)
  have hScaleNonzero : (8 * (Real.pi : ℂ)^2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hDensityCont : Continuous density := by
    have hRecover (p : S4) : -(g p * (8 * (Real.pi : ℂ)^2)) = density p := by
      change -((-density p / (8 * (Real.pi : ℂ)^2)) * (8 * (Real.pi : ℂ)^2)) = _
      rw [div_mul_cancel₀ _ hScaleNonzero, neg_neg]
    rw [← funext hRecover]
    exact (hGCont.mul_const _).neg
  have hDensityInt : Integrable density μ :=
    hDensityCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGInt : Integrable g μ :=
    hGCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHeatInt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      Integrable (fun p : S4 => tr (Heat t (p,p))) μ := by
    have hDiagHeat : Continuous (fun p : S4 => Heat t (p,p)) :=
      hHeatCont.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_id))
        (fun _ => ht.1)
    have hTraceHeat : Continuous (fun p : S4 => tr (Heat t (p,p))) :=
      continuousTraceFromImages Ga (fun p => Heat t (p,p))
        (fun v => (ContinuousLinearMap.apply ℂ Famb v).continuous.comp hDiagHeat)
    exact hTraceHeat.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  run_tac do liftM (recordBoundary "ACTUAL_DENSITY_AND_POSITIVE_HEAT_ARE_INTEGRABLE")
  have hIdentity :=
    S4SameAmbientHeatTraceExpansionAndRemainder.same_ambient_identity_trace_has_its_integrated_curvature_limit
      n k Ga Heat ρ Uloc hPartition B hB hRemainder g hLocal hGInt hHeatInt
  have hCoefficients : ∀ p : S4, tr (α 0 p) = 0 ∧ tr (α 1 p) = 0 ∧
      tr (α 2 p) / ((4 * (Real.pi : ℂ))^2) = g p := hIdentity.1
  have hLimit : Tendsto heatIntegral (𝓝[Set.Ioi 0] 0) (𝓝 (∫ p : S4, g p ∂μ)) :=
    hIdentity.2.2.2
  have hTrace (t : ℝ) (ht : 0 < t) :
      heatIntegral t = -(Module.finrank ℂ Vneg : ℂ) := by
    have h := hSpectral t ht
    change heatIntegral t = -LinearMap.trace ℂ Vneg (rep 1) at h
    simpa only [map_one, LinearMap.trace_one] using h
  have hConstant : Tendsto heatIntegral (𝓝[Set.Ioi 0] 0)
      (𝓝 (-(Module.finrank ℂ Vneg : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hTrace t ht).symm
  haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hComparison : (∫ p : S4, g p ∂μ) = -(Module.finrank ℂ Vneg : ℂ) :=
    tendsto_nhds_unique hLimit hConstant
  have hIntegral : (∫ p : S4, g p ∂μ) = -(∫ p : S4, density p ∂μ) / (8 * (Real.pi : ℂ)^2) := by
    dsimp only [g]
    rw [integral_div, integral_neg]
  have hDim : (Module.finrank ℂ Vneg : ℂ) = (∫ p : S4, density p ∂μ) / (8 * (Real.pi : ℂ)^2) := by
    rw [hIntegral, neg_div] at hComparison
    exact (neg_injective hComparison).symm
  refine ⟨wedgeForm, density, hWedge, hVolume, hDensityCont, hDensityInt, hCoefficients, ?_, hDim, hTrace⟩
  rwa [hIntegral] at hLimit



run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalIdentityHeatIntegralGivesItsCurvatureAndKernelDimension
