import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1174:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_05abffd8101d_B1174_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



set_option linter.unusedTactic false in
theorem actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing :
∀ (C : Type u) [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C],
  let E := EuclideanSpace ℝ (Fin 4);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let A := UnitAddTorus (Fin 4);
  let mu := (volume : Measure A);
  let physRead := fun z : A => (WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let box : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
  let tor := fun (x : E) (i : Fin 4) => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle);
  ∀ (x0 : E) (L : E ≃L[ℝ] E),
    let coord := fun x : E => x0 + L x;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac →
    Measure.map coord (volume : Measure E) = ENNReal.ofReal (jac⁻¹) • volume →
    let chart := coord ∘ physRead;
    let chartInv := fun x : E => tor (L.symm (x - x0));
    let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹;
    ∀ Q : Set E, IsCompact Q → Q ⊆ coord '' box →
      let U := chart ⁻¹' Q;
      let muQ := (volume : Measure E).restrict Q;
      let H := Lp C 2 mu;
      let K := Lp C 2 muQ;
      MeasurableEmbedding chart ∧
      MeasurePreserving chart (mu.restrict U) (ENNReal.ofReal mass • muQ) ∧
      (∀ z : A, chartInv (chart z) = z) ∧ (∀ x ∈ Q, chart (chartInv x) = x) ∧
      ∃ (read : H →L[ℝ] K) (ret : K →L[ℝ] H),
        (∀ f : H, (fun x : E => read f x) =ᵐ[muQ] fun x => f (chartInv x)) ∧
        (∀ g : K, (fun z : A => ret g z) =ᵐ[mu] U.indicator (fun z => g (chart z))) ∧
        (∀ g : K, ‖ret g‖ = Real.sqrt mass * ‖g‖) ∧
        (∀ f : H, ‖read f‖ ≤ (Real.sqrt mass)⁻¹ * ‖f‖) ∧
        read.comp ret = ContinuousLinearMap.id ℝ K ∧
        (∀ f : H, (fun z : A => ret (read f) z) =ᵐ[mu] U.indicator (fun z => f z)) ∧
        ret.adjoint = mass • read ∧
        (∀ (f : K) (g : H), inner ℝ (ret f) g = mass * inner ℝ f (read g)) ∧
        ∀ (f psi : K) (phi : H),
          (fun z : A => phi z) =ᵐ[mu.restrict U] (fun z => psi (chart z)) →
          Integrable (fun z : A => inner ℝ (ret f z) (phi z)) mu ∧
          Integrable (fun x : E => inner ℝ (f x) (psi x)) muQ ∧
          (∫ z : A, inner ℝ (ret f z) (phi z) ∂mu) =
            mass * ∫ x : E, inner ℝ (f x) (psi x) ∂muQ

:= by
  classical
  intro C iC iInner cC E A mu physRead box tor x0 L coord jac hJac hVol chart chartInv mass Q hQ hQbox
    U muQ H K
  obtain ⟨hEmb, hMap, hLeft, hRight, read, ret, hRead, hRet, hRetNorm, hReadNorm, hComp, hRestore⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      C x0 L hJac hVol Q hQ hQbox
  have hU : MeasurableSet U := hEmb.measurable hQ.isClosed.measurableSet
  have hMass : 0 < mass := by
    change 0 < ((2 * Real.pi)^4)⁻¹ * jac⁻¹
    exact mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hWeak (f psi : K) (phi : H)
      (hMatch : (fun z : A => phi z) =ᵐ[mu.restrict U] (fun z => psi (chart z))) :
      Integrable (fun z : A => inner ℝ (ret f z) (phi z)) mu ∧
      Integrable (fun x : E => inner ℝ (f x) (psi x)) muQ ∧
      (∫ z : A, inner ℝ (ret f z) (phi z) ∂mu) =
        mass * ∫ x : E, inner ℝ (f x) (psi x) ∂muQ := by
    refine ⟨MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (ret f) phi,
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f psi, ?_⟩
    have hInd :
        (fun z : A => inner ℝ (ret f z) (phi z)) =ᵐ[mu]
          U.indicator (fun z => inner ℝ (f (chart z)) (phi z)) := by
      filter_upwards [hRet f] with z hz
      by_cases hzu : z ∈ U
      · rw [hz, Set.indicator_of_mem hzu, Set.indicator_of_mem hzu]
      · rw [hz, Set.indicator_of_notMem hzu, Set.indicator_of_notMem hzu, inner_zero_left]
    calc
      _ = ∫ z : A, U.indicator (fun z => inner ℝ (f (chart z)) (phi z)) z ∂mu :=
        integral_congr_ae hInd
      _ = ∫ z : A, inner ℝ (f (chart z)) (phi z) ∂(mu.restrict U) :=
        integral_indicator hU
      _ = ∫ z : A, inner ℝ (f (chart z)) (psi (chart z)) ∂(mu.restrict U) := by
        apply integral_congr_ae
        filter_upwards [hMatch] with z hz
        rw [hz]
      _ = ∫ x : E, inner ℝ (f x) (psi x) ∂(ENNReal.ofReal mass • muQ) :=
        hMap.integral_comp hEmb (fun x => inner ℝ (f x) (psi x))
      _ = _ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hMass.le, smul_eq_mul]
  run_tac liftM (recordBoundary "MATCHED_RESTRICTED_HAAR_INNER_INTEGRALS")
  have hMatchRead (g : H) : (fun z : A => g z) =ᵐ[mu.restrict U]
      (fun z => read g (chart z)) := by
    have hn : ENNReal.ofReal mass ≠ 0 := (ENNReal.ofReal_pos.mpr hMass).ne'
    have hMapEq : Measure.map chart (mu.restrict U) = ENNReal.ofReal mass • muQ := hMap.map_eq
    have hReadMap : ∀ᵐ x ∂Measure.map chart (mu.restrict U), read g x = g (chartInv x) := by
      rw [hMapEq, Measure.ae_ennreal_smul_measure_eq hn]
      exact hRead g
    have hChartEmb : MeasurableEmbedding chart := hEmb
    have ha := (hChartEmb.ae_map_iff (p := fun x : E => read g x = g (chartInv x))).mp hReadMap
    filter_upwards [ha] with z hz
    have hLeftAt : chartInv (chart z) = z := hLeft z
    rw [hLeftAt] at hz
    exact hz.symm
  have hPair (f : K) (g : H) : inner ℝ (ret f) g = mass * inner ℝ f (read g) := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    exact (hWeak f (read g) g (hMatchRead g)).2.2
  have hAdj : ret.adjoint = mass • read := by
    apply ContinuousLinearMap.ext
    intro g
    apply ext_inner_left ℝ
    intro f
    rw [ret.adjoint_inner_right, smul_apply, real_inner_smul_right]
    exact hPair f g
  exact ⟨hEmb, hMap, hLeft, hRight, read, ret, hRead, hRet, hRetNorm, hReadNorm, hComp,
    hRestore, hAdj, hPair, hWeak⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
