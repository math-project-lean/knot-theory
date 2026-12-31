import KnotHolonomy.ProofExecution20261113.OriginalAffineRescalingPreservesItsActualCurvatureMass

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRescalingSuppliesItsActualMetricChristoffelAndForcing

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B938:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d6238b48f169_B938_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Coordinates := S4StereographicMetric.E4

private theorem affine_derivative (y : Coordinates) (ρ : ℝ) (x : Coordinates) :
    HasFDerivAt (fun z : Coordinates => y + ρ • z)
      (ρ • ContinuousLinearMap.id ℝ Coordinates) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ρ).const_add y

private theorem affine_eventually_mem (y : ℕ → Coordinates) (ρ : ℕ → ℝ) (x₀ : Coordinates)
    (hy : Tendsto y atTop (𝓝 x₀)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hpos : ∀ n, 0 ≤ ρ n) (K : Set Coordinates) (hK : IsCompact K)
    {W : Set Coordinates} (hW : W ∈ 𝓝 x₀) :
    ∀ᶠ n in atTop, ∀ x ∈ K, y n + ρ n • x ∈ W := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hW
  have hDistance : Tendsto (fun n => dist (y n) x₀) atTop (𝓝 0) := by
    simpa only [dist_self] using hy.dist (tendsto_const_nhds (x := x₀))
  have hScalar : Tendsto (fun n => dist (y n) x₀ + ρ n * R) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using hDistance.add (hρ.mul_const R)
  filter_upwards [hScalar.eventually (Iio_mem_nhds hδ)] with n hn
  intro x hx
  apply hBall
  change dist (y n + ρ n • x) x₀ < δ
  calc
    dist (y n + ρ n • x) x₀ = ‖(y n - x₀) + ρ n • x‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    _ ≤ ‖y n - x₀‖ + ‖ρ n • x‖ := norm_add_le _ _
    _ ≤ dist (y n) x₀ + ρ n * R := by
      rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (hpos n)]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hR x hx) (hpos n))
    _ < δ := hn

private theorem scale_christoffel_sum (r : ℝ) (G a b c : Fin 4 → ℝ) :
    (1 / 2 : ℝ) * (∑ l : Fin 4, G l * (r * a l + r * b l - r * c l)) =
      r * ((1 / 2 : ℝ) * ∑ l : Fin 4, G l * (a l + b l - c l)) := by
  calc
    _ = (1 / 2 : ℝ) * (∑ l : Fin 4, r * (G l * (a l + b l - c l))) := by
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem map_affine_volume (y : Coordinates) (ρ : ℝ) (hρ : 0 < ρ) :
    Measure.map (fun x : Coordinates => y + ρ • x) volume =
      ENNReal.ofReal ((ρ ^ 4)⁻¹) • (volume : Measure Coordinates) := by
  let addY : Coordinates → Coordinates := fun x => y + x
  let dilate : Coordinates → Coordinates := fun x => ρ • x
  have hAdd : MeasurePreserving addY volume volume := measurePreserving_add_left volume y
  have hDilate : Measurable dilate := (continuous_id.const_smul ρ).measurable
  have hRank : Module.finrank ℝ Coordinates = 4 := finrank_euclideanSpace_fin
  have hMapDilate : Measure.map dilate volume =
      ENNReal.ofReal ((ρ ^ 4)⁻¹) • (volume : Measure Coordinates) := by
    simpa only [hRank, abs_of_pos (inv_pos.mpr (pow_pos hρ 4))] using
      (Measure.map_addHaar_smul (volume : Measure Coordinates) hρ.ne')
  change Measure.map (addY ∘ dilate) volume = _
  rw [← Measure.map_map hAdd.measurable hDilate, hMapDilate,
    Measure.map_smul _ hAdd.measurable.aemeasurable, hAdd.map_eq]

run_cmd recordBoundary "ACTUAL_AFFINE_VOLUME_DERIVATIVE_AND_COMPACT_ESTIMATE"

set_option linter.unusedTactic false in
theorem the_same_original_rescaling_supplies_its_metric_inverse_christoffel_and_forcing :
let E4 := S4StereographicMetric.E4;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let μ : Measure E4 := volume;
  let D := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) =>
    fderiv ℝ f x (S4StereographicMetric.basis i);
  let Christ := fun (G : E4 → G4) (x : E4) (j i k : Fin 4) =>
    (1 / 2 : ℝ) * ∑ l : Fin 4, (G x)⁻¹ k l *
      (D j (fun z => G z i l) x + D i (fun z => G z j l) x - D l (fun z => G z j i) x);
  ∀ (U : Set E4) (x₀ : E4) (g : E4 → G4),
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ 1 g U → g x₀ = 1 →
    ∃ V : Set E4, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ z ∈ V, 0 < (g z).det) ∧
      let g₀ := fun x => @ite G4 (x ∈ V) (Classical.propDecidable (x ∈ V)) (g x) 1;
      let Γ₀ := fun (x : E4) (j i k : Fin 4) => @ite ℝ (x ∈ V)
        (Classical.propDecidable (x ∈ V)) (Christ g x j i k) 0;
      Measurable g₀ ∧
      (∀ j i, Measurable fun x => (g₀ x)⁻¹ j i) ∧
      (∀ j i k, Measurable fun x => Γ₀ x j i k) ∧
      (∀ x ∈ V, g₀ x = g x ∧ ∀ j i k, Γ₀ x j i k = Christ g₀ x j i k) ∧
      ∀ (y : ℕ → E4) (ρ : ℕ → ℝ),
        Tendsto y atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) → (∀ n, 0 < ρ n) →
        let ψ := fun (n : ℕ) (x : E4) => y n + ρ n • x;
        let gρ := fun n x => g₀ (ψ n x);
        let Γρ := fun n x j i k => ρ n * Γ₀ (ψ n x) j i k;
        (∀ n, Measurable (gρ n)) ∧
        (∀ n j i, Measurable fun x => (gρ n x)⁻¹ j i) ∧
        (∀ n j i k, Measurable fun x => Γρ n x j i k) ∧
        (∀ n x, ψ n x ∈ V →
          gρ n x = g (ψ n x) ∧
          (∀ j i l, D j (fun z => gρ n z i l) x = ρ n * D j (fun z => g z i l) (ψ n x)) ∧
          (∀ j i k, Christ (gρ n) x j i k = Γρ n x j i k)) ∧
        ∀ (K : Set E4), IsCompact K →
          (∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ V) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gρ n x - 1‖ ≤ ε) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4,
            ‖(gρ n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k : Fin 4,
            ‖Γρ n x j i k‖ ≤ ε) ∧
          ∀ (m : ℕ) (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ) (M : ℝ), 0 ≤ M →
            (∀ n c k, AEStronglyMeasurable (ζ n c k) (μ.restrict V)) →
            (∀ n c k, ∀ᵐ x ∂(μ.restrict V), ‖ζ n c k x‖ ≤ M) →
            let ζρ := fun n c k x => @ite ℝ (ψ n x ∈ V)
                (Classical.propDecidable (ψ n x ∈ V)) (ρ n ^ 2 * ζ n c k (ψ n x)) 0;
            (∀ n c k, MemLp (ζρ n c k) ⊤ (μ.restrict K)) ∧
            (∀ n c k, ∀ᵐ x ∂(μ.restrict K), ‖ζρ n c k x‖ ≤ ρ n ^ 2 * M) := by
  intro E4 G4 μ D Christ U x₀ g hU hx₀ hg hg₀
  classical
  let V : Set E4 := U ∩ (fun x => (g x).det) ⁻¹' Ioi (0 : ℝ)
  have hDet : ContinuousOn (fun x => (g x).det) U :=
    (continuous_id.matrix_det).comp_continuousOn hg.continuousOn
  have hV : IsOpen V := hDet.isOpen_inter_preimage hU isOpen_Ioi
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, ?_⟩
    change 0 < (g x₀).det
    rw [hg₀, Matrix.det_one]
    norm_num
  have hVU : V ⊆ U := fun _ hx => hx.1
  have hPosDet (x : E4) (hx : x ∈ V) : 0 < (g x).det := hx.2
  refine ⟨V,hV,hx₀V,hVU,hPosDet,?_⟩
  intro g₀ Γ₀

  have hGFixed (x : E4) (hx : x ∈ V) : g₀ x = g x := by simp only [g₀, ite_eq_left hx]
  have hΓFixed (x : E4) (hx : x ∈ V) (j i k : Fin 4) :
      Γ₀ x j i k = Christ g x j i k := by simp only [Γ₀, ite_eq_left hx]
  have hContGV : ContinuousOn g V := hg.continuousOn.mono hVU
  have hInvCont : ContinuousOn (fun x => (g x)⁻¹) V := by
    intro x hx
    have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hPosDet x hx).ne'
    exact (continuousAt_matrix_inv (g x) hi).comp_continuousWithinAt (hContGV x hx)
  have hInvEntry (j i : Fin 4) : ContinuousOn (fun x => (g x)⁻¹ j i) V :=
    (continuous_apply_apply j i).comp_continuousOn hInvCont
  have hEntry (i l : Fin 4) : ContDiffOn ℝ 1 (fun x => g x i l) U :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp hg i)) l
  have hDCont (j i l : Fin 4) : ContinuousOn (D j (fun x => g x i l)) V :=
    (((hEntry i l).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hVU
  have hChristCont (j i k : Fin 4) : ContinuousOn (fun x => Christ g x j i k) V := by
    unfold Christ
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun l _ =>
      (hInvEntry k l).mul (((hDCont j i l).add (hDCont i j l)).sub (hDCont l j i)))
  have hMeasG : Measurable g₀ := by
    have hEq : g₀ = V.piecewise g (fun _ : E4 => (1 : G4)) := by
      funext x
      by_cases hx : x ∈ V <;> simp [g₀, Set.piecewise, hx]
    rw [hEq]
    exact hContGV.measurable_piecewise continuousOn_const hV.measurableSet
  have hMeasInv (j i : Fin 4) : Measurable (fun x => (g₀ x)⁻¹ j i) := by
    let extended := V.piecewise (fun x => (g x)⁻¹ j i) (fun _ => ((1 : G4)⁻¹) j i)
    have hEq : (fun x => (g₀ x)⁻¹ j i) = extended := by
      funext x
      by_cases hx : x ∈ V <;> simp [extended, g₀, hx]
    rw [hEq]
    exact (hInvEntry j i).measurable_piecewise continuousOn_const hV.measurableSet
  have hMeasChrist (j i k : Fin 4) : Measurable (fun x => Γ₀ x j i k) := by
    have hEq : (fun x => Γ₀ x j i k) =
        V.piecewise (fun x => Christ g x j i k) (fun _ : E4 => (0 : ℝ)) := by
      funext x
      by_cases hx : x ∈ V <;> simp [Γ₀, Set.piecewise, hx]
    rw [hEq]
    exact (hChristCont j i k).measurable_piecewise continuousOn_const hV.measurableSet
  have hOriginal (x : E4) (hx : x ∈ V) :
      g₀ x = g x ∧ ∀ j i k, Γ₀ x j i k = Christ g₀ x j i k := by
    refine ⟨hGFixed x hx, fun j i k => ?_⟩
    have hDerivative (i l : Fin 4) :
        fderiv ℝ (fun z => g₀ z i l) x = fderiv ℝ (fun z => g z i l) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hV.mem_nhds hx] with z hz
      rw [hGFixed z hz]
    rw [hΓFixed x hx]
    simp only [Christ, D, hGFixed x hx, hDerivative]
  run_tac liftM (recordBoundary "POSITIVE_DETERMINANT_NEIGHBORHOOD_AND_MEASURABLE_EXTENSIONS")
  refine ⟨hMeasG,hMeasInv,hMeasChrist,hOriginal,?_⟩
  intro y ρ hy hρ hpos ψ gρ Γρ
  have hAffineCont (n : ℕ) : Continuous (ψ n) :=
    continuous_const.add (continuous_id.const_smul (ρ n))
  have hRead (n : ℕ) (x : E4) (hx : ψ n x ∈ V) : gρ n x = g (ψ n x) :=
    hGFixed (ψ n x) hx
  have hDerivative (n : ℕ) (x : E4) (hx : ψ n x ∈ V) (j i l : Fin 4) :
      D j (fun z => gρ n z i l) x = ρ n * D j (fun z => g z i l) (ψ n x) := by
    have hLocal : (fun z => gρ n z i l) =ᶠ[𝓝 x] (fun z => g (ψ n z) i l) := by
      filter_upwards [(hAffineCont n).continuousAt.eventually (hV.mem_nhds hx)] with z hz
      rw [hRead n z hz]
    have hDifferentiable : DifferentiableAt ℝ (fun z => g z i l) (ψ n x) :=
      ((hEntry i l).differentiableOn (by norm_num) (ψ n x) (hVU hx)).differentiableAt
        (hU.mem_nhds (hVU hx))
    have hChain := hDifferentiable.hasFDerivAt.comp x (affine_derivative (y n) (ρ n) x)
    have hChain' : fderiv ℝ (fun z => g (ψ n z) i l) x =
        (fderiv ℝ (fun z => g z i l) (ψ n x)).comp (ρ n • ContinuousLinearMap.id ℝ E4) :=
      hChain.fderiv
    unfold D
    rw [hLocal.fderiv_eq, hChain']
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
  have hChristScaled (n : ℕ) (x : E4) (hx : ψ n x ∈ V) (j i k : Fin 4) :
      Christ (gρ n) x j i k = Γρ n x j i k := by
    change Christ (gρ n) x j i k = ρ n * Γ₀ (ψ n x) j i k
    rw [hΓFixed (ψ n x) hx]
    simp only [Christ, hRead n x hx, hDerivative n x hx]
    exact scale_christoffel_sum (ρ n) (fun l => (g (ψ n x))⁻¹ k l)
      (fun l => D j (fun z => g z i l) (ψ n x))
      (fun l => D i (fun z => g z j l) (ψ n x))
      (fun l => D l (fun z => g z j i) (ψ n x))
  run_tac liftM (recordBoundary "ACTUAL_AFFINE_DERIVATIVES_AND_CHRISTOFFEL")
  refine ⟨fun n => hMeasG.comp (hAffineCont n).measurable,
    fun n j i => (hMeasInv j i).comp (hAffineCont n).measurable,
    fun n j i k => measurable_const.mul ((hMeasChrist j i k).comp (hAffineCont n).measurable),
    fun n x hx => ⟨hRead n x hx,hDerivative n x hx,hChristScaled n x hx⟩,?_⟩
  intro K hK
  have hUniform {W : Set E4} (hW : W ∈ 𝓝 x₀) :
      ∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ W :=
    affine_eventually_mem y ρ x₀ hy hρ (fun n => (hpos n).le) K hK hW
  have hInV : ∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ V := hUniform (hV.mem_nhds hx₀V)
  have hUniformG (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖gρ n x - 1‖ ≤ ε := by
    have hAt := (hContGV x₀ hx₀V).continuousAt (hV.mem_nhds hx₀V)
    have hNear : {z : E4 | ‖g z - 1‖ < ε} ∈ 𝓝 x₀ := by
      change ∀ᶠ z in 𝓝 x₀, ‖g z - 1‖ < ε
      simpa only [Metric.mem_ball, hg₀, dist_eq_norm] using
        hAt.eventually (Metric.ball_mem_nhds (g x₀) hε)
    filter_upwards [hInV, hUniform hNear] with n hn hεn
    intro x hx
    rw [hRead n x (hn x hx)]
    exact le_of_lt (hεn x hx)
  have hUniformInv (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4, ‖(gρ n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε := by
    have hAll : ∀ᶠ n in atTop, ∀ j i : Fin 4, ∀ x ∈ K,
        ‖(gρ n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε := by
      refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => ?_
      have hAt := ((hInvEntry j i) x₀ hx₀V).continuousAt (hV.mem_nhds hx₀V)
      have hNear : {z : E4 | ‖(g z)⁻¹ j i - (1 : G4) j i‖ < ε} ∈ 𝓝 x₀ := by
        change ∀ᶠ z in 𝓝 x₀, ‖(g z)⁻¹ j i - (1 : G4) j i‖ < ε
        simpa only [Metric.mem_ball, hg₀, inv_one, dist_eq_norm] using
          hAt.eventually (Metric.ball_mem_nhds ((g x₀)⁻¹ j i) hε)
      filter_upwards [hInV, hUniform hNear] with n hn hεn
      intro x hx
      rw [hRead n x (hn x hx)]
      exact le_of_lt (hεn x hx)
    exact hAll.mono fun n hn x hx j i => hn j i x hx
  have hUniformChrist (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k : Fin 4, ‖Γρ n x j i k‖ ≤ ε := by
    have hAll : ∀ᶠ n in atTop, ∀ j i k : Fin 4, ∀ x ∈ K, ‖Γρ n x j i k‖ ≤ ε := by
      refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i =>
        Filter.eventually_all.2 fun k => ?_
      let C := 1 + ‖Christ g x₀ j i k‖
      have hAt := ((hChristCont j i k) x₀ hx₀V).continuousAt (hV.mem_nhds hx₀V)
      have hNear : {z : E4 | ‖Christ g z j i k - Christ g x₀ j i k‖ < 1} ∈ 𝓝 x₀ := by
        change ∀ᶠ z in 𝓝 x₀, ‖Christ g z j i k - Christ g x₀ j i k‖ < 1
        simpa only [Metric.mem_ball, dist_eq_norm] using
          hAt.eventually (Metric.ball_mem_nhds (Christ g x₀ j i k) (by norm_num))
      have hScale : Tendsto (fun n => ρ n * C) atTop (𝓝 0) := by
        simpa only [zero_mul] using hρ.mul_const C
      filter_upwards [hInV,hUniform hNear,hScale.eventually (Iio_mem_nhds hε)] with n hn hNearN hSmallN
      intro x hx
      have hEffect : ‖Christ g (ψ n x) j i k‖ ≤ C := by
        calc
          _ = ‖Christ g (ψ n x) j i k - Christ g x₀ j i k + Christ g x₀ j i k‖ := by
            rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
          _ ≤ C := add_le_add (le_of_lt (hNearN x hx)) (le_refl _)
      change ‖ρ n * Γ₀ (ψ n x) j i k‖ ≤ ε
      rw [hΓFixed (ψ n x) (hn x hx), norm_mul, Real.norm_of_nonneg (hpos n).le]
      exact (mul_le_mul_of_nonneg_left hEffect (hpos n).le).trans (le_of_lt hSmallN)
    exact hAll.mono fun n hn x hx j i k => hn j i k x hx
  run_tac liftM (recordBoundary "COMPACT_UNIFORM_METRIC_INVERSE_AND_CHRISTOFFEL_LIMITS")
  refine ⟨hInV,hUniformG,hUniformInv,hUniformChrist,?_⟩
  intro m ζ M hM hMeas hBound ζρ
  have hForcing (n : ℕ) (c : Fin m) (k : Fin 6) :
      MemLp (ζρ n c k) ⊤ (μ.restrict K) ∧
      ∀ᵐ x ∂(μ.restrict K), ‖ζρ n c k x‖ ≤ ρ n ^ 2 * M := by
    let old := V.indicator (ζ n c k)
    have hOldMeas : AEStronglyMeasurable old μ :=
      (aestronglyMeasurable_indicator_iff hV.measurableSet).mpr (hMeas n c k)
    have hOldBound : ∀ᵐ z ∂μ, ‖old z‖ ≤ M := by
      filter_upwards [(ae_restrict_iff' hV.measurableSet).mp (hBound n c k)] with z hz
      by_cases hzV : z ∈ V
      · simpa only [old, Set.indicator_of_mem hzV] using hz hzV
      · simpa only [old, Set.indicator_of_notMem hzV, norm_zero] using hM
    let chart := (Homeomorph.smulOfNeZero (ρ n) (hpos n).ne').trans (Homeomorph.addLeft (y n))
    have hEmbed : MeasurableEmbedding (ψ n) := chart.measurableEmbedding
    have hAC : Measure.map (ψ n) μ ≪ μ := by
      rw [show Measure.map (ψ n) μ = ENNReal.ofReal (((ρ n) ^ 4)⁻¹) • μ from
        map_affine_volume (y n) (ρ n) (hpos n)]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _
    have hOnMap : ∀ᵐ z ∂Measure.map (ψ n) μ, ‖old z‖ ≤ M :=
      hAC.ae_le hOldBound
    have hOnSource : ∀ᵐ z ∂μ, ‖old (ψ n z)‖ ≤ M := hEmbed.ae_map_iff.mp hOnMap
    have hLiteral : ζρ n c k = fun x => ρ n ^ 2 * old (ψ n x) := by
      funext x
      by_cases hx : ψ n x ∈ V <;> simp [ζρ, old, hx]
    have hMeasSource : AEStronglyMeasurable (ζρ n c k) μ := by
      rw [hLiteral]
      exact ((hOldMeas.mono_ac hAC).comp_measurable hEmbed.measurable).const_mul _
    have hBoundSource : ∀ᵐ z ∂μ, ‖ζρ n c k z‖ ≤ ρ n ^ 2 * M := by
      filter_upwards [hOnSource] with z hz
      rw [hLiteral, norm_mul, Real.norm_of_nonneg (sq_nonneg (ρ n))]
      exact mul_le_mul_of_nonneg_left hz (sq_nonneg (ρ n))
    have hBoundK : ∀ᵐ z ∂(μ.restrict K), ‖ζρ n c k z‖ ≤ ρ n ^ 2 * M :=
      ae_mono Measure.restrict_le_self hBoundSource
    exact ⟨memLp_top_of_bound hMeasSource.restrict _ hBoundK,hBoundK⟩
  exact ⟨fun n c k => (hForcing n c k).1, fun n c k => (hForcing n c k).2⟩

run_cmd recordBoundary "EXACT_METRIC_CHRISTOFFEL_AND_FORCING"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRescalingSuppliesItsActualMetricChristoffelAndForcing
