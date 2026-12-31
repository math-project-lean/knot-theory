import KnotHolonomy.ProofExecution20261113.S4SameNativeNormalMetricAndVolumeJets
import KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapReadback

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameJointNormalMetricAndRadialVolumeJet


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B715:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b23d79b22c0c_B715_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem first_slot_slice_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 × E4 → V) (x y : E4) (hf : DifferentiableAt ℝ f (x, y)) (v : E4) :
    fderiv ℝ (fun t : E4 => f (t, y)) x v = fderiv ℝ f (x, y) (v, (0 : E4)) := by
  have hSlice : HasFDerivAt (fun t : E4 => (t, y))
      ((ContinuousLinearMap.id ℝ E4).prod (0 : E4 →L[ℝ] E4)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp x hSlice).fderiv v

private theorem pullback_fst_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (z : E4 × E4) (hf : DifferentiableAt ℝ f z.1) (v : E4) :
    fderiv ℝ (fun w : E4 × E4 => f w.1) z (v, (0 : E4)) = fderiv ℝ f z.1 v := by
  exact DFunLike.congr_fun
    (hf.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ E4 E4).hasFDerivAt).fderiv (v, 0)

private theorem direction_smooth_on {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (E4 × E4)} (hU : IsOpen U) {f : E4 × E4 → V}
    (hf : ContDiffOn ℝ ∞ f U) (v : E4 × E4) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem determinant_smooth_on (G : E4 × E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (E4 × E4)) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (G x).det) U := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => hG (σ i) i)

private theorem inverse_entry_smooth_on (G : E4 × E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (E4 × E4)) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hDet : ∀ x ∈ U, (G x).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G x)) i j) U := by
  classical
  have hAdj : ContDiffOn ℝ ∞ (fun x => (G x).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    apply determinant_smooth_on
    intro k l
    by_cases hkj : k = j
    · simp only [Matrix.updateRow_apply, hkj, ite_true]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact hG k l
  have hInv : ContDiffOn ℝ ∞ (fun x => ((G x).det)⁻¹) U :=
    (determinant_smooth_on G U hG).inv hDet
  exact (hInv.mul hAdj).congr fun x _ => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv, smul_eq_mul]

run_cmd recordBoundary "JOINT_DERIVATIVE_AND_TRUE_ADJUGATE_INVERSE"

private theorem radial_amplitude_jets_in_first_slot {B Y : Set E4}
    (hB : IsOpen B) (hY : IsOpen Y) (h0 : (0 : E4) ∈ B)
    (y : E4) (hy : y ∈ Y) (A : E4 → ℝ) (hA : ContDiffOn ℝ ∞ A B)
    (hFirst : ∀ v : E4, fderiv ℝ A 0 v = 0)
    (hHess : ∀ v w : E4, ((fderiv ℝ (fderiv ℝ A) 0) v) w = (1 / 2 : ℝ) * inner ℝ v w) :
    let a := fun z : E4 × E4 => A z.1
    let d := fun (i : Fin 4) (f : E4 × E4 → ℝ) (z : E4 × E4) =>
      fderiv ℝ f z (S4StereographicMetric.basis i, (0 : E4))
    (∀ i, d i a (0, y) = 0) ∧ (∑ i : Fin 4, d i (d i a) (0, y)) = 2 := by
  intro a d
  let b := S4StereographicMetric.basis
  have hDerivA : ContDiffOn ℝ ∞ (fderiv ℝ A) B := hA.fderiv_of_isOpen hB (by simp)
  have hRead (i : Fin 4) (z : E4 × E4) (hz : z.1 ∈ B) :
      d i a z = fderiv ℝ A z.1 (b i) :=
    pullback_fst_derivative A z ((hA.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)) (b i)
  refine ⟨fun i => (hRead i (0, y) h0).trans (hFirst (b i)), ?_⟩
  have hSecond (i : Fin 4) : d i (d i a) (0, y) = (1 / 2 : ℝ) := by
    have hGerm : d i a =ᶠ[𝓝 (0, y)] (fun z : E4 × E4 => fderiv ℝ A z.1 (b i)) := by
      filter_upwards [(hB.prod hY).mem_nhds (show (0, y) ∈ B ×ˢ Y from ⟨h0, hy⟩)] with z hz
      exact hRead i z hz.1
    let ev : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
    have hDA : DifferentiableAt ℝ (fderiv ℝ A) (0 : E4) :=
      (hDerivA.contDiffAt (hB.mem_nhds h0)).differentiableAt (by simp)
    have hEval : DifferentiableAt ℝ (fun x => fderiv ℝ A x (b i)) (0 : E4) :=
      ev.differentiableAt.comp 0 hDA
    have hEvalValue :
        fderiv ℝ (fun x => fderiv ℝ A x (b i)) 0 (b i) =
          (fderiv ℝ (fderiv ℝ A) 0 (b i)) (b i) :=
      DFunLike.congr_fun (ev.hasFDerivAt.comp 0 hDA.hasFDerivAt).fderiv (b i)
    have hUnit : inner ℝ (b i) (b i) = 1 := by
      change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 1
      rw [← EuclideanSpace.basisFun_apply (Fin 4) ℝ i]
      simp
    change fderiv ℝ (d i a) (0, y) (b i, (0 : E4)) = _
    rw [hGerm.fderiv_eq, pullback_fst_derivative _ (0, y) hEval (b i),
      hEvalValue, hHess, hUnit, mul_one]
  simp only [hSecond]
  norm_num

run_cmd recordBoundary "EXACT_FIRST_SLOT_RADIAL_AMPLITUDE_TRACE"

theorem the_same_joint_normal_gram_christoffel_and_density_have_the_exact_radial_jets :
  ∀ (c : Bool) (r : ℝ), 0 < r → r < Real.pi / 2 →
  ∀ (O Y : Set E4), IsOpen Y →
  ∀ (N : E4 × E4 → S4) (F : E4 × E4 → E4),
    (∀ z : E4 × E4, (N z : E5) = Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4) : E5) +
      Real.sinc ‖z.1‖ • ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1)) →
  let Ba := Metric.ball (0 : E4) r;
  let Ω := Ba ×ˢ Y;
  ContDiffOn ℝ ∞ F Ω →
  (∀ z ∈ Ω, F z ∈ O ∧ sphereMap c (F z) = N z) →
  let Z := E4 × E4;
  let bN := S4StereographicMetric.basis;
  let nD := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (bN i);
  let metricN := fun (z : Z) (i j : Fin 4) => inner ℝ (nD i z) (nD j z);
  let gramN : Z → Matrix (Fin 4) (Fin 4) ℝ := metricN;
  let giN := fun (i j : Fin 4) (z : Z) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramN z)) i j;
  let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) => fderiv ℝ f z (bN i, (0 : E4));
  let lcN := fun (k i j : Fin 4) (z : Z) => (1 / 2 : ℝ) * ∑ l : Fin 4,
    giN k l z * (dR i (fun w => metricN w j l) z +
      dR j (fun w => metricN w i l) z - dR l (fun w => metricN w i j) z);
  let J := fun z : Z => Real.sinc ‖z.1‖ ^ 3;
  let a := fun z : Z => (Real.sqrt (J z))⁻¹;
  ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω ∧
  (∀ z ∈ Ω, ∀ i, nD i z = fderiv ℝ (fun w : Z => (N w : E5)) z (bN i, (0 : E4))) ∧
  (∀ i, ContDiffOn ℝ ∞ (nD i) Ω) ∧
  (∀ i j, ContDiffOn ℝ ∞ (fun z => metricN z i j) Ω ∧ ContDiffOn ℝ ∞ (giN i j) Ω) ∧
  (∀ k i j, ContDiffOn ℝ ∞ (lcN k i j) Ω) ∧
  ContDiffOn ℝ ∞ J Ω ∧ ContDiffOn ℝ ∞ a Ω ∧
  (∀ z ∈ Ω, Matrix.det (gramN z) = J z ^ 2 ∧ 0 < J z ∧ a z ≠ 0) ∧
  (∀ y ∈ Y, J (0,y) = 1 ∧ a (0,y) = 1 ∧
    (∀ i, dR i a (0,y) = 0) ∧
    (∑ i : Fin 4, dR i (dR i a) (0,y)) = 2 ∧
    (∀ i j, giN i j (0,y) = if i = j then 1 else 0) ∧
    (∀ k i j, lcN k i j (0,y) = 0)) := by
  intro c r hr hrHalf O Y hY N F hN Ba Ω hF hChart Z bN nD metricN gramN giN dR lcN J a
  have hBa : IsOpen Ba := Metric.isOpen_ball
  have hΩ : IsOpen Ω := hBa.prod hY
  have h0 : (0 : E4) ∈ Ba := Metric.mem_ball_self hr
  let Nambient : Z → E5 := fun z => (N z : E5)
  have hNAmbient : ContDiffOn ℝ ∞ Nambient Ω := by
    have hSphere : ContDiff ℝ ∞ (fun t : E4 => (sphereMap c t : E5)) :=
      ((contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).comp (sphereMap_smooth c ∞)).contDiff
    exact (hSphere.comp_contDiffOn hF).congr
      (fun z hz => congrArg Subtype.val (hChart z hz).2.symm)
  have hD (z : Z) (hz : z ∈ Ω) (i : Fin 4) :
      nD i z = fderiv ℝ Nambient z (bN i, (0 : E4)) :=
    first_slot_slice_derivative Nambient z.1 z.2
      ((hNAmbient.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)) (bN i)
  have hDn (i : Fin 4) : ContDiffOn ℝ ∞ (nD i) Ω :=
    (direction_smooth_on hΩ hNAmbient (bN i, 0)).congr (fun z hz => hD z hz i)
  have hG (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => metricN z i j) Ω :=
    (hDn i).inner ℝ (hDn j)
  run_tac do liftM (recordBoundary "SAME_PHYSICAL_AMBIENT_MAP_AND_JOINT_FIRST_COLUMNS")
  let Jslice : E4 → ℝ := fun x => Real.sinc ‖x‖ ^ 3
  let Aslice : E4 → ℝ := fun x => (Real.sqrt (Jslice x))⁻¹
  have hSlices (y : E4) (hy : y ∈ Y) :
      (∀ x ∈ Ba, Matrix.det (gramN (x, y)) = Jslice x ^ 2 ∧ 0 < Jslice x) ∧
      (∀ i j, giN i j (0, y) = if i = j then 1 else 0) ∧
      (∀ i j h : Fin 4, fderiv ℝ (fun x => metricN (x, y) i j) 0 (bN h) = 0) ∧
      ContDiff ℝ ∞ Jslice ∧ ContDiffOn ℝ ∞ Aslice Ba ∧
      Jslice 0 = 1 ∧ Aslice 0 = 1 ∧
      (∀ v : E4, fderiv ℝ Aslice 0 v = 0) ∧
      (∀ v w : E4, ((fderiv ℝ (fderiv ℝ Aslice) 0) v) w = (1 / 2 : ℝ) * inner ℝ v w) := by
    obtain ⟨⟨e, he⟩, _⟩ :=
      S4SamePhysicalNormalCapReadback.the_same_native_normal_coordinates_supply_the_exact_spherical_cap_and_chart_range
        c r hr hrHalf O Y N F hN hChart y hy
    let Nslice : E4 → S4 := fun x => N (x, y)
    have hIsometry (x : E4) : (Nslice x : E5) =
        Real.cos ‖x‖ • (sphereMap c y : E5) +
          Real.sinc ‖x‖ • ((e x : (ℝ ∙ (sphereMap c y : E5))ᗮ) : E5) := by
      rw [he x]
      exact hN (x, y)
    obtain ⟨_, _, _, hDet, _, hDelta, hGrad, _, hJs, hAs, hJs0, hAs0, hFirst, hSecond, _⟩ :=
      S4SameNativeNormalMetricAndVolumeJets.the_actual_normal_exponential_has_the_round_metric_and_volume_jets_used_by_the_heat_coefficients
        (sphereMap c y) e Nslice hIsometry r hr hrHalf
    exact ⟨fun x hx => ⟨(hDet x hx).1, (hDet x hx).2.1⟩, hDelta, hGrad, hJs, hAs,
      hJs0, hAs0, fun v => (hFirst v).2, fun v w => (hSecond v w).2⟩
  run_tac do liftM (recordBoundary "ACTUAL_FIXED_CENTRE_B687_ISOMETRY_AND_B691_JETS")
  have hVolume (z : Z) (hz : z ∈ Ω) : Matrix.det (gramN z) = J z ^ 2 ∧ 0 < J z ∧ a z ≠ 0 := by
    obtain ⟨hDet, _⟩ := hSlices z.2 hz.2
    have hAt := hDet z.1 hz.1
    exact ⟨hAt.1, hAt.2, inv_ne_zero (Real.sqrt_pos.mpr hAt.2).ne'⟩
  have hGi (i j : Fin 4) : ContDiffOn ℝ ∞ (giN i j) Ω :=
    inverse_entry_smooth_on gramN Ω hG (fun z hz => by
      obtain ⟨hDet, hPos, _⟩ := hVolume z hz
      rw [hDet]
      exact pow_ne_zero 2 hPos.ne') i j
  have hLC (k i j : Fin 4) : ContDiffOn ℝ ∞ (lcN k i j) Ω := by
    have hd (i j l : Fin 4) : ContDiffOn ℝ ∞ (dR i (fun z => metricN z j l)) Ω :=
      direction_smooth_on hΩ (hG j l) (bN i, 0)
    exact contDiffOn_const.mul (ContDiffOn.sum fun l _ =>
      (hGi k l).mul (((hd i j l).add (hd j i l)).sub (hd l i j)))
  have hJs : ContDiffOn ℝ ∞ J Ω := by
    intro z hz
    obtain ⟨_, _, _, hJ, _⟩ := hSlices z.2 hz.2
    exact (hJ.comp contDiff_fst).contDiffWithinAt
  have hAs : ContDiffOn ℝ ∞ a Ω :=
    (hJs.sqrt (fun z hz => (hVolume z hz).2.1.ne')).inv
      (fun z hz => (Real.sqrt_pos.mpr (hVolume z hz).2.1).ne')
  refine ⟨hNAmbient, hD, hDn, fun i j => ⟨hG i j, hGi i j⟩, hLC, hJs, hAs, hVolume, ?_⟩
  intro y hy
  obtain ⟨_, hDelta, hGrad, _, haOn, hJ0, ha0, hFirst, hSecond⟩ := hSlices y hy
  have hCenter : (0, y) ∈ Ω := ⟨h0, hy⟩
  have hdg (i j k : Fin 4) : dR k (fun z => metricN z i j) (0, y) = 0 := by
    have hDiff : DifferentiableAt ℝ (fun z => metricN z i j) (0, y) :=
      ((hG i j).contDiffAt (hΩ.mem_nhds hCenter)).differentiableAt (by simp)
    exact (first_slot_slice_derivative _ 0 y hDiff (bN k)).symm.trans (hGrad i j k)
  have hlc0 (k i j : Fin 4) : lcN k i j (0, y) = 0 := by
    simp [lcN, hdg]
  obtain ⟨hAFirst, hATrace⟩ :=
    radial_amplitude_jets_in_first_slot hBa hY h0 y hy Aslice haOn hFirst hSecond
  exact ⟨hJ0, ha0, hAFirst, hATrace, hDelta, hlc0⟩

run_cmd recordBoundary "JOINT_METRIC_AND_ACTUAL_RADIAL_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameJointNormalMetricAndRadialVolumeJet
