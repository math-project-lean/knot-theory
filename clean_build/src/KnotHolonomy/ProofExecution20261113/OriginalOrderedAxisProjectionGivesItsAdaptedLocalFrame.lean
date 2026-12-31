import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisProjectionGivesItsAdaptedLocalFrame

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B868:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d8e6d98552a5_B868_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B868" then
    IO.FS.withFile "B868_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev F := Fin 2 → ℂ
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def scale (t : ℝ) (x : E4) : E4 := !₂[x 0, x 1, t * x 2, t * x 3]
private def base (x : E4) : E2 := !₂[x 0, x 1]
private def emb (y : E2) : E4 := !₂[y 0, y 1, 0, 0]
private def radial (x : E4) : E4 := !₂[0, 0, x 2, x 3]

private def baseLinear : E4 →L[ℝ] E2 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      PiLp.proj (p := 2) (β := fun _ : Fin 4 => ℝ) (Fin.castLE (by decide : 2 ≤ 4) i)))

private theorem baseLinear_apply (x : E4) : baseLinear x = base x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem baseLinear_radial (x : E4) : baseLinear (radial x) = 0 := by
  rw [baseLinear_apply]
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem base_scale (t : ℝ) (x : E4) : base (scale t x) = base x := rfl

private theorem emb_smooth : ContDiff ℝ ∞ emb := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun y : E2 => y 0)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ∞ (fun y : E2 => y 1)
    exact contDiff_piLp_apply 2
  · exact contDiff_const
  · exact contDiff_const

private def phases (ell : ℕ) (z : ℂ) : F := ![z ^ (-(ell : ℤ)), z ^ ell]

private theorem phases_distinct {ν ell : ℕ} {z : ℂ} (hPos : 0 < 2 * ell)
    (hLt : 2 * ell < ν) (hz : IsPrimitiveRoot z ν) :
    phases ell z 0 ≠ phases ell z 1 := by
  intro he
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp ((hz.norm'_eq_one (by omega)).trans_ne one_ne_zero)
  have he' : (z ^ ell)⁻¹ = z ^ ell := by
    simpa [phases, zpow_neg, zpow_natCast] using he
  have hp : z ^ (2 * ell) = 1 := calc
    _ = z ^ ell * z ^ ell := by rw [two_mul, pow_add]
    _ = (z ^ ell)⁻¹ * z ^ ell := congrArg (fun a : ℂ => a * z ^ ell) he'.symm
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero ell hz₀)
  exact (not_le_of_gt hLt) (Nat.le_of_dvd hPos ((hz.pow_eq_one_iff_dvd _).mp hp))

private theorem phases_product (ell : ℕ) {z : ℂ} (hz : z ≠ 0) :
    phases ell z 0 * phases ell z 1 = 1 := by
  simpa [phases, zpow_neg, zpow_natCast] using inv_mul_cancel₀ (pow_ne_zero ell hz)

private def projection (D : K) (lam : F) : K :=
  (lam 0 - lam 1)⁻¹ • (D - (lam 1) • (1 : K))

private theorem projection_first (D : K) (lam : F) (hne : lam 0 ≠ lam 1)
    (v : F) (hv : D.mulVec v = (lam 0) • v) : (projection D lam).mulVec v = v := by
  simp only [projection, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hv]
  rw [← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private theorem projection_preserves_first_eigenvalue (D : K) (lam : F) (hne : lam 0 ≠ lam 1)
    (e : Module.Basis (Fin 2) ℂ F) (he : ∀ i : Fin 2, D.mulVec (e i) = (lam i) • e i)
    (v : F) : D.mulVec ((projection D lam).mulVec v) =
      (lam 0) • (projection D lam).mulVec v := by
  let P : K := projection D lam
  have hzero : P.mulVec (e 1) = 0 := by
    simp [P, projection, Matrix.smul_mulVec, Matrix.sub_mulVec, he 1]
  have hLin : D.mulVecLin.comp P.mulVecLin = (lam 0) • P.mulVecLin := by
    apply e.ext
    intro i
    change D.mulVec (P.mulVec (e i)) = (lam 0) • P.mulVec (e i)
    fin_cases i
    · change D.mulVec (P.mulVec (e 0)) = (lam 0) • P.mulVec (e 0)
      have hFirst : P.mulVec (e 0) = e 0 := projection_first D lam hne (e 0) (he 0)
      rw [hFirst]
      exact he 0
    · change D.mulVec (P.mulVec (e 1)) = (lam 0) • P.mulVec (e 1)
      rw [hzero, Matrix.mulVec_zero, smul_zero]
  exact DFunLike.congr_fun hLin v

run_cmd recordBoundary "ORIGINAL_BASE_RETRACTION_AND_ORDERED_SPECTRAL_PROJECTION"

private def lengthSq (v : F) : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)

private def length (v : F) : ℝ := Real.sqrt (lengthSq v)

private def normalized (v : F) : F := fun i => (length v : ℂ)⁻¹ * v i

private def frame (u : F) : K := !![u 0, -(star (u 1)); u 1, star (u 0)]

private theorem lengthSq_positive {v : F} (hv : v ≠ 0) : 0 < lengthSq v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)

private theorem normalized_lengthSq (v : F) (hv : 0 < lengthSq v) :
    lengthSq (normalized v) = 1 := by
  have hSq : length v * length v = lengthSq v := Real.mul_self_sqrt hv.le
  change Complex.normSq ((length v : ℂ)⁻¹ * v 0) +
    Complex.normSq ((length v : ℂ)⁻¹ * v 1) = 1
  simp only [map_mul, map_inv₀, Complex.normSq_ofReal]
  rw [← mul_add, hSq]
  exact inv_mul_cancel₀ hv.ne'

private theorem frame_first_column (u : F) :
    (frame u).mulVec (Pi.single 0 (1 : ℂ)) = u := by
  rw [Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> rfl

private theorem frame_special_unitary (u : F) (hu : lengthSq u = 1) : frame u ∈ G := by
  have hSum : star (u 0) * u 0 + star (u 1) * u 1 = 1 := by
    change (starRingEnd ℂ) (u 0) * u 0 + (starRingEnd ℂ) (u 1) * u 1 = 1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hu
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · change (frame u).conjTranspose * frame u = 1
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · exact hSum
    · change star (u 0) * -(star (u 1)) + star (u 1) * star (u 0) = 0
      ring
    · change star (-(star (u 1))) * u 0 + star (star (u 0)) * u 1 = 0
      rw [star_neg, star_star, star_star]
      ring
    · change star (-(star (u 1))) * -(star (u 1)) + star (star (u 0)) * star (u 0) = 1
      rw [star_neg, star_star, star_star, neg_mul_neg, mul_comm (u 1), mul_comm (u 0), add_comm]
      exact hSum
  · rw [Matrix.det_fin_two]
    change u 0 * star (u 0) - (-(star (u 1))) * u 1 = 1
    rw [neg_mul, sub_neg_eq_add, mul_comm (u 0)]
    exact hSum

private theorem frame_diagonalizes (D : K) (lam : F) (hprod : lam 0 * lam 1 = 1)
    (hD : D ∈ G) (u : F) (hU : frame u ∈ G)
    (hEig : D.mulVec u = (lam 0) • u) :
    (frame u).conjTranspose * D * frame u = Matrix.diagonal lam := by
  let H : K := frame u
  let Q : K := H.conjTranspose * D * H
  have hHAdj : H.conjTranspose * H = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have hQ : Q ∈ G := by
    let HS : G := ⟨H, hU⟩
    let DS : G := ⟨D, hD⟩
    exact ((star HS) * DS * HS).property
  have hHCol : H.mulVec (Pi.single 0 (1 : ℂ)) = u := frame_first_column u
  have hHAdjCol : H.conjTranspose.mulVec u = Pi.single 0 (1 : ℂ) := by
    rw [← hHCol, Matrix.mulVec_mulVec, hHAdj, Matrix.one_mulVec]
  have hQCol : Q.mulVec (Pi.single 0 (1 : ℂ)) = (lam 0) • Pi.single 0 (1 : ℂ) := by
    change ((H.conjTranspose * D) * H).mulVec (Pi.single 0 (1 : ℂ)) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHCol, hEig, Matrix.mulVec_smul, hHAdjCol]
  rw [Matrix.mulVec_single_one] at hQCol
  have h00 : Q 0 0 = lam 0 := by
    simpa [Matrix.col_apply, Pi.smul_apply, Pi.single_apply] using congrFun hQCol 0
  have h10 : Q 1 0 = 0 := by
    simpa [Matrix.col_apply, Pi.smul_apply, Pi.single_apply] using congrFun hQCol 1
  have hNe : lam 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact zero_ne_one hprod
  have hAdjQ : Q.conjTranspose * Q = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hQ).1
  have hOff : star (lam 0) * Q 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h00, h10,
      Matrix.one_apply] using congrArg (fun A : K => A 0 1) hAdjQ
  have h01 : Q 0 1 = 0 := (mul_eq_zero.mp hOff).resolve_left (star_ne_zero.mpr hNe)
  have hLast : Q 1 1 = lam 1 := by
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hQ).2
    rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero] at hdet
    exact mul_left_cancel₀ hNe (hdet.trans hprod.symm)
  change Q = Matrix.diagonal lam
  ext i j
  fin_cases i <;> fin_cases j
  · change Q 0 0 = Matrix.diagonal lam 0 0
    simpa only [Matrix.diagonal_apply_eq] using h00
  · change Q 0 1 = Matrix.diagonal lam 0 1
    exact h01.trans (Matrix.diagonal_apply_ne lam (by decide : (0 : Fin 2) ≠ 1)).symm
  · change Q 1 0 = Matrix.diagonal lam 1 0
    exact h10.trans (Matrix.diagonal_apply_ne lam (by decide : (1 : Fin 2) ≠ 0)).symm
  · change Q 1 1 = Matrix.diagonal lam 1 1
    simpa only [Matrix.diagonal_apply_eq] using hLast

run_cmd recordBoundary "ACTUAL_NORMALIZED_TWO_COLUMNS_AND_ORDERED_SPECIAL_UNITARY_DIAGONAL"

private theorem projected_coord_smooth (O : Set E4) (δ : E4 → K)
    (hδ : ContDiffOn ℝ ∞ δ O) (lam v₀ : F) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => (projection (δ (emb y)) lam).mulVec v₀ i) (emb ⁻¹' O) := by
  have hδ' : ContDiffOn ℝ ∞ (fun y : E2 => δ (emb y)) (emb ⁻¹' O) :=
    hδ.comp emb_smooth.contDiffOn (fun _ hy => hy)
  have hProj : ContDiffOn ℝ ∞ (fun y : E2 => projection (δ (emb y)) lam) (emb ⁻¹' O) := by
    have ha : ContDiffOn ℝ ∞ (fun _ : E2 => (lam 0 - lam 1)⁻¹) (emb ⁻¹' O) := contDiffOn_const
    have hb : ContDiffOn ℝ ∞ (fun _ : E2 => (lam 1) • (1 : K)) (emb ⁻¹' O) := contDiffOn_const
    exact ha.smul (hδ'.sub hb)
  have hEntry (j : Fin 2) :
      ContDiffOn ℝ ∞ (fun y : E2 => projection (δ (emb y)) lam i j) (emb ⁻¹' O) :=
    (contDiffOn_pi.mp ((contDiffOn_pi.mp hProj) i)) j
  change ContDiffOn ℝ ∞ (fun y : E2 => ∑ j : Fin 2, projection (δ (emb y)) lam i j * v₀ j) (emb ⁻¹' O)
  exact ContDiffOn.sum fun j _ => (hEntry j).mul contDiffOn_const

private theorem lengthSq_smooth (v : E2 → F) (S : Set E2)
    (hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => v y i) S) :
    ContDiffOn ℝ ∞ (fun y => lengthSq (v y)) S := by
  have h (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => Complex.normSq (v y i)) S := by
    have hRe : ContDiffOn ℝ ∞ (fun y => (v y i).re) S :=
      Complex.reCLM.contDiff.contDiffOn.comp (hv i) (mapsTo_univ _ _)
    have hIm : ContDiffOn ℝ ∞ (fun y => (v y i).im) S :=
      Complex.imCLM.contDiff.contDiffOn.comp (hv i) (mapsTo_univ _ _)
    exact (hRe.mul hRe).add (hIm.mul hIm)
  exact (h 0).add (h 1)

private theorem frame_smooth (v : E2 → F) (W : Set E2)
    (hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => v y i) W)
    (hPos : ∀ y ∈ W, 0 < lengthSq (v y)) :
    ContDiffOn ℝ ∞ (fun y => frame (normalized (v y))) W := by
  have hSq := lengthSq_smooth v W hv
  have hR : ContDiffOn ℝ ∞ (fun y => length (v y)) W :=
    fun y hy => (hSq y hy).sqrt (hPos y hy).ne'
  have hC : ContDiffOn ℝ ∞ (fun y => (length (v y) : ℂ)) W :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp hR (mapsTo_univ _ _)
  have hInv : ContDiffOn ℝ ∞ (fun y => (length (v y) : ℂ)⁻¹) W :=
    hC.inv fun y hy => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hPos y hy)).ne'
  have hN (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => normalized (v y) i) W := hInv.mul (hv i)
  have hStar (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => star (normalized (v y) i)) W :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffOn.comp (hN i) (mapsTo_univ _ _)
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hN 0
  · exact (hStar 1).neg
  · exact hN 1
  · exact hStar 0

private theorem retracted_frame (O : Set E4) (hO : IsOpen O) (W : Set E2) (hW : IsOpen W)
    (H : E2 → K) (hH : ContDiffOn ℝ ∞ H W) (hG : ∀ y ∈ W, H y ∈ G) :
    let Hup := fun x : E4 => H (base x)
    let O' := O ∩ base ⁻¹' W
    IsOpen O' ∧ ContDiffOn ℝ ∞ Hup O' ∧
      (∀ x ∈ O', Hup x ∈ G ∧ fderiv ℝ Hup x (radial x) = 0) ∧
      ∀ (t : ℝ) (x : E4), Hup (scale t x) = Hup x := by
  intro Hup O'
  have hBase : (fun x : E4 => base x) = baseLinear := funext fun x => (baseLinear_apply x).symm
  have hBaseSmooth : ContDiff ℝ ∞ base := by
    change ContDiff ℝ ∞ (fun x => base x)
    rw [hBase]
    exact baseLinear.contDiff
  have hOpen : IsOpen O' := hO.inter (hW.preimage hBaseSmooth.continuous)
  have hUpEq : Hup = H ∘ baseLinear := funext fun x => congrArg H (baseLinear_apply x).symm
  refine ⟨hOpen, hH.comp hBaseSmooth.contDiffOn (fun _ hx => hx.2), ?_, ?_⟩
  · intro x hx
    refine ⟨hG (base x) hx.2, ?_⟩
    have hy : baseLinear x ∈ W := by rw [baseLinear_apply]; exact hx.2
    have hDiff : DifferentiableAt ℝ H (baseLinear x) :=
      (hH.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
    have hFD : HasFDerivAt Hup ((fderiv ℝ H (baseLinear x)).comp baseLinear) x := by
      rw [hUpEq]
      exact hDiff.hasFDerivAt.comp x baseLinear.hasFDerivAt
    calc
      _ = ((fderiv ℝ H (baseLinear x)).comp baseLinear) (radial x) :=
        DFunLike.congr_fun hFD.fderiv (radial x)
      _ = 0 := by rw [ContinuousLinearMap.comp_apply, baseLinear_radial, map_zero]
  · intro t x
    exact congrArg H (base_scale t x)

run_cmd recordBoundary "SMOOTH_NATIVE_FRAME_AND_ZERO_RADIAL_DERIVATIVE"
private theorem adapted_frame (lam : F) (hDistinct : lam 0 ≠ lam 1)
    (hProd : lam 0 * lam 1 = 1) (O : Set E4) (hO : IsOpen O) (δ : E4 → K)
    (hδ : ContDiffOn ℝ ∞ δ O) (hG : ∀ x ∈ O, δ x ∈ G)
    (hEig : ∀ y : E2, emb y ∈ O → ∃ e : Module.Basis (Fin 2) ℂ F,
      ∀ i : Fin 2, (δ (emb y)).mulVec (e i) = (lam i) • e i)
    (y₀ : E2) (hy₀ : emb y₀ ∈ O) :
    ∃ (v₀ : F) (W : Set E2) (H : E2 → K),
      v₀ ≠ 0 ∧ (δ (emb y₀)).mulVec v₀ = (lam 0) • v₀ ∧
      IsOpen W ∧ y₀ ∈ W ∧ W ⊆ emb ⁻¹' O ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ y ∈ W,
        let v := (projection (δ (emb y)) lam).mulVec v₀
        0 < length v ∧ H y = frame (normalized v) ∧ H y ∈ G ∧
        (H y).conjTranspose * δ (emb y) * H y = Matrix.diagonal lam) ∧
      let Hup := fun x : E4 => H (base x)
      let O' := O ∩ base ⁻¹' W
      IsOpen O' ∧ ContDiffOn ℝ ∞ Hup O' ∧
      (∀ x ∈ O', Hup x ∈ G ∧ fderiv ℝ Hup x (radial x) = 0) ∧
      ∀ (t : ℝ) (x : E4), Hup (scale t x) = Hup x := by
  obtain ⟨e₀, he₀⟩ := hEig y₀ hy₀
  let v₀ : F := e₀ 0
  let v : E2 → F := fun y => (projection (δ (emb y)) lam).mulVec v₀
  let S : Set E2 := emb ⁻¹' O
  let W : Set E2 := S ∩ (fun y => lengthSq (v y)) ⁻¹' Ioi 0
  let H : E2 → K := fun y => frame (normalized (v y))
  have hv₀ : v₀ ≠ 0 := e₀.ne_zero 0
  have hv₀' : (δ (emb y₀)).mulVec v₀ = (lam 0) • v₀ := he₀ 0
  have hvAt : v y₀ = v₀ := projection_first _ _ hDistinct _ hv₀'
  have hvSmooth (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => v y i) S :=
    projected_coord_smooth O δ hδ lam v₀ i
  have hW : IsOpen W := (lengthSq_smooth v S hvSmooth).continuousOn.isOpen_inter_preimage
    (hO.preimage emb_smooth.continuous) isOpen_Ioi
  have hyW : y₀ ∈ W := by
    refine ⟨hy₀, ?_⟩
    change 0 < lengthSq (v y₀)
    rw [hvAt]
    exact lengthSq_positive hv₀
  have hHW : ContDiffOn ℝ ∞ H W :=
    frame_smooth v W (fun i => (hvSmooth i).mono inter_subset_left) (fun _ hy => hy.2)
  have hHG (y : E2) (hy : y ∈ W) : H y ∈ G :=
    frame_special_unitary _ (normalized_lengthSq _ hy.2)
  refine ⟨v₀, W, H, hv₀, hv₀', hW, hyW, inter_subset_left, hHW, ?_, retracted_frame O hO W hW H hHW hHG⟩
  intro y hy
  have hPv : (δ (emb y)).mulVec (v y) = (lam 0) • v y := by
    obtain ⟨e, he⟩ := hEig y hy.1
    exact projection_preserves_first_eigenvalue _ _ hDistinct e he v₀
  have hNu : (δ (emb y)).mulVec (normalized (v y)) = (lam 0) • normalized (v y) := by
    change (δ (emb y)).mulVec ((length (v y) : ℂ)⁻¹ • v y) =
      (lam 0) • ((length (v y) : ℂ)⁻¹ • v y)
    rw [Matrix.mulVec_smul, hPv, smul_comm]
  exact ⟨Real.sqrt_pos.2 hy.2, rfl, hHG y hy,
    frame_diagonalizes _ _ hProd (hG (emb y) hy.1) _ (hHG y hy) hNu⟩

run_cmd recordBoundary "SAME_LOCAL_ORDERED_AXIS_FRAME_ASSEMBLED"


theorem the_original_ordered_axis_projection_gives_its_adapted_local_frame :
let E4 := S4StereographicMetric.E4;
let E2 := EuclideanSpace ℝ (Fin 2);
let F := Fin 2 → ℂ;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
let scale := fun (t : ℝ) (x : E4) => (!₂[x 0,x 1,t * x 2,t * x 3] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let emb := fun y : E2 => (!₂[y 0,y 1,0,0] : E4);
let radial := fun x : E4 => (!₂[0,0,x 2,x 3] : E4);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let lambda : Fin 2 → ℂ := ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  let τ : K := Matrix.diagonal lambda;
  ∀ (O : Set E4), IsOpen O →
    ∀ δ : E4 → K, ContDiffOn ℝ ∞ δ O →
      (∀ x ∈ O, δ x ∈ G) →
      (∀ (y : E2), emb y ∈ O → ∃ e : Module.Basis (Fin 2) ℂ F,
        ∀ i : Fin 2, (δ (emb y)).mulVec (e i) = (lambda i) • e i) →
      let P := fun y : E2 => (lambda 0 - lambda 1)⁻¹ •
        (δ (emb y) - (lambda 1) • (1 : K));
      ∀ (y₀ : E2), emb y₀ ∈ O →
        ∃ (v₀ : F) (W : Set E2) (H : E2 → K),
          v₀ ≠ 0 ∧ (δ (emb y₀)).mulVec v₀ = (lambda 0) • v₀ ∧
          IsOpen W ∧ y₀ ∈ W ∧ W ⊆ emb ⁻¹' O ∧ ContDiffOn ℝ ∞ H W ∧
          (∀ y ∈ W,
            let v := (P y).mulVec v₀;
            let r := Real.sqrt (Complex.normSq (v 0) + Complex.normSq (v 1));
            let u := fun i : Fin 2 => (r : ℂ)⁻¹ * v i;
            0 < r ∧ H y = !![u 0, -(star (u 1)); u 1, star (u 0)] ∧
            H y ∈ G ∧ (H y).conjTranspose * δ (emb y) * H y = τ) ∧
          let Hup := fun x : E4 => H (base x);
          let O' := O ∩ base ⁻¹' W;
          IsOpen O' ∧ ContDiffOn ℝ ∞ Hup O' ∧
          (∀ x ∈ O', Hup x ∈ G ∧ fderiv ℝ Hup x (radial x) = 0) ∧
          ∀ (t : ℝ) (x : E4), Hup (scale t x) = Hup x := by
  intro E4₀ E2₀ F₀ K₀ G₀ scale₀ base₀ emb₀ radial₀ ν ell hPos hLt ζ lambda τ O hO δ hδ hG hEig P y₀ hy₀
  have hν : 0 < ν := hPos.trans hLt
  have hRoot : IsPrimitiveRoot ζ ν := Complex.isPrimitiveRoot_exp ν hν.ne'
  have hZn : ζ ≠ 0 := norm_ne_zero_iff.mp ((hRoot.norm'_eq_one hν.ne').trans_ne one_ne_zero)
  have hDistinct : phases ell ζ 0 ≠ phases ell ζ 1 := phases_distinct hPos hLt hRoot
  have hProd : phases ell ζ 0 * phases ell ζ 1 = 1 := phases_product ell hZn
  dsimp only [E4₀, E2₀, F₀, K₀, G₀, scale₀, base₀, emb₀, radial₀, lambda, τ, P] at hδ hG hEig hy₀ ⊢
  exact adapted_frame (phases ell ζ) hDistinct hProd O hO δ hδ hG hEig y₀ hy₀

run_cmd recordBoundary "EXACT_ORIGINAL_ORDERED_FRAME_CONTRACT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisProjectionGivesItsAdaptedLocalFrame
