import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 25000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1313:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ea512c59eb3a_B1313_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

-- Both helpers are from the unchanged affine construction in the pinned parents.
local elab "sameAffine1182% " key:str : term => do
  let mod := "KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests".toName
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

local elab "sameAffine1167% " key:str : term => do
  let mod := "KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2".toName
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private theorem affine_l2_equiv {F A : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (iso : F ≃ₗᵢ[ℝ] A)
    (e : E4 ≃ᵐ E4) (mK mQ : Measure E4) {mass : ℝ} (hm : 0 < mass)
    (hcoord : MeasurePreserving e mK (ENNReal.ofReal mass • mQ)) :
    ∃ r : Lp F 2 mQ ≃L[ℝ] Lp A 2 mK,
      (∀ f : Lp F 2 mQ, (fun x => r f x) =ᵐ[mK] fun x => iso (f (e x))) ∧
      (∀ f : Lp A 2 mK, (fun x => r.symm f x) =ᵐ[mQ] fun x => iso.symm (f (e.symm x))) ∧
      (∀ f : Lp F 2 mQ, ‖r f‖ = Real.sqrt mass * ‖f‖) ∧
      ∀ f : Lp A 2 mK, ‖r.symm f‖ = (Real.sqrt mass)⁻¹ * ‖f‖ := by
  have hmNe : ENNReal.ofReal mass ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hForward {P : E4 → Prop} (h : ∀ᵐ x ∂mQ, P x) : ∀ᵐ x ∂mK, P (e x) := by
    apply hcoord.quasiMeasurePreserving.ae
    rwa [Measure.ae_ennreal_smul_measure_eq hmNe]
  have hBackward {P : E4 → Prop} (h : ∀ᵐ x ∂mK, P x) : ∀ᵐ x ∂mQ, P (e.symm x) := by
    have h' := (hcoord.symm e).quasiMeasurePreserving.ae h
    rwa [Measure.ae_ennreal_smul_measure_eq hmNe] at h'
  obtain ⟨read,ret,hRead,hRet,hRetNorm,_,_,_⟩ :=
    (sameAffine1167% "chart_l2") (C := F) mK mQ e e.symm univ MeasurableSet.univ
      e.measurableEmbedding hm (by simpa only [Measure.restrict_univ] using hcoord)
      e.left_inv (Eventually.of_forall fun x => ⟨e.apply_symm_apply x, mem_univ _⟩)
  let toColor : F →L[ℝ] A := iso.toContinuousLinearEquiv.toContinuousLinearMap
  let fromColor : A →L[ℝ] F := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let fwd := (toColor.compLpL 2 mK).comp ret
  let rev := read.comp (fromColor.compLpL 2 mK)
  have hFwd (f : Lp F 2 mQ) : (fun x => fwd f x) =ᵐ[mK] fun x => iso (f (e x)) := by
    filter_upwards [toColor.coeFn_compLpL (ret f),hRet f] with x hA hF
    change fwd f x = toColor (ret f x) at hA
    rw [indicator_univ] at hF
    exact hA.trans (congrArg iso hF)
  have hRev (f : Lp A 2 mK) : (fun x => rev f x) =ᵐ[mQ] fun x => iso.symm (f (e.symm x)) := by
    filter_upwards [hRead (fromColor.compLpL 2 mK f),
      hBackward (fromColor.coeFn_compLpL f)] with x hF hA
    exact hF.trans hA
  have hLeft : LeftInverse rev fwd := by
    intro f
    apply Lp.ext
    filter_upwards [hRev (fwd f), hBackward (hFwd f)] with x hR hF
    change rev (fwd f) x = iso.symm (fwd f (e.symm x)) at hR
    change fwd f (e.symm x) = iso (f (e (e.symm x))) at hF
    rw [hR,hF,e.apply_symm_apply,iso.symm_apply_apply]
  have hRight : RightInverse rev fwd := by
    intro f
    apply Lp.ext
    filter_upwards [hFwd (rev f), hForward (hRev f)] with x hF hR
    change fwd (rev f) x = iso (rev f (e x)) at hF
    change rev f (e x) = iso.symm (f (e.symm (e x))) at hR
    rw [hF,hR,e.symm_apply_apply,iso.apply_symm_apply]
  let r := ContinuousLinearEquiv.equivOfInverse fwd rev hLeft hRight
  have hNormFwd (f : Lp F 2 mQ) : ‖fwd f‖ = Real.sqrt mass * ‖f‖ := by
    have hEq : eLpNorm (fwd f) 2 mK = eLpNorm (ret f) 2 mK := by
      apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (fwd f)) (Lp.aestronglyMeasurable (ret f))
      filter_upwards [toColor.coeFn_compLpL (ret f)] with x hx
      change fwd f x = iso (ret f x) at hx
      rw [hx,iso.norm_map]
    rw [← hRetNorm f, Lp.norm_def, Lp.norm_def, hEq]
  refine ⟨r,hFwd,hRev,hNormFwd,?_⟩
  intro f
  change ‖rev f‖ = (Real.sqrt mass)⁻¹ * ‖f‖
  have hNormBack := hNormFwd (rev f)
  rw [hRight f] at hNormBack
  rw [hNormBack, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hm).ne', one_mul]

run_cmd recordBoundary "ACTUAL_AFFINE_L2_EQUIVALENCE_BOTH_REPRESENTATIVES_AND_EXACT_NORMS"

private theorem restrict_l2 {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (vol : Measure E4) {Q W : Set E4} (hQW : Q ⊆ W) :
    ∃ res : Lp F 2 (vol.restrict W) →L[ℝ] Lp F 2 (vol.restrict Q),
      ‖res‖ ≤ 1 ∧
      ∀ f : Lp F 2 (vol.restrict W), (fun x => res f x) =ᵐ[vol.restrict Q] fun x => f x := by
  rw [← Measure.restrict_restrict_of_subset (μ := vol) hQW]
  let res := LpToLpRestrictCLM E4 F ℝ (vol.restrict W) 2 Q
  refine ⟨res,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,
    fun f => LpToLpRestrictCLM_coeFn ℝ Q f⟩
  intro f
  rw [one_mul]
  exact norm_Lp_toLp_restrict_le Q f

private theorem lp_row_ae {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) (coeff : Fin 4 → ℝ) (du : Fin 4 → Lp F 2 μ) :
    (fun x => (∑ j, coeff j • du j : Lp F 2 μ) x) =ᵐ[μ]
      fun x => ∑ j, coeff j • du j x := by
  have hSmul : ∀ᵐ x ∂μ, ∀ j : Fin 4, (coeff j • du j : Lp F 2 μ) x = coeff j • du j x :=
    eventually_all.2 (fun j => Lp.coeFn_smul (coeff j) (du j))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => coeff j • du j),hSmul] with x hSum hMul
  apply hSum.trans
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hMul j)

run_cmd recordBoundary "RESTRICTION_CONTRACTION_AND_ACTUAL_FINITE_L2_ROWS"

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedTactic false in
theorem the_literal_affine_restriction_is_linear_on_the_same_six_actual_L2_inputs :
∀ (F A : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (iso : F ≃ₗᵢ[ℝ] A),
  let V := EuclideanSpace ℝ (Fin 4);
  let vol := (volume : Measure V);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ∀ (x₀ : V) (L : V ≃L[ℝ] V),
    let coord := fun x : V => x₀ + L x;
    let back := fun x : V => L.symm (x - x₀);
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac → Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol →
    ∀ (W Q : Set V), MeasurableSet W → MeasurableSet Q → Q ⊆ W →
      let K := back '' Q;
      let mW := vol.restrict W;
      let mQ := vol.restrict Q;
      let mK := vol.restrict K;
      let LW := Lp F 2 mW;
      let LQ := Lp F 2 mQ;
      let LK := Lp A 2 mK;
      MeasurableSet K ∧
      MeasurePreserving coord mK (ENNReal.ofReal (jac⁻¹) • mQ) ∧
      MeasurePreserving back (ENNReal.ofReal (jac⁻¹) • mQ) mK ∧
      ∃ (res : LW →L[ℝ] LQ) (r : LQ ≃L[ℝ] LK)
          (J : (LW × (LW × (Fin 4 → LW))) →L[ℝ] (LK × (LK × (Fin 4 → LK)))),
        ‖res‖ ≤ 1 ∧
        (∀ f : LW, (fun x : V => res f x) =ᵐ[mQ] fun x => f x) ∧
        (∀ f : LQ, (fun x : V => r f x) =ᵐ[mK] fun x => iso (f (coord x))) ∧
        (∀ f : LK, (fun x : V => r.symm f x) =ᵐ[mQ] fun x => iso.symm (f (back x))) ∧
        (∀ f : LQ, ‖r f‖ = Real.sqrt (jac⁻¹) * ‖f‖) ∧
        (∀ f : LK, ‖r.symm f‖ = Real.sqrt jac * ‖f‖) ∧
        ∀ (u y : LW) (du : Fin 4 → LW),
          let a := J (u,y,du);
          (fun x : V => a.1 x) =ᵐ[mK] (fun x => iso (u (coord x))) ∧
          (fun x : V => a.2.1 x) =ᵐ[mK] (fun x => iso (y (coord x))) ∧
          ∀ i : Fin 4, (fun x : V => a.2.2 i x) =ᵐ[mK] fun x =>
            iso (∑ j : Fin 4, (L (d i)).ofLp j • du j (coord x)) := by
  intro F A _ _ _ _ iso V vol d x₀ L coord back jac hJac hMap W Q hW hQ hQW K mW mQ mK LW LQ LK
  let home : V ≃ₜ V := (sameAffine1182% "chartHomeomorph") x₀ L
  let e := home.toMeasurableEquiv
  have hK : K = coord ⁻¹' Q := home.toEquiv.image_symm_eq_preimage Q
  have hMeasK : MeasurableSet K := hK ▸ e.measurable hQ
  have hMapK : Measure.map coord mK = ENNReal.ofReal (jac⁻¹) • mQ := by
    change Measure.map e (vol.restrict K) = ENNReal.ofReal (jac⁻¹) • vol.restrict Q
    rw [hK]
    change Measure.map e (vol.restrict (e ⁻¹' Q)) = _
    rw [← e.measurableEmbedding.restrict_map, show Measure.map e vol = _ from hMap,
      Measure.restrict_smul]
  have hcoord : MeasurePreserving e mK (ENNReal.ofReal (jac⁻¹) • mQ) := ⟨e.measurable,hMapK⟩
  have hback := hcoord.symm e
  refine ⟨hMeasK,hcoord,hback,?_⟩
  run_tac liftM (recordBoundary "LITERAL_AFFINE_MAP_OF_BOTH_RESTRICTED_MEASURES")
  obtain ⟨res,hResBound,hRes⟩ := restrict_l2 (F := F) vol hQW
  obtain ⟨r,hRF,hRB,hRN,hRBN⟩ := affine_l2_equiv iso e mK mQ (inv_pos.mpr hJac) hcoord
  have hInvNorm (f : LK) : ‖r.symm f‖ = Real.sqrt jac * ‖f‖ := by
    rw [hRBN, Real.sqrt_inv, inv_inv]
  let base : LW →L[ℝ] LK := r.toContinuousLinearMap.comp res
  let coeff (i j : Fin 4) : ℝ := (L (d i)).ofLp j
  let row (i : Fin 4) : (Fin 4 → LW) →L[ℝ] LW :=
    ∑ j, coeff i j • ContinuousLinearMap.proj j
  let rows : (Fin 4 → LW) →L[ℝ] (Fin 4 → LK) :=
    ContinuousLinearMap.pi (fun i => base.comp (row i))
  let J := base.prodMap (base.prodMap rows)
  refine ⟨res,r,J,hResBound,hRes,hRF,hRB,hRN,hInvNorm,?_⟩
  have hForward {P : V → Prop} (hP : ∀ᵐ x ∂mQ, P x) : ∀ᵐ x ∂mK, P (coord x) := by
    apply hcoord.quasiMeasurePreserving.ae
    rwa [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJac)).ne']
  have hBase (f : LW) : (fun x => base f x) =ᵐ[mK] fun x => iso (f (coord x)) :=
    (hRF (res f)).trans ((hForward (hRes f)).mono fun x hx => congrArg iso hx)
  intro u y du
  refine ⟨hBase u,hBase y,?_⟩
  intro i
  change (fun x => base (row i du) x) =ᵐ[mK]
    fun x => iso (∑ j, coeff i j • du j (coord x))
  have hRow : row i du = ∑ j, coeff i j • du j := by
    simp only [row, sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
  rw [hRow]
  have hSumQ := (lp_row_ae mW (coeff i) du).filter_mono
    (ae_mono (Measure.restrict_mono hQW le_rfl))
  exact (hBase _).trans ((hForward hSumQ).mono fun x hx => congrArg iso hx)

run_cmd recordBoundary "SAME_BOUNDED_SIX_SLOT_MAP_AND_FOUR_LITERAL_WEAK_ROWS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer
