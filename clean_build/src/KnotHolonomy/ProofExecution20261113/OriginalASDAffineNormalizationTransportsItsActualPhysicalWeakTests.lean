import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 25000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1182:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4fb43eab990c_B1182_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def dir (i : Fin 4) : E4 := EuclideanSpace.single i 1

private theorem sum_basis (v : E4) : (∑ i, v.ofLp i • dir i) = v := by
  simpa only [dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private def chartHomeomorph (x0 : E4) (L : E4 ≃L[ℝ] E4) : E4 ≃ₜ E4 where
  toFun := fun y => x0 + L y
  invFun := fun x => L.symm (x - x0)
  left_inv := fun y => by simp
  right_inv := fun x => by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

section Tests

variable {C : Type u} [NormedAddCommGroup C] [InnerProductSpace ℝ C]

private abbrev CellTest (U : Set E4) (v : E4 → C) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private theorem test_comp {U : Set E4} {v : E4 → C} (hv : CellTest U v)
    (e : E4 ≃ₜ E4) (he : ContDiff ℝ ∞ (e : E4 → E4)) :
    CellTest (e ⁻¹' U) (v ∘ e) := by
  have hs := tsupport_comp_eq_preimage v e
  refine ⟨hv.1.comp he, ?_, ?_⟩
  · change IsCompact (tsupport (v ∘ e))
    rw [hs]
    exact e.isCompact_preimage.mpr hv.2.1
  · rw [hs]
    exact preimage_mono hv.2.2

private theorem restrict_density_push (e : E4 ≃ₜ E4) (m n : Measure E4)
    (h : Measure.map e m = n) (f : E4 → ℝ≥0∞) :
    Measure.map e (m.withDensity (f ∘ e)) = n.withDensity f := by
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  apply Measure.ext
  intro s hs
  rw [hEmb.map_apply, withDensity_apply _ (hEmb.measurable hs), withDensity_apply _ hs,
    ← h, hEmb.restrict_map, hEmb.lintegral_map]
  rfl

private theorem pull_integral (e : E4 ≃ₜ E4) (m n : Measure E4) (s : ℝ) (hs : 0 ≤ s)
    (h : Measure.map e m = ENNReal.ofReal s • n) (f : E4 → ℝ) :
    (∫ y, f (e y) ∂m) = s * ∫ x, f x ∂n := by
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  rw [← hEmb.integral_map f, h, integral_smul_measure,
    ENNReal.toReal_ofReal hs, smul_eq_mul]

omit [InnerProductSpace ℝ C] in
private theorem pull_memLp (e : E4 ≃ₜ E4) (m n : Measure E4) (s : ℝ) (hs : 0 < s)
    (h : Measure.map e m = ENNReal.ofReal s • n) (f : E4 → C) :
    MemLp f 2 n ↔ MemLp (f ∘ e) 2 m := by
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  rw [← hEmb.memLp_map_measure_iff, h]
  constructor
  · exact fun hf => hf.smul_measure ENNReal.ofReal_ne_top
  · intro hf
    have hne := (ENNReal.ofReal_pos.mpr hs).ne'
    have hz := hf.smul_measure (c := (ENNReal.ofReal s)⁻¹) (ENNReal.inv_ne_top.mpr hne)
    rwa [smul_smul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] at hz

run_cmd recordBoundary "EXACT_WEIGHTED_PUSH_AND_ACTUAL_TEST_PULLBACK"

private def jetValue (du : Fin 4 → E4 → C) (w x : E4) : C :=
  ∑ i, w.ofLp i • du i x

private theorem jet_linear (du : Fin 4 → E4 → C) (x : E4) (L : E4 ≃L[ℝ] E4) (w : E4) :
    (∑ j, w.ofLp j • jetValue du (L (dir j)) x) = jetValue du (L w) x := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D : E4 →ₗ[ℝ] C := B.constr ℝ (fun i => du i x)
  have hD (v : E4) : D v = jetValue du v x := by
    rw [Module.Basis.constr_apply_fintype]
    rfl
  simp only [← hD, ← map_smul, ← map_sum, sum_basis]

private theorem inner_integrable {m : Measure E4} {f v : E4 → C}
    (hf : MemLp f 2 m) (hv : MemLp v 2 m) :
    Integrable (fun x => inner ℝ (f x) (v x)) m := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hv.toLp v)).congr
  filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem direction_weak {m : Measure E4} [IsFiniteMeasureOnCompacts m]
    {u : E4 → C} {du : Fin 4 → E4 → C}
    (hu : MemLp u 2 m) (hd : ∀ i, MemLp (du i) 2 m)
    {v : E4 → C} (hv : ContDiff ℝ ∞ v) (hvk : HasCompactSupport v)
    (h : ∀ i : Fin 4, (∫ x, inner ℝ (du i x) (v x) ∂m) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ v x (dir i)) ∂m))
    (w : E4) :
    (∫ x, inner ℝ (jetValue du w x) (v x) ∂m) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ v x w) ∂m) := by
  have hvLp : MemLp v 2 m := hv.continuous.memLp_of_hasCompactSupport hvk
  have hDerLp (i : Fin 4) : MemLp (fun x => fderiv ℝ v x (dir i)) 2 m :=
    (((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hvk.fderiv_apply ℝ (dir i)))
  have hLeft i : Integrable (fun x => w.ofLp i * inner ℝ (du i x) (v x)) m :=
    (inner_integrable (hd i) hvLp).const_mul _
  have hRight i : Integrable (fun x => w.ofLp i * inner ℝ (u x) (fderiv ℝ v x (dir i))) m :=
    (inner_integrable hu (hDerLp i)).const_mul _
  have eLeft : (fun x => inner ℝ (jetValue du w x) (v x)) =
      fun x => ∑ i, w.ofLp i * inner ℝ (du i x) (v x) := by
    funext x
    simp only [jetValue, sum_inner, real_inner_smul_left]
  have eRight : (fun x => inner ℝ (u x) (fderiv ℝ v x w)) =
      fun x => ∑ i, w.ofLp i * inner ℝ (u x) (fderiv ℝ v x (dir i)) := by
    funext x
    conv_lhs => rw [← sum_basis w]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  rw [eLeft, eRight, integral_finsetSum _ (fun i _ => hLeft i),
    integral_finsetSum _ (fun i _ => hRight i)]
  simp_rw [integral_const_mul, h, mul_neg, Finset.sum_neg_distrib]

private theorem forward_deriv (x0 : E4) (L : E4 ≃L[ℝ] E4) {v : E4 → C}
    (hv : Differentiable ℝ v) (y w : E4) :
    fderiv ℝ (v ∘ chartHomeomorph x0 L) y w =
      fderiv ℝ v (chartHomeomorph x0 L y) (L w) := by
  have hL : HasFDerivAt (chartHomeomorph x0 L) L.toContinuousLinearMap y :=
    L.toContinuousLinearMap.hasFDerivAt.const_add x0
  rw [((hv _).hasFDerivAt.comp y hL).fderiv]
  rfl

private theorem backward_deriv (x0 : E4) (L : E4 ≃L[ℝ] E4) {v : E4 → C}
    (hv : Differentiable ℝ v) (x w : E4) :
    fderiv ℝ (v ∘ (chartHomeomorph x0 L).symm) x w =
      fderiv ℝ v ((chartHomeomorph x0 L).symm x) (L.symm w) := by
  have hL : HasFDerivAt (chartHomeomorph x0 L).symm L.symm.toContinuousLinearMap x := by
    have hSub : HasFDerivAt (fun y : E4 => y - x0) (ContinuousLinearMap.id ℝ E4) x :=
      (hasFDerivAt_id x).sub_const x0
    change HasFDerivAt ((L.symm.toContinuousLinearMap : E4 → E4) ∘ fun y : E4 => y - x0) _ x
    simpa only [ContinuousLinearMap.comp_id] using L.symm.toContinuousLinearMap.hasFDerivAt.comp x hSub
  rw [((hv _).hasFDerivAt.comp x hL).fderiv]
  rfl

end Tests

run_cmd recordBoundary "ACTUAL_FORWARD_AND_INVERSE_DIRECTIONAL_JETS"

set_option linter.unusedTactic false in
theorem same_affine_normalization_preserves_the_actual_Green_and_first_weak_jet :
∀ (C : Type u) [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C],
  let E := EuclideanSpace ℝ (Fin 4);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let delta := fun (i : Fin 4) (v : E → C) x => fderiv ℝ v x (d i);
  ∀ (x0 : E) (L : E ≃L[ℝ] E),
    let coord := fun x : E => x0 + L x;
    let back := fun x : E => L.symm (x-x0);
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac →
    Measure.map coord (volume : Measure E) = ENNReal.ofReal (jac⁻¹) • volume →
    ∀ U : Set E, IsOpen U →
      let Uhat := coord ⁻¹' U;
      let flat := (volume : Measure E).restrict U;
      let flatHat := (volume : Measure E).restrict Uhat;
      let Test := fun (v : E → C) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
      let TestHat := fun (v : E → C) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Uhat;
      ∀ rho : E → ℝ, ContDiffOn ℝ ∞ rho U → (∀ x ∈ U, 0 < rho x) →
        let rhoHat := rho ∘ coord;
        let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x));
        let physHat := flatHat.withDensity (fun x => ENNReal.ofReal (rhoHat x));
        IsOpen Uhat ∧ ContDiffOn ℝ ∞ rhoHat Uhat ∧ (∀ x ∈ Uhat, 0 < rhoHat x) ∧
        Measure.map coord flatHat = ENNReal.ofReal (jac⁻¹) • flat ∧
        Measure.map coord physHat = ENNReal.ofReal (jac⁻¹) • phys ∧
        (∀ f : E → ℝ, (∫ x : E, f (coord x) ∂flatHat) = jac⁻¹ * ∫ x : E, f x ∂flat) ∧
        (∀ f : E → ℝ, (∫ x : E, f (coord x) ∂physHat) = jac⁻¹ * ∫ x : E, f x ∂phys) ∧
        (∀ v : E → C, Test v ↔ TestHat (v ∘ coord)) ∧
        (∀ v : E → C, TestHat v ↔ Test (v ∘ back)) ∧
        (∀ f : E → C, MemLp f 2 phys ↔ MemLp (f ∘ coord) 2 physHat) ∧
        (∀ f : E → C, MemLp f 2 flat ↔ MemLp (f ∘ coord) 2 flatHat) ∧
        let conj := fun (A : (E → C) → E → C) (v : E → C) => A (v ∘ back) ∘ coord;
        let green := fun (m : Measure E) (Tst : (E → C) → Prop)
            (A B : (E → C) → E → C) =>
          ∀ f v, Tst f → Tst v →
            (∫ x : E, inner ℝ (A f x) (v x) ∂m) = ∫ x : E, inner ℝ (f x) (B v x) ∂m;
        let weak := fun (m : Measure E) (Tst : (E → C) → Prop)
            (A : (E → C) → E → C) (u g : E → C) =>
          ∀ v, Tst v →
            (∫ x : E, inner ℝ (u x) (A v x) ∂m) = ∫ x : E, inner ℝ (g x) (v x) ∂m;
        let jet := fun (m : Measure E) (Tst : (E → C) → Prop) (u : E → C) (du : Fin 4 → E → C) =>
          ∀ i v, Tst v →
            (∫ x : E, inner ℝ (du i x) (v x) ∂m) = -(∫ x : E, inner ℝ (u x) (delta i v x) ∂m);
        (∀ A B : (E → C) → E → C, green phys Test A B ↔ green physHat TestHat (conj A) (conj B)) ∧
        (∀ (B : (E → C) → E → C) (u g : E → C),
          weak phys Test B u g ↔ weak physHat TestHat (conj B) (u ∘ coord) (g ∘ coord)) ∧
        ∀ (u : E → C) (du : Fin 4 → E → C),
          MemLp u 2 flat → (∀ i, MemLp (du i) 2 flat) →
          let duHat := fun (j : Fin 4) y =>
            ∑ i : Fin 4, (L (d j)).ofLp i • du i (coord y);
          (∀ j, MemLp (duHat j) 2 flatHat) ∧
          (jet flat Test u du ↔ jet flatHat TestHat (u ∘ coord) duHat)

    := by
  classical
  intro C _ _ _
  dsimp only
  intro x0 L hj hMap U hU rho hRho hRhoPos
  let e := chartHomeomorph x0 L
  let coord : E4 → E4 := e
  let back : E4 → E4 := e.symm
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let Uhat := coord ⁻¹' U
  let flat := (volume : Measure E4).restrict U
  let flatHat := (volume : Measure E4).restrict Uhat
  let rhoHat := rho ∘ coord
  let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x))
  let physHat := flatHat.withDensity (fun y => ENNReal.ofReal (rhoHat y))
  have hEmb : MeasurableEmbedding coord := e.toMeasurableEquiv.measurableEmbedding
  have hScale : 0 < jac⁻¹ := inv_pos.mpr hj
  have hBC (y : E4) : back (coord y) = y := e.symm_apply_apply y
  have hCB (x : E4) : coord (back x) = x := e.apply_symm_apply x
  have hBackCoord (v : E4 → C) : (v ∘ back) ∘ coord = v :=
    funext fun y => congrArg v (hBC y)
  have hCoordBack (v : E4 → C) : (v ∘ coord) ∘ back = v :=
    funext fun x => congrArg v (hCB x)
  have hCoordSmooth : ContDiff ℝ ∞ coord :=
    contDiff_const.add L.toContinuousLinearMap.contDiff
  have hBackSmooth : ContDiff ℝ ∞ back :=
    L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hUhat : IsOpen Uhat := hU.preimage hCoordSmooth.continuous
  have hRhoHat : ContDiffOn ℝ ∞ rhoHat Uhat :=
    hRho.comp hCoordSmooth.contDiffOn (fun _ hx => hx)
  have hFlatPush : Measure.map coord flatHat = ENNReal.ofReal (jac⁻¹) • flat := by
    change Measure.map coord ((volume : Measure E4).restrict (coord ⁻¹' U)) = _
    change Measure.map coord (volume : Measure E4) = ENNReal.ofReal (jac⁻¹) • volume at hMap
    rw [← hEmb.restrict_map, hMap, Measure.restrict_smul]
  have hPhysPush : Measure.map coord physHat = ENNReal.ofReal (jac⁻¹) • phys := by
    calc
      Measure.map coord physHat =
          (ENNReal.ofReal (jac⁻¹) • flat).withDensity (fun x => ENNReal.ofReal (rho x)) :=
        restrict_density_push e flatHat _ hFlatPush (fun x => ENNReal.ofReal (rho x))
      _ = _ := withDensity_smul_measure _ _
  have hFlatInt (f : E4 → ℝ) :
      (∫ y, f (coord y) ∂flatHat) = jac⁻¹ * ∫ x, f x ∂flat :=
    pull_integral e flatHat flat jac⁻¹ hScale.le hFlatPush f
  have hPhysInt := pull_integral e physHat phys jac⁻¹ hScale.le hPhysPush
  have hTS (v : E4 → C) (hv : CellTest U v) : CellTest Uhat (v ∘ coord) :=
    test_comp hv e hCoordSmooth
  have hInvSet : back ⁻¹' Uhat = U := by
    ext x
    change coord (back x) ∈ U ↔ x ∈ U
    rw [hCB]
  have hST (v : E4 → C) (hv : CellTest Uhat v) : CellTest U (v ∘ back) := by
    have ht : CellTest (back ⁻¹' Uhat) (v ∘ back) := test_comp hv e.symm hBackSmooth
    rwa [hInvSet] at ht
  have hTests (v : E4 → C) : CellTest U v ↔ CellTest Uhat (v ∘ coord) := by
    refine ⟨hTS v, fun hv => ?_⟩
    simpa only [hCoordBack] using hST (v ∘ coord) hv
  have hTestsBack (v : E4 → C) : CellTest Uhat v ↔ CellTest U (v ∘ back) := by
    refine ⟨hST v, fun hv => ?_⟩
    simpa only [hBackCoord] using hTS (v ∘ back) hv
  have hPhysLp : ∀ f : E4 → C, MemLp f 2 phys ↔ MemLp (f ∘ coord) 2 physHat :=
    pull_memLp e physHat phys jac⁻¹ hScale hPhysPush
  have hFlatLp : ∀ f : E4 → C, MemLp f 2 flat ↔ MemLp (f ∘ coord) 2 flatHat :=
    pull_memLp e flatHat flat jac⁻¹ hScale hFlatPush
  let conj (B : (E4 → C) → E4 → C) (v : E4 → C) := B (v ∘ back) ∘ coord
  let pair (m : Measure E4) (f v : E4 → C) := ∫ x, inner ℝ (f x) (v x) ∂m
  have hPair (f v : E4 → C) :
      pair physHat (f ∘ coord) (v ∘ coord) = jac⁻¹ * pair phys f v :=
    hPhysInt (fun x => inner ℝ (f x) (v x))
  run_tac liftM (recordBoundary "SAME_FLAT_AND_WEIGHTED_MEASURE_TEST_AND_LP_TRANSPORT")
  refine ⟨hUhat, hRhoHat, (fun y hy => hRhoPos (coord y) hy),
    hFlatPush, hPhysPush, hFlatInt, hPhysInt, hTests, hTestsBack, hPhysLp, hFlatLp, ?_, ?_, ?_⟩
  · intro A B
    constructor
    · intro h f v hf hv
      change pair physHat (conj A f) v = pair physHat f (conj B v)
      calc
        _ = pair physHat ((A (f ∘ back)) ∘ coord) ((v ∘ back) ∘ coord) := by
          rw [hBackCoord]
        _ = jac⁻¹ * pair phys (A (f ∘ back)) (v ∘ back) := hPair _ _
        _ = jac⁻¹ * pair phys (f ∘ back) (B (v ∘ back)) :=
          congrArg (fun t : ℝ => jac⁻¹ * t) (h _ _ (hST f hf) (hST v hv))
        _ = pair physHat ((f ∘ back) ∘ coord) ((B (v ∘ back)) ∘ coord) := (hPair _ _).symm
        _ = _ := by rw [hBackCoord]
    · intro h f v hf hv
      have hEq := h (f ∘ coord) (v ∘ coord) (hTS f hf) (hTS v hv)
      change pair physHat (conj A (f ∘ coord)) (v ∘ coord) =
        pair physHat (f ∘ coord) (conj B (v ∘ coord)) at hEq
      simp only [conj, hCoordBack, hPair] at hEq
      exact mul_left_cancel₀ hScale.ne' hEq
  · intro B u₀ g
    constructor
    · intro h v hv
      change pair physHat (u₀ ∘ coord) (conj B v) = pair physHat (g ∘ coord) v
      calc
        _ = jac⁻¹ * pair phys u₀ (B (v ∘ back)) := hPair _ _
        _ = jac⁻¹ * pair phys g (v ∘ back) :=
          congrArg (fun t : ℝ => jac⁻¹ * t) (h _ (hST v hv))
        _ = pair physHat (g ∘ coord) ((v ∘ back) ∘ coord) := (hPair _ _).symm
        _ = _ := by rw [hBackCoord]
    · intro h v hv
      have hEq := h (v ∘ coord) (hTS v hv)
      change pair physHat (u₀ ∘ coord) (conj B (v ∘ coord)) =
        pair physHat (g ∘ coord) (v ∘ coord) at hEq
      simp only [conj, hCoordBack, hPair] at hEq
      exact mul_left_cancel₀ hScale.ne' hEq
  · run_tac liftM (recordBoundary "SAME_GREEN_AND_WEAK_PAIRINGS_BOTH_DIRECTIONS")
    intro u₀ du hu hdu
    let duHat (j : Fin 4) (y : E4) := jetValue du (L (dir j)) (coord y)
    have hduHat (j : Fin 4) : MemLp (duHat j) 2 flatHat := by
      change MemLp (fun y => ∑ i : Fin 4, (L (dir j)).ofLp i • du i (coord y)) 2 flatHat
      refine memLp_finsetSum Finset.univ (fun i _ => ?_)
      exact ((hFlatLp (du i)).mp (hdu i)).const_smul ((L (dir j)).ofLp i)
    refine ⟨hduHat, ?_⟩
    constructor
    · intro h j v hv
      have hTest := hST v hv
      have hOriginal := direction_weak hu hdu hTest.1 hTest.2.1
        (fun i => h i (v ∘ back) hTest) (L (dir j))
      have hRead (y : E4) :
          fderiv ℝ (v ∘ back) (coord y) (L (dir j)) = fderiv ℝ v y (dir j) := by
        change fderiv ℝ (v ∘ (chartHomeomorph x0 L).symm) (coord y) (L (dir j)) = _
        rw [backward_deriv x0 L (hv.1.differentiable (by simp))]
        change fderiv ℝ v (back (coord y)) (L.symm (L (dir j))) = _
        rw [hBC, L.symm_apply_apply]
      have hLeft := hFlatInt (fun x => inner ℝ (jetValue du (L (dir j)) x) (v (back x)))
      have hRight := hFlatInt (fun x =>
        inner ℝ (u₀ x) (fderiv ℝ (v ∘ back) x (L (dir j))))
      change (∫ y, inner ℝ (duHat j y) (v y) ∂flatHat) =
        -(∫ y, inner ℝ (u₀ (coord y)) (fderiv ℝ v y (dir j)) ∂flatHat)
      simp only [hBC] at hLeft
      simp only [hRead] at hRight
      change (∫ y, inner ℝ (duHat j y) (v y) ∂flatHat) = _ at hLeft
      rw [hLeft, hRight, ← mul_neg]
      exact congrArg (fun t : ℝ => jac⁻¹ * t) hOriginal
    · intro h i v hv
      have hTest := hTS v hv
      have hNormalized := direction_weak ((hFlatLp u₀).mp hu) hduHat hTest.1 hTest.2.1
        (fun j => h j (v ∘ coord) hTest) (L.symm (dir i))
      have hRead (y : E4) :
          fderiv ℝ (v ∘ coord) y (L.symm (dir i)) = fderiv ℝ v (coord y) (dir i) := by
        change fderiv ℝ (v ∘ chartHomeomorph x0 L) y (L.symm (dir i)) = _
        rw [forward_deriv x0 L (hv.1.differentiable (by simp)), L.apply_symm_apply]
      have hJet (y : E4) : jetValue duHat (L.symm (dir i)) y = du i (coord y) := by
        calc
          _ = jetValue du (L (L.symm (dir i))) (coord y) :=
            jet_linear du (coord y) L (L.symm (dir i))
          _ = du i (coord y) := by
            rw [L.apply_symm_apply]
            simp [jetValue, dir, PiLp.single_apply]
      have hLeft := hFlatInt (fun x => inner ℝ (du i x) (v x))
      have hRight := hFlatInt (fun x => inner ℝ (u₀ x) (fderiv ℝ v x (dir i)))
      change (∫ y, inner ℝ (jetValue duHat (L.symm (dir i)) y) (v (coord y)) ∂flatHat) =
        -(∫ y, inner ℝ (u₀ (coord y)) (fderiv ℝ (v ∘ coord) y (L.symm (dir i))) ∂flatHat)
        at hNormalized
      simp only [hJet, hRead] at hNormalized
      rw [hLeft, hRight, ← mul_neg] at hNormalized
      exact mul_left_cancel₀ hScale.ne' hNormalized

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
