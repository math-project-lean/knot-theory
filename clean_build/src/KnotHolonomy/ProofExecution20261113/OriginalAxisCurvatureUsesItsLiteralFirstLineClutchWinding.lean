import KnotHolonomy.Topology.CircleAngleWinding
import KnotHolonomy.ProofExecution20261113.OriginalAxisFramesGiveTheLiteralLineConnectionCurl
import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisAreaInItsTwoOrientedDisks
import KnotHolonomy.ProofExecution20261113.S4ActualAxisIntegralIsItsTwoUnweightedDiskCurls
import KnotHolonomy.ProofExecution20261113.OriginalTwoDiskCurvatureIntegralIsNegativeEquatorWinding

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Module MeasureTheory KnotHolonomy.Topology.CircleFundamentalGroup
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle InnerProductSpace unitInterval Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisCurvatureUsesItsLiteralFirstLineClutchWinding

universe u

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B822:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a3a7f74eecf4_B822_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open ASDSectors

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev FiberModel := ASDSectors.SU2Model
private abbrev Disk := EuclideanSpace ℝ (Fin 2)
private abbrev XY := ℝ × ℝ
private abbrev SmoothSection (E : NativeSU2Bundle.{u} S4) (W : Set S4)
    (s : (p : S4) → E.Fiber p) :=
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
    (fun p => TotalSpace.mk' FiberModel p (s p)) W

private theorem chart_read_smooth_at (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (s : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (s q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hm : (⟨p, s p⟩ : TotalSpace FiberModel E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hm).contMDiffAt (e.open_source.mem_nhds hm)
  apply ((he.comp p hs).snd).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact e.continuousLinearMapAt_apply_of_mem ℂ hq (s q)

private theorem second_column_scale (E : NativeSU2Bundle.{u} S4)
    (q : S4) (v w : E.Fiber q) (c : ℂ) :
    E.determinant q ![v, c • w] = c * E.determinant q ![v, w] := by
  let D := (E.determinant q).toAlternatingMap
  have hc : Function.update (![v, w] : Fin 2 → E.Fiber q) 1 (c • w) = ![v, c • w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hw : Function.update (![v, w] : Fin 2 → E.Fiber q) 1 w = ![v, w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa [D, hc, hw, smul_eq_mul] using D.map_update_smul ![v, w] 1 c w

private theorem native_orthonormal_reconstruction (E : NativeSU2Bundle.{u} S4)
    (q : S4) (v : Fin 2 → E.Fiber q) (hv : Orthonormal ℂ v) (w : E.Fiber q) :
    (∑ i : Fin 2, inner ℂ (v i) w • v i) = w := by
  let ref := fun i : Fin 2 => S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q i q
  have hmem : q ∈ (S4LocalTwistedCharts.fundamentalChart E q).baseSet :=
    mem_baseSet_trivializationAt SU2Model E.Fiber q
  have href : Orthonormal ℂ ref ∧
      ∀ z : E.Fiber q, (∑ i : Fin 2, inner ℂ (ref i) z • ref i) = z :=
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E q).2 q hmem
  have hrefSpan : ⊤ ≤ Submodule.span ℂ (range ref) := by
    intro z _
    have hz : (∑ i : Fin 2, inner ℂ (ref i) z • ref i) ∈ Submodule.span ℂ (range ref) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [href.2 z] at hz
  let b : Module.Basis (Fin 2) ℂ (E.Fiber q) :=
    Module.Basis.mk href.1.linearIndependent hrefSpan
  let _ : FiniteDimensional ℂ (E.Fiber q) := Module.Finite.of_basis b
  have hdim : Fintype.card (Fin 2) = Module.finrank ℂ (E.Fiber q) :=
    (Module.finrank_eq_card_basis b).symm
  have hvSpan : ⊤ ≤ Submodule.span ℂ (range v) :=
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank hdim).ge
  simpa only [OrthonormalBasis.coe_mk] using (OrthonormalBasis.mk hv hvSpan).sum_repr' w

private def diskEmbedding : Disk →L[ℝ] E4 :=
  (show Disk →ₗ[ℝ] E4 from
    { toFun := fun z => !₂[z 0,z 1,0,0]
      map_add' := by
        intro z w
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro r z
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp }).toContinuousLinearMap

private theorem actual_phase_lift (z : ℝ → ℂ) (hz : Continuous z)
    (hunit : ∀ t, ‖z t‖ = 1) (hper : Function.Periodic z (2 * Real.pi)) :
    ∃ (phase : ℝ → ℝ) (k : ℤ) (loop : Path (1 : Circle) 1),
      ContinuousOn phase (Set.Icc (-Real.pi) Real.pi) ∧
      (∀ t ∈ Set.Icc (-Real.pi) Real.pi, z t = Complex.exp (Complex.I * (phase t : ℂ))) ∧
      phase Real.pi - phase (-Real.pi) = 2 * Real.pi * (k : ℝ) ∧
      (∀ t : unitInterval, ((loop t : Circle) : ℂ) =
        z (-Real.pi + (2 * Real.pi) * (t : ℝ)) / z (-Real.pi)) ∧
      circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd k := by
  let w : ℝ → Circle := fun t => ⟨z t, by
    change dist (z t) 0 = 1
    rw [dist_zero_right,hunit]⟩
  have hw : Continuous w := hz.subtype_mk _
  let q : unitInterval → Circle :=
    fun t => w (-Real.pi + (2 * Real.pi) * (t : ℝ)) / w (-Real.pi)
  have hq : Continuous q := (hw.comp (continuous_const.add
    (continuous_const.mul continuous_subtype_val))).div' continuous_const
  have hEnds : w Real.pi = w (-Real.pi) := by
    apply Circle.ext
    change z Real.pi = z (-Real.pi)
    have h := hper (-Real.pi)
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  let loop : Path (1 : Circle) 1 :=
    { toFun := q
      continuous_toFun := hq
      source' := by simp [q]
      target' := by
        change w (-Real.pi + (2 * Real.pi) * ((1 : unitInterval) : ℝ)) / w (-Real.pi) = 1
        change w (-Real.pi + (2 * Real.pi) * 1) / w (-Real.pi) = 1
        rw [show -Real.pi + (2 * Real.pi) * 1 = Real.pi by ring, hEnds, div_self'] }
  let lift : C(unitInterval, ℝ) := Circle.isCoveringMap_exp.liftPath loop 0 (by simp)
  have hLift (t : unitInterval) : Circle.exp (lift t) = loop t :=
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts loop 0 (by simp)) t
  have hz0 : lift 0 = 0 := Circle.isCoveringMap_exp.liftPath_zero loop 0 (by simp)
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp ((hLift 1).trans loop.target)
  have hk' : lift 1 = k • (2 * Real.pi) := by simpa only [zsmul_eq_mul] using hk
  have hLoop : KnotHolonomy.Topology.CircleAngleWinding.angleLoop k lift hz0 hk' = loop :=
    Path.ext (funext hLift)
  have hWind : circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd k := by
    rw [← hLoop]
    exact KnotHolonomy.Topology.CircleAngleWinding.angle_integer k lift hz0 hk'
  let rel : ℝ → ℝ := fun t => (t + Real.pi) / (2 * Real.pi)
  let parameter : ℝ → unitInterval := fun t =>
    ⟨max 0 (min 1 (rel t)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hRel : Continuous rel := (continuous_id.add continuous_const).div_const _
  have hParameter : Continuous parameter :=
    (continuous_const.max (continuous_const.min hRel)).subtype_mk _
  have hPos : 0 < 2 * Real.pi := by positivity
  have hRelMem (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) : rel t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [ht.1]) hPos.le
    · apply (div_le_iff₀ hPos).2
      linarith [ht.2]
  have hParamVal (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) :
      (parameter t : ℝ) = rel t := by
    change max 0 (min 1 (rel t)) = _
    rw [min_eq_right (hRelMem t ht).2, max_eq_right (hRelMem t ht).1]
  have hAffine (t : ℝ) (ht : t ∈ Icc (-Real.pi) Real.pi) :
      -Real.pi + (2 * Real.pi) * (parameter t : ℝ) = t := by
    rw [hParamVal t ht]
    change -Real.pi + (2 * Real.pi) * ((t + Real.pi) / (2 * Real.pi)) = t
    field_simp
    ring
  have hπ' : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hp0 : parameter (-Real.pi) = 0 := by
    apply Subtype.ext
    rw [hParamVal _ ⟨le_rfl, hπ'⟩]
    simp [rel]
  have hp1 : parameter Real.pi = 1 := by
    apply Subtype.ext
    rw [hParamVal _ ⟨hπ', le_rfl⟩]
    change (Real.pi + Real.pi) / (2 * Real.pi) = 1
    rw [← two_mul, div_self hPos.ne']
  obtain ⟨offset,hOffset⟩ := Circle.exp_surjective (w (-Real.pi))
  let phase : ℝ → ℝ := fun t => lift (parameter t) + offset
  have hPhase : Continuous phase := (lift.continuous.comp hParameter).add continuous_const
  refine ⟨phase, k, loop, hPhase.continuousOn, ?_, ?_, ?_, hWind⟩
  · intro t ht
    have hVal : Circle.exp (phase t) = w t := by
      change Circle.exp (lift (parameter t) + offset) = w t
      rw [Circle.exp_add, hOffset, hLift]
      change (w (-Real.pi + (2 * Real.pi) * (parameter t : ℝ)) / w (-Real.pi)) * w (-Real.pi) = w t
      rw [hAffine t ht, div_mul_cancel]
    simpa only [Circle.coe_exp, mul_comm] using congrArg ((↑) : Circle → ℂ) hVal.symm
  · change lift (parameter Real.pi) + _ - (lift (parameter (-Real.pi)) + _) = _
    rw [hp1, hp0, hk, hz0]
    ring
  · intro t
    rfl

run_cmd recordBoundary "ACTUAL_BASED_LOOP_AND_WINDING"
private theorem first_column_scale (E : NativeSU2Bundle.{u} S4)
    (p : S4) (v w : E.Fiber p) (c : ℂ) :
    E.determinant p ![c • v, w] = c * E.determinant p ![v, w] := by
  let D := (E.determinant p).toAlternatingMap
  have hc : Function.update (![v, w] : Fin 2 → E.Fiber p) 0 (c • v) = ![c • v, w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hv : Function.update (![v, w] : Fin 2 → E.Fiber p) 0 v = ![v, w] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa [D, hc, hv, smul_eq_mul] using D.map_update_smul ![v, w] 0 c v

private theorem same_projector_frames (E : NativeSU2Bundle.{u} S4) (p : S4)
    (P : E.Fiber p →ₗ[ℂ] E.Fiber p) (v w : Fin 2 → E.Fiber p)
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (hDv : E.determinant p v = 1) (hDw : E.determinant p w = 1)
    (hv0 : P (v 0) = v 0) (hv1 : P (v 1) = 0)
    (hw0 : P (w 0) = w 0) (hw1 : P (w 1) = 0) :
    let a := inner ℂ (v 0) (w 0);
    w 0 = a • v 0 ∧ ‖a‖ = 1 ∧
      Matrix.of (fun i j => inner ℂ (v i) (w j)) = Matrix.diagonal ![a,a⁻¹] := by
  intro a
  let b := inner ℂ (v 1) (w 1)
  have hv01 : inner ℂ (v 0) (v 1) = 0 := by simpa using (orthonormal_iff_ite.mp hv 0 1)
  have hv10 : inner ℂ (v 1) (v 0) = 0 := inner_eq_zero_symm.mp hv01
  have hvUnit (i : Fin 2) : ‖v i‖ = 1 := hv.norm_eq_one i
  have hExp (z : E.Fiber p) :
      inner ℂ (v 0) z • v 0 + inner ℂ (v 1) z • v 1 = z := by
    simpa only [Fin.sum_univ_two] using native_orthonormal_reconstruction E p v hv z
  have h0 : w 0 = a • v 0 := by
    have h := congrArg P (hExp (w 0))
    simpa only [map_add,map_smul,hv0,hv1,hw0,smul_zero,add_zero] using h.symm
  have hNull : inner ℂ (v 0) (w 1) • v 0 = 0 := by
    have h := congrArg P (hExp (w 1))
    simpa only [map_add,map_smul,hv0,hv1,hw1,smul_zero,add_zero] using h
  have h1 : w 1 = b • v 1 := by
    have h := hExp (w 1)
    rw [hNull,zero_add] at h
    exact h.symm
  have hNorm : ‖a‖ = 1 := by
    have h := congrArg norm h0
    rw [hw.norm_eq_one 0, norm_smul, hv.norm_eq_one 0, mul_one] at h
    exact h.symm
  have hab : a * b = 1 := by
    have hv' : (![(v 0), (v 1)] : Fin 2 → E.Fiber p) = v := by
      funext i
      fin_cases i <;> rfl
    have hw' : (![(a • v 0), (b • v 1)] : Fin 2 → E.Fiber p) = w := by
      funext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    rw [← hv'] at hDv
    rw [← hw', second_column_scale, first_column_scale, hDv, mul_one, mul_comm] at hDw
    exact hDw
  have hInv : b = a⁻¹ := by
    have ha : a ≠ 0 := by intro h; simp [h] at hab
    apply (mul_left_cancel₀ ha (b := b) (c := a⁻¹))
    rw [hab,mul_inv_cancel₀ ha]
  refine ⟨h0,hNorm,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h0,h1,hv01,hv10,hvUnit,hInv,inner_smul_right]

run_cmd recordBoundary "SAME_FIRST_LINE_AND_LITERAL_DIAGONAL_TRANSITION"
private def diskBasis (i : Fin 2) : Disk := EuclideanSpace.single i (1 : ℝ)

private def pack : XY →L[ℝ] Disk :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (diskBasis 0)) +
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (diskBasis 1))

private theorem pack_value (x : XY) : pack x = !₂[x.1,x.2] := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [pack,diskBasis]

private theorem pack_coordinate (x : XY) :
    (pack x) 0 = x.1 ∧ (pack x) 1 = x.2 := by
  rw [pack_value]
  exact ⟨rfl,rfl⟩

private theorem disk_round_eq (x : Disk) :
    (x 0)^2 + (x 1)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def diskCurve (c : Bool) (t : ℝ) : Disk :=
  !₂[if c then -Real.cos t else Real.cos t, Real.sin t]

private def diskVelocity (c : Bool) (t : ℝ) : XY :=
  (if c then Real.sin t else -Real.sin t, Real.cos t)

private theorem diskCurve_norm (c : Bool) (t : ℝ) : ‖diskCurve c t‖ = 1 := by
  have h : ‖diskCurve c t‖ ^ 2 = 1 := by
    rw [← disk_round_eq]
    cases c
    · exact Real.cos_sq_add_sin_sq t
    · change (-Real.cos t)^2 + (Real.sin t)^2 = 1
      rw [neg_sq, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (diskCurve c t)]

private theorem diskCurve_smooth (c : Bool) : ContDiff ℝ ∞ (diskCurve c) := by
  cases c
  · have h : diskCurve false = pack ∘ (fun t => (Real.cos t, Real.sin t)) :=
      funext fun t => (pack_value (Real.cos t, Real.sin t)).symm
    rw [h]
    exact pack.contDiff.comp (Real.contDiff_cos.prodMk Real.contDiff_sin)
  · have h : diskCurve true = pack ∘ (fun t => (-Real.cos t, Real.sin t)) :=
      funext fun t => (pack_value (-Real.cos t, Real.sin t)).symm
    rw [h]
    exact pack.contDiff.comp (Real.contDiff_cos.neg.prodMk Real.contDiff_sin)

private theorem diskCurve_derivative (c : Bool) (t : ℝ) :
    HasDerivAt (diskCurve c) (pack (diskVelocity c t)) t := by
  cases c
  · have h : diskCurve false = pack ∘ (fun r => (Real.cos r, Real.sin r)) :=
      funext fun r => (pack_value (Real.cos r, Real.sin r)).symm
    rw [h]
    exact pack.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))
  · have h : diskCurve true = pack ∘ (fun r => (-Real.cos r, Real.sin r)) :=
      funext fun r => (pack_value (-Real.cos r, Real.sin r)).symm
    rw [h]
    simpa [diskVelocity] using pack.hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_cos t).neg.prodMk (Real.hasDerivAt_sin t))

private theorem curve_components (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber)
    (q : Disk → S4) (hq : ContMDiff 𝓘(ℝ, Disk) (𝓡 4) ∞ q)
    (s : (p : S4) → E.Fiber p) (c : Bool) (t : ℝ) (β₀ β₁ : ℂ)
    (h₀ : A s (q (diskCurve c t)) (mfderiv 𝓘(ℝ, Disk) (𝓡 4) q (diskCurve c t) (diskBasis 0)) =
      β₀ • s (q (diskCurve c t)))
    (h₁ : A s (q (diskCurve c t)) (mfderiv 𝓘(ℝ, Disk) (𝓡 4) q (diskCurve c t) (diskBasis 1)) =
      β₁ • s (q (diskCurve c t))) :
    A s ((q ∘ diskCurve c) t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (q ∘ diskCurve c) t 1) =
      ((diskVelocity c t).1 • β₀ + (diskVelocity c t).2 • β₁) • s ((q ∘ diskCurve c) t) := by
  have hChain := mfderiv_comp_apply t (hq.contMDiffAt.mdifferentiableAt (by simp))
    ((diskCurve_smooth c).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (1 : ℝ)
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk) (diskCurve c) t 1 = pack (diskVelocity c t) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (diskCurve c) t 1 = _
    rw [(diskCurve_derivative c t).hasFDerivAt.fderiv]
    simp
  have hT : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (q ∘ diskCurve c) t 1 =
      (mfderiv 𝓘(ℝ, Disk) (𝓡 4) q (diskCurve c t)) (pack (diskVelocity c t)) := by
    exact hChain.trans (congrArg (mfderiv 𝓘(ℝ, Disk) (𝓡 4) q (diskCurve c t)) hvel)
  calc
    _ = A s (q (diskCurve c t))
        ((mfderiv 𝓘(ℝ, Disk) (𝓡 4) q (diskCurve c t)) (pack (diskVelocity c t))) :=
      congrArg (fun v => A s (q (diskCurve c t)) v) hT
    _ = _ := by
      let D : Disk →L[ℝ] E.Fiber (q (diskCurve c t)) :=
        (A s (q (diskCurve c t))).comp (mfderiv 𝓘(ℝ, Disk) (𝓡 4) q (diskCurve c t))
      change D ((diskVelocity c t).1 • diskBasis 0 + (diskVelocity c t).2 • diskBasis 1) = _
      have hd₀ : D (diskBasis 0) = β₀ • s (q (diskCurve c t)) := h₀
      have hd₁ : D (diskBasis 1) = β₁ • s (q (diskCurve c t)) := h₁
      rw [map_add,map_smul,map_smul,hd₀,hd₁,add_smul,smul_assoc,smul_assoc]
      rfl

private def planarForm (β : Fin 2 → Disk → ℂ) (x : XY) : XY →L[ℝ] ℂ :=
  β 0 (pack x) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
  β 1 (pack x) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ)

private theorem planarForm_value (β : Fin 2 → Disk → ℂ) (x v : XY) :
    planarForm β x v = v.1 • β 0 (pack x) + v.2 • β 1 (pack x) := by
  change β 0 (pack x) * (v.1 • (1 : ℂ)) + β 1 (pack x) * (v.2 • (1 : ℂ)) = _
  simp only [Complex.real_smul, mul_one]
  ring

private theorem planarForm_smooth (β : Fin 2 → Disk → ℂ) (O : Set Disk)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) O) :
    ContDiffOn ℝ ∞ (planarForm β) (pack ⁻¹' O) := by
  have h (i : Fin 2) : ContDiffOn ℝ ∞ (β i ∘ pack) (pack ⁻¹' O) :=
    (hβ i).comp pack.contDiff.contDiffOn (fun _ hx => hx)
  exact ((h 0).smul contDiffOn_const).add ((h 1).smul contDiffOn_const)

private theorem planar_curl_pack (β : Fin 2 → Disk → ℂ) (O : Set Disk)
    (hO : IsOpen O) (hβ : ∀ i, ContDiffOn ℝ ∞ (β i) O)
    (x : XY) (hx : pack x ∈ O) :
    fderiv ℝ (planarForm β) x (1,0) (0,1) - fderiv ℝ (planarForm β) x (0,1) (1,0) =
      fderiv ℝ (β 1) (pack x) (diskBasis 0) - fderiv ℝ (β 0) (pack x) (diskBasis 1) := by
  have hAt := ((planarForm_smooth β O hβ x hx).contDiffAt
    ((hO.preimage pack.continuous).mem_nhds hx)).differentiableAt (by simp)
  have hβAt (i : Fin 2) := ((hβ i (pack x) hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hEval₀ : (fun y => planarForm β y (1,0)) = β 0 ∘ pack := by
    funext y
    simp [planarForm_value]
  have hEval₁ : (fun y => planarForm β y (0,1)) = β 1 ∘ pack := by
    funext y
    simp [planarForm_value]
  have hD₀ := (ContinuousLinearMap.apply ℝ ℂ ((1,0) : XY)).hasFDerivAt.comp x hAt.hasFDerivAt
  have hD₁ := (ContinuousLinearMap.apply ℝ ℂ ((0,1) : XY)).hasFDerivAt.comp x hAt.hasFDerivAt
  change HasFDerivAt (fun y => planarForm β y (1,0)) _ x at hD₀
  change HasFDerivAt (fun y => planarForm β y (0,1)) _ x at hD₁
  rw [hEval₀] at hD₀
  rw [hEval₁] at hD₁
  have hh₀ := hD₀.unique ((hβAt 0).hasFDerivAt.comp x pack.hasFDerivAt)
  have hh₁ := hD₁.unique ((hβAt 1).hasFDerivAt.comp x pack.hasFDerivAt)
  have e₀ := congrArg (fun f : XY →L[ℝ] ℂ => f (0,1)) hh₀
  have e₁ := congrArg (fun f : XY →L[ℝ] ℂ => f (1,0)) hh₁
  change fderiv ℝ (planarForm β) x (0,1) (1,0) = fderiv ℝ (β 0) (pack x) (pack (0,1)) at e₀
  change fderiv ℝ (planarForm β) x (1,0) (0,1) = fderiv ℝ (β 1) (pack x) (pack (1,0)) at e₁
  rw [e₀,e₁]
  simp [pack]

run_cmd recordBoundary "ACTUAL_PLANAR_COEFFICIENT_AND_CURVE_DERIVATIVE"
private theorem covariant_boundary_product (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber)
    (hC : ∀ (f : S4 → ℂ) (s : (p : S4) → E.Fiber p),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
        (fun p => TotalSpace.mk' FiberModel p (s p)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • s q) p v = f p • A s p v + (mvfderiv (𝓡 4) f p v) • s p)
    (p : ℝ → S4) (hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ p)
    (W₀ W₁ : Set S4) (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁)
    (hMap₀ : ∀ t, p t ∈ W₀) (hMap₁ : ∀ t, p t ∈ W₁)
    (s₀ s₁ : (q : S4) → E.Fiber q)
    (hs₀ : SmoothSection E W₀ s₀) (hs₁ : SmoothSection E W₁ s₁)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z) (hRel : ∀ t, s₀ (p t) = z t • s₁ (p t))
    (t : ℝ) :
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 4) p t 1;
    A s₀ (p t) v = z t • A s₁ (p t) v + deriv z t • s₁ (p t) := by
  intro v
  let a := p t
  let C := S4LocalTwistedCharts.fundamentalChart E a
  have hMem : p t ∈ C.baseSet := mem_baseSet_trivializationAt FiberModel E.Fiber a
  let read (s : (q : S4) → E.Fiber q) : S4 → FiberModel :=
    fun q => C.continuousLinearMapAt ℂ q (s q)
  have hCoord (W : Set S4) (hW : IsOpen W) (hm : p t ∈ W)
      (s : (q : S4) → E.Fiber q) (hs : SmoothSection E W s) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞ (read s) (p t) :=
    chart_read_smooth_at E a (p t) hMem s ((hs (p t) hm).contMDiffAt (hW.mem_nhds hm))
  have hAlong (W : Set S4) (hW : IsOpen W) (hm : p t ∈ W)
      (s : (q : S4) → E.Fiber q) (hs : SmoothSection E W s) :
      HasDerivAt (read s ∘ p) (mvfderiv (𝓡 4) (read s) (p t) v) t := by
    have h := hCoord W hW hm s hs
    have hCh := mvfderiv_comp_apply t (h.mdifferentiableAt (by simp))
      (hp.contMDiffAt.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mvfderiv_eq_fderiv] at hCh
    change fderiv ℝ (read s ∘ p) t 1 = mvfderiv (𝓡 4) (read s) (p t) v at hCh
    have hDer := (((h.comp t hp.contMDiffAt).contDiffAt).differentiableAt (by simp)).hasDerivAt
    rw [hDer.hasFDerivAt.fderiv] at hCh
    have hValue : deriv (read s ∘ p) t = mvfderiv (𝓡 4) (read s) (p t) v := by
      simpa using hCh
    rw [← hValue]
    exact hDer
  have hExpand (W : Set S4) (hW : IsOpen W) (hm : p t ∈ W)
      (s : (q : S4) → E.Fiber q) (hs : SmoothSection E W s) :
      C.continuousLinearMapAt ℂ (p t) (A s (p t) v) =
        mvfderiv (𝓡 4) (read s) (p t) v +
          S4NativeSpinBundles.matrixActionComplex
            (S4FundamentalConnectionCoordinates.fundamentalGamma E A a (p t) v) (read s (p t)) :=
    S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion E A hC a
      (W ∩ C.baseSet) (hW.inter C.open_baseSet) inter_subset_right s
      (hs.mono inter_subset_left) (p t) ⟨hm,hMem⟩ v
  have hReadRel (r : ℝ) : read s₀ (p r) = z r • read s₁ (p r) := by
    change C.continuousLinearMapAt ℂ (p r) (s₀ (p r)) = _
    rw [hRel r,map_smul]
  have hFun : read s₀ ∘ p = z • (read s₁ ∘ p) := funext hReadRel
  have hDer := ((hz.differentiable (by simp) t).hasDerivAt).smul
    (hAlong W₁ hW₁ (hMap₁ t) s₁ hs₁)
  rw [← hFun] at hDer
  have hReadTangential := (hAlong W₀ hW₀ (hMap₀ t) s₀ hs₀).unique hDer
  simp only [Function.comp_apply] at hReadTangential
  apply (Function.LeftInverse.injective
    (fun x => C.symmL_continuousLinearMapAt (R := ℂ) hMem x) :
      Function.Injective (C.continuousLinearMapAt ℂ (p t)))
  rw [map_add, map_smul, map_smul, hExpand W₀ hW₀ (hMap₀ t) s₀ hs₀,
    hExpand W₁ hW₁ (hMap₁ t) s₁ hs₁, hReadTangential, hReadRel t, map_smul, smul_add]
  change (_ + _) + _ = (_ + _) + _
  abel

run_cmd recordBoundary "ACTUAL_BOUNDARY_PRODUCT_WITH_SAME_CONNECTION"
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_axis_curvature_uses_its_literal_first_line_clutch_winding :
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
    ∀ (n : ℕ),
      let F := EuclideanSpace ℂ (Fin n);
      ∀ (J : (q : S4) → E.Fiber q →L[ℂ] F)
        (R : (q : S4) → F →L[ℂ] E.Fiber q),
        (∀ (q : S4) (v : E.Fiber q) (w : F),
          inner ℂ (J q v) w = inner ℂ v (R q w)) →
        (∀ (q : S4) (v : E.Fiber q), R q (J q v) = v) →
        (∀ a : S4,
          let e := S4LocalTwistedCharts.fundamentalChart E a;
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
            (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
          ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
            (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet) →
        let rot := RoundS4CyclicGeometry.sphereRotate θ;
        (∀ (sectionIn : (x : S4) → E.Fiber x),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (sectionIn x)) →
          ∃ τ : (x : S4) → E.Fiber x,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
              (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model x (τ x)) ∧
            (∀ p : S4, τ (rot p) = lift p (sectionIn p)) ∧
            ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
              A τ (rot p) (mfderiv (𝓡 4) (𝓡 4) rot p v) = lift p (A sectionIn p v)) →
        let readProj := fun (a : S4) (p : Axis) =>
          let chart := S4LocalTwistedCharts.fundamentalChart E a;
          LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            ((chart.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
              ((proj p).comp (chart.symmL ℂ (p : S4)).toLinearMap));
        ∀ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
          (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
            axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) →
          (∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
            let curv := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
              E A hA hC a (p : S4) hp (axisBivector p);
            lineCurvature p = Matrix.trace (readProj a p * curv)) →
          Continuous lineCurvature →
          let X := EuclideanSpace ℝ (Fin 2);
          let E4 := S4StereographicMetric.E4;
          letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
          letI : BorelSpace S4 := S4RoundVolume.borelSpace;
          let emb := fun x : X => (!₂[x 0, x 1, 0, 0] : E4);
          let q := fun (c : Bool) (x : X) => S4StereographicMetric.sphereMap c (emb x);
          let U := Metric.ball (0 : X) 2;
          let native := fun c : Bool => if c then RoundS4CyclicGeometry.chartInfinityOPH
            else RoundS4CyclicGeometry.chartZeroOPH;
          let readDisk := fun (c : Bool) (p : S4) => (!₂[native c p 0, native c p 1] : X);
          let W := fun c : Bool => (native c).source ∩ readDisk c ⁻¹' U;
          let b := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : X);
          let col := fun (c : Bool) (x v : X) => mfderiv 𝓘(ℝ, X) (𝓡 4) (q c) x v;
          let weight := fun x : X => (S4StereographicMetric.conformalFactor (emb x))^2;
          ∀ axChart : X → Axis,
            (∀ x : X, (axChart x : S4) = q false x) → Measurable axChart →
            let area := Measure.map axChart ((volume : Measure X).withDensity
              (fun x => ENNReal.ofReal (weight x)));
            ∃ (hfix : ∀ (c : Bool) (x : X), q c x ∈ RoundS4CyclicGeometry.axis)
              (e : Bool → Fin 2 → X → F),
              let ax := fun (c : Bool) (x : X) => (⟨q c x, hfix c x⟩ : Axis);
              let raw := fun (c : Bool) (i : Fin 2) (p : S4) => R p (e c i (readDisk c p));
              let det := fun (c : Bool) (p : S4) => E.determinant p ![raw c 0 p,raw c 1 p];
              let W₁ := fun c : Bool => W c ∩ {p | det c p ≠ 0};
              let s := fun (c : Bool) (i : Fin 2) (p : S4) =>
                if i = 0 then raw c 0 p else (det c p)⁻¹ • raw c 1 p;
              let β := fun (c : Bool) (i : Fin 2) (x : X) =>
                inner ℂ (s c 0 (q c x)) (A (s c 0) (q c x) (col c x (b i)));
              (∀ c : Bool, IsOpen (W₁ c) ∧ MapsTo (q c) U (W₁ c) ∧
                (∀ i : Fin 2, ContDiffOn ℝ ∞ (e c i) U ∧
                  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
                    (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s c i p)) (W₁ c) ∧
                  ContDiffOn ℝ ∞ (β c i) U) ∧
                ∀ x ∈ U,
                  s c 0 (q c x) = R (q c x) (e c 0 x) ∧
                  Orthonormal ℂ (fun i : Fin 2 => s c i (q c x)) ∧
                  E.determinant (q c x) (fun i : Fin 2 => s c i (q c x)) = 1 ∧
                  proj (ax c x) (s c 0 (q c x)) = s c 0 (q c x) ∧
                  proj (ax c x) (s c 1 (q c x)) = 0 ∧
                  A (s c 0) (q c x) (col c x (b 0)) = β c 0 x • s c 0 (q c x) ∧
                  A (s c 0) (q c x) (col c x (b 1)) = β c 1 x • s c 0 (q c x) ∧
                  fderiv ℝ (β c 1) x (b 0) - fderiv ℝ (β c 0) x (b 1) =
                    weight x • lineCurvature (ax c x)) ∧
              let x₀ := fun t : ℝ => (!₂[Real.cos t, Real.sin t] : X);
              let x₁ := fun t : ℝ => (!₂[-Real.cos t, Real.sin t] : X);
              let p := fun t : ℝ => q false (x₀ t);
              let z := fun t : ℝ => inner ℂ (s true 0 (p t)) (s false 0 (p t));
              (∀ t : ℝ, q true (x₁ t) = p t ∧ ‖z t‖ = 1 ∧
                (Matrix.of (fun i j : Fin 2 => inner ℂ (s true i (p t)) (s false j (p t)))) =
                  Matrix.diagonal ![z t, (z t)⁻¹] ∧
                (-Real.sin t) • β false 0 (x₀ t) + Real.cos t • β false 1 (x₀ t) -
                  (Real.sin t • β true 0 (x₁ t) + Real.cos t • β true 1 (x₁ t)) =
                  deriv z t / z t) ∧
              ContDiff ℝ ∞ z ∧ Function.Periodic z (2 * Real.pi) ∧
              Integrable lineCurvature area ∧
              ∃ (phase : ℝ → ℝ) (k : ℤ) (loop : Path (1 : Circle) 1),
                ContinuousOn phase (Set.Icc (-Real.pi) Real.pi) ∧
                (∀ t ∈ Set.Icc (-Real.pi) Real.pi, z t = Complex.exp (Complex.I * (phase t : ℂ))) ∧
                phase Real.pi - phase (-Real.pi) = 2 * Real.pi * (k : ℝ) ∧
                (∀ t : unitInterval, ((loop t : Circle) : ℂ) =
                  z (-Real.pi + (2 * Real.pi) * (t : ℝ)) / z (-Real.pi)) ∧
                circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd k ∧
                (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p : Axis, lineCurvature p ∂area) = -(k : ℂ) := by
  intro E A hA hC S4 Axis E5 V Adapted ν ell hPos hLt θ eigFirst eigOther lift d
    hEigen hAdapted hLift proj n F J R hAdj hLeft hRead rot hCov readProj
    axisBivector lineCurvature hBiv hCurv hCurvature X E4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro emb q U native readDisk W b col weight axChart hChart hMeas area
  have hBuild (c : Bool) :=
    OriginalAxisFramesGiveTheLiteralLineConnectionCurl.the_original_axis_frames_give_the_literal_line_connection_curl
      E A hA hC ν ell hPos hLt lift hEigen hAdapted hLift n J R hAdj hLeft hRead hCov
        axisBivector lineCurvature hBiv hCurv c
  choose hfix e hFrames using hBuild
  refine ⟨hfix,e,?_⟩
  intro ax raw det W₁ s β
  refine ⟨hFrames,?_⟩
  intro x₀ x₁ p z
  run_tac do liftM (recordBoundary "LITERAL_B813_BOTH_DISK_FRAMES")
  obtain ⟨axInfinity,hInfinity,_,_,_,hReflect,_,_⟩ :=
    S4OriginalFixedAxisAreaInItsTwoOrientedDisks.the_original_fixed_axis_area_is_its_two_oriented_disk_measures
      axChart hChart hMeas
  have hq (c : Bool) : ContMDiff 𝓘(ℝ, X) (𝓡 4) ∞ (q c) :=
    (S4StereographicMetric.sphereMap_smooth c ∞).comp diskEmbedding.contDiff.contMDiff
  have hpc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ p :=
    (hq false).comp (diskCurve_smooth false).contMDiff
  have hmem (c : Bool) (t : ℝ) : diskCurve c t ∈ U := by
    rw [Metric.mem_ball,dist_zero_right,diskCurve_norm]
    norm_num
  have hEqPoint (t : ℝ) : q true (x₁ t) = p t := by
    have he := congrArg (fun y : Axis => (y : S4))
      (hReflect (x₀ t) (diskCurve_norm false t))
    exact (hInfinity (x₁ t)).symm.trans (he.trans (hChart (x₀ t)))
  have hpOpen (c : Bool) (t : ℝ) : p t ∈ W₁ c := by
    cases c
    · exact (hFrames false).2.1 (hmem false t)
    · rw [← hEqPoint t]
      exact (hFrames true).2.1 (hmem true t)
  have hSmooth (c : Bool) (i : Fin 2) : SmoothSection E (W₁ c) (s c i) :=
    ((hFrames c).2.2.1 i).2.1
  let FrameData (y : Axis) (c : Bool) :=
    Orthonormal ℂ (fun i => s c i (y : S4)) ∧
      E.determinant (y : S4) (fun i => s c i (y : S4)) = 1 ∧
      proj y (s c 0 (y : S4)) = s c 0 (y : S4) ∧ proj y (s c 1 (y : S4)) = 0
  have hData (c : Bool) (y : X) (hy : y ∈ U) : FrameData (ax c y) c := by
    have h := (hFrames c).2.2.2 y hy
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hFrame (t : ℝ) :
      s false 0 (p t) = z t • s true 0 (p t) ∧ ‖z t‖ = 1 ∧
      Matrix.of (fun i j : Fin 2 => inner ℂ (s true i (p t)) (s false j (p t))) =
        Matrix.diagonal ![z t,(z t)⁻¹] := by
    have hi := hData false (x₀ t) (hmem false t)
    have hAxisEq : ax true (x₁ t) = ax false (x₀ t) := Subtype.ext (hEqPoint t)
    have ho : FrameData (ax false (x₀ t)) true :=
      hAxisEq ▸ hData true (x₁ t) (hmem true t)
    exact same_projector_frames E (p t) (proj (ax false (x₀ t)))
      (fun i => s true i (p t)) (fun i => s false i (p t))
      ho.1 hi.1 ho.2.1 hi.2.1 ho.2.2.1 ho.2.2.2 hi.2.2.1 hi.2.2.2
  have hz : ContDiff ℝ ∞ z := by
    have hO := (hFrames true).1.inter (hFrames false).1
    have hPair :=
      (OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant.the_same_native_hermitian_pair_and_determinant_are_smooth_on_open
        E (W₁ true ∩ W₁ false) (s true 0) (s false 0) hO
        ((hSmooth true 0).mono inter_subset_left)
        ((hSmooth false 0).mono inter_subset_right)).1
    exact (hPair.comp_contMDiff hpc (fun t => ⟨hpOpen true t,hpOpen false t⟩)).contDiff
  have hper : Function.Periodic z (2 * Real.pi) := by
    intro t
    have hPoint : p (t + 2 * Real.pi) = p t := by
      change q false (!₂[Real.cos (t + 2 * Real.pi),Real.sin (t + 2 * Real.pi)]) =
        q false (!₂[Real.cos t,Real.sin t])
      rw [Real.cos_add_two_pi,Real.sin_add_two_pi]
    change inner ℂ (s true 0 (p (t+2*Real.pi))) (s false 0 (p (t+2*Real.pi))) = _
    rw [hPoint]
  have hCoe (c : Bool) (t : ℝ) :
      A (s c 0) (p t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) p t 1) =
        ((diskVelocity c t).1 • β c 0 (diskCurve c t) +
          (diskVelocity c t).2 • β c 1 (diskCurve c t)) • s c 0 (p t) := by
    have hh := (hFrames c).2.2.2 (diskCurve c t) (hmem c t)
    have h := curve_components E A (q c) (hq c) (s c 0) c t _ _
      hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1
    have hpEq : p = q c ∘ diskCurve c := by
      cases c
      · rfl
      · funext r
        exact (hEqPoint r).symm
    rw [hpEq]
    exact h
  let q₀ : ℝ → ℂ := fun t => (-Real.sin t) • β false 0 (x₀ t) + Real.cos t • β false 1 (x₀ t)
  let q₁ : ℝ → ℂ := fun t => Real.sin t • β true 0 (x₁ t) + Real.cos t • β true 1 (x₁ t)
  have hLog (t : ℝ) : q₀ t - q₁ t = deriv z t / z t := by
    have hv := covariant_boundary_product E A hC p hpc (W₁ false) (W₁ true)
      (hFrames false).1 (hFrames true).1 (hpOpen false) (hpOpen true)
      (s false 0) (s true 0) (hSmooth false 0) (hSmooth true 0) z hz
      (fun r => (hFrame r).1) t
    dsimp only at hv
    rw [hCoe false t,hCoe true t,(hFrame t).1,smul_smul,smul_smul] at hv
    change (q₀ t * z t) • s true 0 (p t) =
      (z t * q₁ t) • s true 0 (p t) + deriv z t • s true 0 (p t) at hv
    have hself : inner ℂ (s true 0 (p t)) (s true 0 (p t)) = 1 := by
      have hAxisEq : ax true (x₁ t) = ax false (x₀ t) := Subtype.ext (hEqPoint t)
      have ho : FrameData (ax false (x₀ t)) true := hAxisEq ▸ hData true (x₁ t) (hmem true t)
      simpa using (orthonormal_iff_ite.mp ho.1 0 0)
    have hscalar := congrArg (inner ℂ (s true 0 (p t))) hv
    simp only [inner_add_right,inner_smul_right,hself,mul_one] at hscalar
    have hNe : z t ≠ 0 := by
      intro h
      have hn := (hFrame t).2.1
      simp [h] at hn
    apply (eq_div_iff hNe).2
    linear_combination hscalar
  refine ⟨fun t => ⟨hEqPoint t,(hFrame t).2.1,(hFrame t).2.2,hLog t⟩,hz,hper,?_⟩
  run_tac do liftM (recordBoundary "ACTUAL_EQUATOR_TRANSITION_AND_LOG_DERIVATIVE")
  obtain ⟨phase,k,loop,hPhase,hExp,hPeriod,hLoop,hWind⟩ :=
    actual_phase_lift z hz.continuous (fun t => (hFrame t).2.1) hper
  let O : Set XY := pack ⁻¹' U
  let PR : Bool → XY → XY →L[ℝ] ℂ := fun c => planarForm (β c)
  let disk : Set XY := {x | x.1^2+x.2^2 ≤ 1}
  let curl (c : Bool) (x : XY) : ℂ :=
    fderiv ℝ (PR c) x (1,0) (0,1) - fderiv ℝ (PR c) x (0,1) (1,0)
  have hO : IsOpen O := Metric.isOpen_ball.preimage pack.continuous
  have hDisk : disk ⊆ O := by
    intro y hy
    change pack y ∈ U
    rw [Metric.mem_ball,dist_zero_right]
    have h := disk_round_eq (pack y)
    rw [(pack_coordinate y).1,(pack_coordinate y).2] at h
    change y.1^2 + y.2^2 ≤ 1 at hy
    nlinarith [norm_nonneg (pack y)]
  have hβ (c : Bool) (i : Fin 2) : ContDiffOn ℝ ∞ (β c i) U :=
    ((hFrames c).2.2.1 i).2.2
  have hPR (c : Bool) : ContDiffOn ℝ ∞ (PR c) O := planarForm_smooth (β c) U (hβ c)
  have hDiff (c : Bool) (y : XY) (hy : y ∈ O) : DifferentiableAt ℝ (PR c) y :=
    (((hPR c) y hy).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have hContDer (c : Bool) : ContinuousOn (fderiv ℝ (PR c)) O :=
    (hPR c).continuousOn_fderiv_of_isOpen hO (by simp)
  have hLogPR (t : ℝ) :
      PR false (Real.cos t,Real.sin t) (-Real.sin t,Real.cos t) -
        PR true (-Real.cos t,Real.sin t) (Real.sin t,Real.cos t) = deriv z t / z t := by
    rw [planarForm_value,planarForm_value,pack_value,pack_value]
    exact hLog t
  have hStokes := OriginalTwoDiskCurvatureIntegralIsNegativeEquatorWinding.the_original_two_disk_curvature_integral_is_negative_equator_winding
    O O (PR false) (PR true) hO hDisk (hDiff false) (hContDer false)
    hO hDisk (hDiff true) (hContDer true) Set.univ z phase isOpen_univ (subset_univ _)
    (fun t _ => hz.differentiable (by simp) t) (hz.continuous_deriv (by simp)).continuousOn
    hPhase hExp (fun t _ => by simpa only [neg_neg] using hLogPR t)
  have hCurl (c : Bool) (x : X) (hx : x ∈ Metric.closedBall 0 1) :
      curl c (x 0,x 1) = weight x • lineCurvature (ax c x) := by
    have hPack : pack (x 0,x 1) = x := by
      apply WithLp.ofLp_injective 2
      funext j
      fin_cases j
      · exact (pack_coordinate (x 0,x 1)).1
      · exact (pack_coordinate (x 0,x 1)).2
    have hUx : x ∈ U := Metric.closedBall_subset_ball (by norm_num) hx
    have h := planar_curl_pack (β c) U Metric.isOpen_ball (hβ c) (x 0,x 1)
      (by rwa [hPack])
    rw [hPack] at h
    refine h.trans ?_
    exact (hFrames c).2.2.2 x hUx |>.2.2.2.2.2.2.2
  have hAx0 : ax false = axChart := funext fun x => Subtype.ext (hChart x).symm
  have hAx1 : ax true = axInfinity := funext fun x => Subtype.ext (hInfinity x).symm
  have hCL₀ (x : X) (hx : x ∈ Metric.closedBall 0 1) :
      curl false (x 0,x 1) = weight x • lineCurvature (axChart x) := by
    rw [← hAx0]
    exact hCurl false x hx
  have hCL₁ (x : X) (hx : x ∈ Metric.closedBall 0 1) :
      curl true (x 0,x 1) = weight x • lineCurvature (axInfinity x) := by
    rw [← hAx1]
    exact hCurl true x hx
  have hArea := S4ActualAxisIntegralIsItsTwoUnweightedDiskCurls.the_actual_axis_integral_is_its_two_unweighted_disk_curls
    axChart axInfinity hChart hInfinity hMeas lineCurvature (curl false) (curl true)
    hCurvature.measurable hStokes.1 hStokes.2.1 hCL₀ hCL₁
  refine ⟨hArea.1,phase,k,loop,hPhase,hExp,hPeriod,hLoop,hWind,?_⟩
  rw [hArea.2]
  exact hStokes.2.2.2 k hPeriod

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAxisCurvatureUsesItsLiteralFirstLineClutchWinding
