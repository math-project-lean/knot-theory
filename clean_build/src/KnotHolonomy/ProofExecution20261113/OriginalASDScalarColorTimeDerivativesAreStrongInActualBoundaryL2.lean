import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2

universe u v

private def recordBoundary (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("B1083_BOUNDARY " ++ name)
  out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem lp_curve_of_envelope
    {α C : Type*} [MeasurableSpace α] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure α} {I : Set ℝ} {m : α → ℝ}
    (f : ℝ → α → C) (hm : MemLp m 2 μ)
    (hMeas : ∀ t ∈ I, AEStronglyMeasurable (f t) μ)
    (hBound : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖f t y‖ ≤ m y) :
    ∃ X : ℝ → Lp C 2 μ, ∀ t ∈ I, (fun y => X t y) =ᵐ[μ] f t := by
  classical
  have hLp (t : ℝ) (ht : t ∈ I) : MemLp (f t) 2 μ :=
    hm.of_le (hMeas t ht) (hBound.mono fun y hy => (hy t ht).trans (le_abs_self (m y)))
  refine ⟨fun t => if ht : t ∈ I then (hLp t ht).toLp (f t) else 0, ?_⟩
  intro t ht
  simpa only [dite_eq_left ht] using MemLp.coeFn_toLp (hLp t ht)

set_option linter.style.haveILetI false in
private theorem dominated_strong_lp_derivative
    {α C : Type*} [MeasurableSpace α] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure α} {I : Set ℝ} (hOpen : IsOpen I) (hConvex : Convex ℝ I)
    {m : α → ℝ} (hm : MemLp m 2 μ)
    (f g : ℝ → α → C) (X Y : ℝ → Lp C 2 μ)
    (hX : ∀ t ∈ I, (fun y => X t y) =ᵐ[μ] f t)
    (hY : ∀ t ∈ I, (fun y => Y t y) =ᵐ[μ] g t)
    (hDerivative : ∀ t ∈ I, ∀ y, HasDerivAt (fun s => f s y) (g t y) t)
    (hBound : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖g t y‖ ≤ m y)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivAt X (Y t) t := by
  let l := 𝓝[≠] t
  let err := fun (s : ℝ) (y : α) => slope (fun r => f r y) t s - g t y
  let bound := fun y : α => ‖((2 : ℝ) • m) y‖ₑ ^ (2 : ℝ)
  have hNear : ∀ᶠ s in l, s ∈ I ∧ s ≠ t := by
    have hI : ∀ᶠ s in l, s ∈ I := nhdsWithin_le_nhds (hOpen.mem_nhds ht)
    have hNe : ∀ᶠ s in l, s ≠ t := by
      change {s : ℝ | s ≠ t} ∈ 𝓝[≠] t
      exact self_mem_nhdsWithin
    exact hI.and hNe
  have hErr (s : ℝ) (hs : s ∈ I) : (fun y => (slope X t s - Y t) y) =ᵐ[μ] err s := by
    rw [slope_def_module]
    let r : ℝ := (s - t)⁻¹
    filter_upwards [Lp.coeFn_sub (r • (X s - X t)) (Y t), Lp.coeFn_smul r (X s - X t),
        Lp.coeFn_sub (X s) (X t), hX s hs, hX t ht, hY t ht]
      with y hSub hSmul hDiff hXs hXt hYt
    simp only [Pi.sub_apply, Pi.smul_apply] at hSub hSmul hDiff
    change (r • (X s - X t) - Y t) y = r • (f s y - f t y) - g t y
    rw [hSub, hSmul, hDiff, hXs, hXt, hYt]
  have hMeas (s : ℝ) (hs : s ∈ I) : AEStronglyMeasurable (err s) μ :=
    (Lp.aestronglyMeasurable (slope X t s - Y t)).congr (hErr s hs)
  have hDom : ∀ᶠ s in l, ∀ᵐ y ∂μ, ‖err s y‖ₑ ^ (2 : ℝ) ≤ bound y := by
    filter_upwards [hNear] with s hs
    filter_upwards [hBound] with y hy
    have hDist : ‖f s y - f t y‖ ≤ m y * ‖s - t‖ :=
      hConvex.norm_image_sub_le_of_norm_deriv_le
        (fun r hr => (hDerivative r hr y).differentiableAt)
        (by
          intro r hr
          rw [(hDerivative r hr y).deriv]
          exact hy r hr)
        ht hs.1
    have hSlope : ‖slope (fun r => f r y) t s‖ ≤ m y := by
      rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).mpr hDist
    refine ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ?_) (by norm_num)
    change ‖slope (fun r => f r y) t s - g t y‖ ≤ ‖((2 : ℝ) • m) y‖
    calc
      _ ≤ ‖slope (fun r => f r y) t s‖ + ‖g t y‖ := norm_sub_le _ _
      _ ≤ m y + m y := add_le_add hSlope (hy t ht)
      _ ≤ _ := by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          ← two_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  have hFin : (∫⁻ y, bound y ∂μ) ≠ (∞ : ℝ≥0∞) := by
    have hTwo : MemLp ((2 : ℝ) • m) 2 μ := hm.const_smul (2 : ℝ)
    simpa only [bound, ENNReal.toReal_ofNat] using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hTwo.eLpNorm_lt_top).ne
  have hIntegrals : Tendsto (fun s => ∫⁻ y, ‖err s y‖ₑ ^ (2 : ℝ) ∂μ) l (𝓝 0) := by
    have hLimit : ∀ᵐ y ∂μ, Tendsto (fun s => ‖err s y‖ₑ ^ (2 : ℝ)) l (𝓝 (0 : ℝ≥0∞)) :=
      Filter.Eventually.of_forall fun y => by
        have hδ : Tendsto (fun s => err s y) l (𝓝 (0 : C)) := by
          simpa only [err, sub_self] using (hDerivative t ht y).tendsto_slope.sub_const (g t y)
        simpa only [Function.comp_def, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto ‖(0 : C)‖ₑ).comp
            ((continuous_enorm.tendsto (0 : C)).comp hδ)
    have hM : ∀ᶠ s in l, AEMeasurable (fun y => ‖err s y‖ₑ ^ (2 : ℝ)) μ := by
      filter_upwards [hNear] with s hs
      letI : MeasurableSpace C := borel C
      letI : BorelSpace C := ⟨rfl⟩
      exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp
        continuous_enorm.measurable).comp_aemeasurable (hMeas s hs.1).aemeasurable
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence' bound hM hDom hFin hLimit
  have hNorm : Tendsto (fun s => eLpNorm (err s) 2 μ) l (𝓝 0) := by
    have hRoot : Tendsto (fun s => (∫⁻ y, ‖err s y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hIntegrals
    refine hRoot.congr' ?_
    filter_upwards [hNear] with s hs
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (hMeas s hs.1), ENNReal.toReal_ofNat]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (slope X t) (Y t)).mpr
  refine hNorm.congr' ?_
  filter_upwards [hNear] with s hs
  exact eLpNorm_congr_ae ((Lp.coeFn_sub (slope X t s) (Y t)).symm.trans (hErr s hs.1)).symm

run_cmd recordBoundary "DOMINATED_STRONG_LP_DERIVATIVE"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem same_original_color_time_jets_are_strong_l2_and_mode_derivatives :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Kb := ASDGeometry.endKnot (K := K) e;
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
  let μ := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure Kb (ν : ℝ);
  let EndR := Lp C 2 μ;
  let Tensor₀ := ASDAdjoint.CovariantTensor E 0;
  ∀ (a b : ℝ), 1 ≤ a → a < b →
    let I := Set.Ioo a b;
    ∀ (fallback : Completion.PositiveTime) (F G₀ : Tensor₀),
      CovariantSobolev.SmoothTensor ad F → CovariantSobolev.SmoothTensor ad G₀ →
      let coeff := fun (T : Tensor₀) (y : B) (t : ℝ) => (idColor
        (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
          ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
            (fun p => T p 0) (y.val, if ht : 0 < t then (⟨t,ht⟩ : Completion.PositiveTime) else fallback)).restrictScalars ℝ)) : C);
      let f₀ := fun (T : Tensor₀) (t : ℝ) (y : B) => coeff T y t;
      let f₁ := fun (T : Tensor₀) (t : ℝ) (y : B) => deriv (coeff T y) t;
      let f₂ := fun (T : Tensor₀) (t : ℝ) (y : B) => deriv (deriv (coeff T y)) t;
      (∀ (t : ℝ), t ∈ I → ∀ T ∈ ({F,G₀} : Set Tensor₀),
        AEStronglyMeasurable (f₀ T t) μ ∧ AEStronglyMeasurable (f₁ T t) μ ∧ AEStronglyMeasurable (f₂ T t) μ) →
      (∃ m : B → ℝ, MemLp m 2 μ ∧ ∀ᵐ y ∂μ, ∀ t ∈ I, ∀ T ∈ ({F,G₀} : Set Tensor₀),
        ‖f₀ T t y‖ ≤ m y ∧ ‖f₁ T t y‖ ≤ m y ∧ ‖f₂ T t y‖ ≤ m y) →
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
      ∀ (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (eb : HilbertBasis ℕ ℂ V),
        ∃ x₀ x₁ x₂ : ℝ → V,
          (∀ t ∈ I,
            let z₀ := WithLp.ofLp (readScalar (x₀ t));
            let z₁ := WithLp.ofLp (readScalar (x₁ t));
            let z₂ := WithLp.ofLp (readScalar (x₂ t));
            ((fun y : B => z₀.1 y) =ᵐ[μ] f₀ F t) ∧
            ((fun y : B => z₀.2 y) =ᵐ[μ] f₀ G₀ t) ∧
            ((fun y : B => z₁.1 y) =ᵐ[μ] f₁ F t) ∧
            ((fun y : B => z₁.2 y) =ᵐ[μ] f₁ G₀ t) ∧
            ((fun y : B => z₂.1 y) =ᵐ[μ] f₂ F t) ∧
            ((fun y : B => z₂.2 y) =ᵐ[μ] f₂ G₀ t)) ∧
          (∀ t ∈ I, HasDerivAt x₀ (x₁ t) t ∧ HasDerivAt x₁ (x₂ t) t) ∧
          ∀ (j : ℕ) (t : ℝ), t ∈ I →
            HasDerivAt (fun s => (eb.repr (x₀ s)) j) ((eb.repr (x₁ t)) j) t ∧
            HasDerivAt (fun s => (eb.repr (x₁ s)) j) ((eb.repr (x₂ t)) j) t
:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad cyl off φ κ Δ hGeom hWeight e U hU hRegion C idColor Kb B μ EndR
    Tensor₀ a b ha hab I fallback F G₀ hF hG coeff f₀ f₁ f₂ hMeas hEnvelope
    V vNorm vInner vComplete readScalar eb
  have hOpen : IsOpen I := isOpen_Ioo
  have hConvex : Convex ℝ I := convex_Ioo _ _
  have hOff (y : B) (tm : Completion.PositiveTime) : off e (y.val, tm) := by
    cases e
    · change (y.val, tm) ∉ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.innerOpenEnd_surface_preimage]
      exact y.property
    · change (y.val, tm) ∉ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
      rw [G.outerOpenEnd_surface_preimage]
      exact y.property
  have hJets (T : Tensor₀) (hT : CovariantSobolev.SmoothTensor ad T)
      (t : ℝ) (ht : t ∈ I) (y : B) :
      HasDerivAt (fun s => f₀ T s y) (f₁ T t y) t ∧
      HasDerivAt (fun s => f₁ T s y) (f₂ T t y) t := by
    have htOne : 1 < t := ha.trans_lt ht.1
    have htZero : 0 < t := zero_lt_one.trans htOne
    let tm : Completion.PositiveTime := ⟨t, htZero⟩
    let nativeCoeff : ℝ → C := fun s => (idColor
      (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
        ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
          (fun p => T p 0)
          (y.val, if hs : 0 < s then (⟨s, hs⟩ : Completion.PositiveTime) else tm)).restrictScalars ℝ)) : C)
    have hNative : ContDiffAt ℝ ∞ nativeCoeff t :=
      (OriginalASDEndScalarHasItsLiteralTimeDerivatives.same_original_scalar_temporal_jets_are_the_exact_color_derivatives
        S hGeom hWeight e U hU hRegion T hT (y.val, tm) (hOff y tm) htOne).1
    have hSame : coeff T y =ᶠ[𝓝 t] nativeCoeff := by
      filter_upwards [Ioi_mem_nhds htZero] with s hs
      change s > 0 at hs
      simp only [coeff, nativeCoeff, dite_eq_left hs]
    have hSmooth : ContDiffAt ℝ ∞ (coeff T y) t := hNative.congr_of_eventuallyEq hSame
    have hSmoothDeriv : ContDiffAt ℝ 1 (deriv (coeff T y)) t :=
      hSmooth.derivWithin (by simp)
    exact ⟨(hSmooth.differentiableAt (by simp)).hasDerivAt,
      hSmoothDeriv.differentiableAt_one.hasDerivAt⟩
  obtain ⟨m, hm, hBound⟩ := hEnvelope
  have hChannel (T : Tensor₀) (hTMem : T ∈ ({F, G₀} : Set Tensor₀))
      (hT : CovariantSobolev.SmoothTensor ad T) :
      ∃ X₀ X₁ X₂ : ℝ → EndR,
        (∀ t ∈ I, (fun y : B => X₀ t y) =ᵐ[μ] f₀ T t) ∧
        (∀ t ∈ I, (fun y : B => X₁ t y) =ᵐ[μ] f₁ T t) ∧
        (∀ t ∈ I, (fun y : B => X₂ t y) =ᵐ[μ] f₂ T t) ∧
        (∀ t ∈ I, HasDerivAt X₀ (X₁ t) t ∧ HasDerivAt X₁ (X₂ t) t) := by
    have hB₀ : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖f₀ T t y‖ ≤ m y :=
      hBound.mono fun y hy t ht => (hy t ht T hTMem).1
    have hB₁ : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖f₁ T t y‖ ≤ m y :=
      hBound.mono fun y hy t ht => (hy t ht T hTMem).2.1
    have hB₂ : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖f₂ T t y‖ ≤ m y :=
      hBound.mono fun y hy t ht => (hy t ht T hTMem).2.2
    obtain ⟨X₀, hX₀⟩ := lp_curve_of_envelope (f₀ T) hm
      (fun t ht => (hMeas t ht T hTMem).1) hB₀
    obtain ⟨X₁, hX₁⟩ := lp_curve_of_envelope (f₁ T) hm
      (fun t ht => (hMeas t ht T hTMem).2.1) hB₁
    obtain ⟨X₂, hX₂⟩ := lp_curve_of_envelope (f₂ T) hm
      (fun t ht => (hMeas t ht T hTMem).2.2) hB₂
    refine ⟨X₀, X₁, X₂, hX₀, hX₁, hX₂, fun t ht => ⟨?_, ?_⟩⟩
    · exact dominated_strong_lp_derivative hOpen hConvex hm (f₀ T) (f₁ T) X₀ X₁ hX₀ hX₁
        (fun t ht y => (hJets T hT t ht y).1) hB₁ t ht
    · exact dominated_strong_lp_derivative hOpen hConvex hm (f₁ T) (f₂ T) X₁ X₂ hX₁ hX₂
        (fun t ht y => (hJets T hT t ht y).2) hB₂ t ht
  obtain ⟨X₀, X₁, X₂, hX₀, hX₁, hX₂, hX⟩ := hChannel F (by simp) hF
  obtain ⟨Y₀, Y₁, Y₂, hY₀, hY₁, hY₂, hY⟩ := hChannel G₀ (by simp) hG
  let encode : EndR × EndR →L[ℝ] V :=
    readScalar.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ EndR EndR).symm.toContinuousLinearMap
  have hReadback (r s : EndR) : WithLp.ofLp (readScalar (encode (r, s))) = (r, s) := by
    change WithLp.ofLp (readScalar (readScalar.symm (WithLp.toLp 2 (r, s)))) = (r, s)
    rw [readScalar.apply_symm_apply]
  let x₀ := fun t => encode (X₀ t, Y₀ t)
  let x₁ := fun t => encode (X₁ t, Y₁ t)
  let x₂ := fun t => encode (X₂ t, Y₂ t)
  have hStrong (t : ℝ) (ht : t ∈ I) : HasDerivAt x₀ (x₁ t) t ∧ HasDerivAt x₁ (x₂ t) t :=
    ⟨encode.hasFDerivAt.comp_hasDerivAt t ((hX t ht).1.prodMk (hY t ht).1),
     encode.hasFDerivAt.comp_hasDerivAt t ((hX t ht).2.prodMk (hY t ht).2)⟩
  refine ⟨x₀, x₁, x₂, ?_, hStrong, ?_⟩
  · intro t ht
    simpa only [x₀, x₁, x₂, hReadback] using
      And.intro (hX₀ t ht) (And.intro (hY₀ t ht) (And.intro (hX₁ t ht)
        (And.intro (hY₁ t ht) (And.intro (hX₂ t ht) (hY₂ t ht)))))
  · intro j t ht
    let mode : V →L[ℝ] ℂ :=
      ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
        eb.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    exact ⟨mode.hasFDerivAt.comp_hasDerivAt t (hStrong t ht).1,
      mode.hasFDerivAt.comp_hasDerivAt t (hStrong t ht).2⟩

run_cmd recordBoundary "ACTUAL_STRONG_AND_MODAL_JETS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2
