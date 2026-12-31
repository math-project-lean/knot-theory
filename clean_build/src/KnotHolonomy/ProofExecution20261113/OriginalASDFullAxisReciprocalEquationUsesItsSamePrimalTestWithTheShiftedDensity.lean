import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisReciprocalEquationUsesItsSamePrimalTestWithTheShiftedDensity

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1422:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c95baad5b40b_B1422_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1

private theorem shifted_measure (U W : Set X4) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hWU : closure W ⊆ U) {rho w : X4 → ℝ}
    (hr : ContDiff ℝ ∞ rho) (hrPos : ∀ x, 0 < rho x)
    (hw : ContDiffOn ℝ ∞ w U) (hwPos : ∀ x ∈ U, 0 < w x) :
    let flat := (volume : Measure X4).restrict W
    let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x))
    let rhoShift := fun x => rho x * (w x)^2
    let physShift := flat.withDensity (fun x => ENNReal.ofReal (rhoShift x))
    ContDiffOn ℝ ∞ rhoShift U ∧ (∀ x ∈ U, 0 < rhoShift x) ∧
    physShift = phys.withDensity (fun x => ENNReal.ofReal ((w x)^2)) ∧
    physShift ≪ phys ∧ phys ≪ physShift ∧ physShift ≪ flat ∧ flat ≪ physShift ∧
    AEMeasurable (fun x => ENNReal.ofReal ((w x)^2)) phys ∧
    ∃ M : ENNReal, M ≠ ⊤ ∧ physShift ≤ M • phys := by
  intro flat phys rhoShift physShift
  let r := fun x : X4 => ENNReal.ofReal (rho x)
  let q := fun x : X4 => ENNReal.ofReal ((w x)^2)
  have hWS : W ⊆ U := subset_closure.trans hWU
  have hSquare : ContDiffOn ℝ ∞ (fun x => (w x)^2) U := hw.pow 2
  have hrM : AEMeasurable r flat := hr.continuous.measurable.ennreal_ofReal.aemeasurable
  have hqM : AEMeasurable q flat :=
    ((hSquare.continuousOn.mono hWS).aemeasurable hW.measurableSet).ennreal_ofReal
  have hPF : phys ≪ flat := withDensity_absolutelyContinuous flat r
  have hFP : flat ≪ phys := by
    apply withDensity_absolutelyContinuous' hrM
    exact Eventually.of_forall (fun x => (ENNReal.ofReal_pos.mpr (hrPos x)).ne')
  have hqM' : AEMeasurable q phys := hqM.mono_ac hPF
  have hWP : ∀ᵐ x ∂phys, x ∈ W :=
    hPF.ae_le (ae_restrict_mem hW.measurableSet)
  have hEq : physShift = phys.withDensity q := by
    change flat.withDensity (fun x => ENNReal.ofReal (rho x * (w x)^2)) = _
    have hfun : (fun x => ENNReal.ofReal (rho x * (w x)^2)) = r * q :=
      funext fun x => ENNReal.ofReal_mul (hrPos x).le
    rw [hfun]
    exact withDensity_mul₀ hrM hqM
  have hSP : physShift ≪ phys := hEq ▸ withDensity_absolutelyContinuous phys q
  have hPS : phys ≪ physShift := by
    rw [hEq]
    apply withDensity_absolutelyContinuous' hqM'
    filter_upwards [hWP] with x hx
    exact (ENNReal.ofReal_pos.mpr (pow_pos (hwPos x (hWS hx)) _)).ne'
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn (hSquare.continuousOn.mono hWU)
  let M := ENNReal.ofReal B
  have hBound : q ≤ᵐ[phys] (fun _ => M) := by
    filter_upwards [hWP] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self ((w x)^2)).trans (hB x (subset_closure hx))
  have hUpper : physShift ≤ M • phys := by
    rw [hEq]
    exact (withDensity_mono hBound).trans (withDensity_const M).le
  exact ⟨hr.contDiffOn.mul hSquare, fun x hx => mul_pos (hrPos x) (pow_pos (hwPos x hx) _),
    hEq,hSP,hPS,hSP.trans hPF,hFP.trans hPS,hqM',M,ENNReal.ofReal_ne_top,hUpper⟩

run_cmd recordBoundary "SAME_SHIFTED_DENSITY_AND_NULL_CLASSES"

private theorem support_weight_subset (a : X4 → ℝ) (f : X4 → Ad) :
    Function.support (fun x => a x • f x) ⊆ Function.support f := by
  intro x hx hZero
  exact hx (smul_eq_zero_of_right _ hZero)

private theorem supported_smooth_weight {U : Set X4} (hU : IsOpen U) {a : X4 → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) {f : X4 → Ad} (hf : ContDiff ℝ ∞ f)
    (hSupp : tsupport f ⊆ U) : ContDiff ℝ ∞ fun x => a x • f x := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((ha.smul hf.contDiffOn) x hx).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Ad))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (fun hxF => hx (hSupp hxF))] with y hy
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private abbrev localOperator (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem local_operator_germ (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) {f g : X4 → Ad} {x : X4} (hfg : f =ᶠ[𝓝 x] g) :
    localOperator gram lower zero f x = localOperator gram lower zero g x := by
  have h₂ (j : Fin 4) : (fun y => fderiv ℝ f y (axis j)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (axis j)) := hfg.fderiv.fun_comp (fun L => L (axis j))
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun D : X4 →L[ℝ] Ad => (@Inv.inv Mat4 Matrix.inv (gram x) i j) • D (axis i))
      (h₂ j).fderiv_eq
  unfold localOperator
  rw [hPrincipal, hfg.fderiv_eq, hfg.eq_of_nhds]

private theorem weighted_pairing (μ : Measure X4) (a : X4 → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hm : AEMeasurable (fun x => ENNReal.ofReal (a x)) μ)
    (v g h : X4 → Ad) (hLocal : h =ᵐ[μ] fun x => a x • g x)
    (hInt : Integrable (fun x => inner ℝ (v x) (h x)) μ) :
    let m := μ.withDensity (fun x => ENNReal.ofReal (a x))
    Integrable (fun x => inner ℝ (v x) (g x)) m ∧
    (∫ x, inner ℝ (v x) (g x) ∂m) = ∫ x, inner ℝ (v x) (h x) ∂μ := by
  intro m
  have hfinite : ∀ᵐ x ∂μ, ENNReal.ofReal (a x) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hPair : (fun x => (ENNReal.ofReal (a x)).toReal • inner ℝ (v x) (g x)) =ᵐ[μ]
      (fun x => inner ℝ (v x) (h x)) := by
    filter_upwards [hLocal] with x hx
    rw [hx, ENNReal.toReal_ofReal (ha x), real_inner_smul_right]
    rfl
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hm hfinite).2 (hInt.congr hPair.symm),
    (integral_withDensity_eq_integral_toReal_smul₀ hm hfinite _).trans (integral_congr_ae hPair)⟩

run_cmd recordBoundary "COMPACT_TEST_GERM_AND_EXACT_DENSITY_PAIRING"
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_two_full_axis_representatives_solve_the_primal_test_equation_in_the_exact_weight_squared_density :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk),
  0 < ν →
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
  let ad0 := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let V := Model 4;
  let ad := ASDAdjoint.AdjointModel;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let End := ad →L[ℝ] ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
  let Nnative := fun (T : ASDAdjoint.CovariantTensor S.bundle 0) (p : P) =>
    ((S.weight p)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun q => S.weight q • T q) p 0;
  ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
    (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
    let IsActual := fun (h : Gamma) (j : ℤ) =>
      (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
      (∀ a : ad, h.val.2 a = C.isotropy j a);
    (∀ h : Gamma, ∃ j : ℤ, IsActual h j) → (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
    (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → End) (zero : V → End),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Pcover := fun (theta : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ theta y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ theta x (d i))) + zero x (theta x);
      (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (theta : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ theta U →
        (∀ z : Z, theta z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : Z, Pcover theta z.val = C.fiberIsometry z (Nnative T (pc z))) →
      let act := fun (h : Gamma) (theta : V → ad) x => h.val.2 (theta (h.val.1.symm x));
      (∀ (f : V → ad), ContDiff ℝ ∞ f →
        ContDiffOn ℝ ∞ (Pcover f) U ∧ tsupport (Pcover f) ⊆ tsupport f ∧
        ∀ (h : Gamma) x, x ∈ U → Pcover (act h f) x = act h (Pcover f) x) ∧
      let E := S.bundle;
      let J := S.adjoint;
      let g := S.metricData.metric;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let Dref := S.nativeAdjoint;
      let φ := S.weight;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let Jet := ASDDomains.JetSpace μ 0 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let coef := fun (T : Tensor) (p : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g p ASDDomains.coefficientBasis (T p);
      ∀ (a : P), let ec := originalComplementAdaptedChart G C.chart a;
      ∀ (W : Set V), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) W W) →
        (∀ z : Z, z.val ∈ closure W → pc z ∈ ec.target) →
      let rho := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
      let flat := (volume : Measure V).restrict W;
      let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x));
      let mZ := (((volume : Measure V).comap (Subtype.val : Z → V)).withDensity
        (fun z => ENNReal.ofReal (rho z.val))).restrict (Subtype.val ⁻¹' W);
      let Test := fun (f : V → ad) => ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W;
      ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
        (∀ z : Z, w z.val = φ (pc z)) →
        (∀ (h : Gamma) x, x ∈ U → w (h.val.1 x) = w x) →
      let Qstar := fun (v : V → ad) (x : V) =>
        (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
      let Δref := scalarNativeDeltaCore E J g Aref Dref;
      let adjTest := fun (v : Tensor) (p : P) =>
        φ p • Δref (fun q => (φ q)⁻¹ • v q) p;
      let rhoShift := fun x : V => rho x * (w x)^2;
      let physShift := flat.withDensity (fun x => ENNReal.ofReal (rhoShift x));
      ContDiffOn ℝ ∞ rhoShift U ∧ (∀ x ∈ U, 0 < rhoShift x) ∧
      physShift = phys.withDensity (fun x => ENNReal.ofReal ((w x)^2)) ∧
      physShift ≪ phys ∧ phys ≪ physShift ∧ physShift ≪ flat ∧ flat ≪ physShift ∧
      ∃ M : ENNReal, M ≠ ⊤ ∧ physShift ≤ M • phys ∧
      ∀ (Y : Submodule ℝ Jet), (Y : Set Jet) = Native →
      ∀ (readY : Y → Tensor) (v₀ f₀ : Y),
        ((fun p : P => coef (readY v₀) p) =ᵐ[μ] fun p => φ p • v₀.val.ofLp 0 p) →
        ((fun p : P => coef (readY f₀) p) =ᵐ[μ] fun p => φ p • f₀.val.ofLp 0 p) →
      let v := fun p : P => (φ p)⁻¹ • readY v₀ p;
      let f := fun p : P => (φ p)⁻¹ • readY f₀ p;
      (∀ a : Core,
        (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧
          ∀ p : P, p.val ∉ Kc → a.val.val p = 0) →
        let ξ : Tensor := fun p : P => (φ p)^2 • a.val.val p;
        MemLp (coef ξ) 2 μ ∧ MemLp (coef (adjTest ξ)) 2 μ ∧
        (∫ p : P, inner ℝ (coef v p) (coef (adjTest ξ) p) ∂μ) =
          ∫ p : P, inner ℝ (coef f p) (coef ξ p) ∂μ) →
      ∃ vG fG : Lp ad 2 phys,
        ((fun z : Z => vG z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (v (pc z) 0)) ∧
        ((fun z : Z => fG z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (f (pc z) 0)) ∧
        MemLp (fun x : V => vG x) 2 flat ∧ MemLp (fun x : V => fG x) 2 flat ∧
        (∀ h : Gamma, act h (fun x : V => vG x) =ᵐ[phys] (fun x : V => vG x) ∧
                      act h (fun x : V => fG x) =ᵐ[phys] (fun x : V => fG x)) ∧
        (∀ ξ : V → ad, Test ξ →
          ContinuousOn (Qstar ξ) W ∧ tsupport (Qstar ξ) ⊆ tsupport ξ ∧
          Integrable (fun x : V => inner ℝ (vG x) (Qstar ξ x)) phys ∧
          Integrable (fun x : V => inner ℝ (fG x) (ξ x)) phys ∧
          (∫ x : V, inner ℝ (vG x) (Qstar ξ x) ∂phys) =
            ∫ x : V, inner ℝ (fG x) (ξ x) ∂phys) ∧
        ∃ vShift fShift : Lp ad 2 physShift,
          (fun x : V => vShift x) =ᵐ[physShift] (fun x => vG x) ∧
          (fun x : V => fShift x) =ᵐ[physShift] (fun x => fG x) ∧
          ∀ ξ : V → ad, Test ξ →
            Integrable (fun x : V => inner ℝ (vShift x) (Pcover ξ x)) physShift ∧
            Integrable (fun x : V => inner ℝ (fShift x) (ξ x)) physShift ∧
            (∫ x : V, inner ℝ (vShift x) (Pcover ξ x) ∂physShift) =
              ∫ x : V, inner ℝ (fShift x) (ξ x) ∂physShift := by
  classical
  intro K disk ν omega S hGeom s hν G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro ad0 Adj Tan AdjMap TanMap hAdj hTan hφ hφPos C U V ad Mat End d Z pc Nnative
    Gamma iGamma hGammaU IsActual hFromDeck hToDeck hFree gram lower zero hGram hGramPos
    hLower hZero Pcover hOperator act
  letI : Fintype Gamma := iGamma
  have hB :=
    OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover.the_two_native_values_satisfy_the_same_inhomogeneous_reference_weak_equation_on_the_full_axis
      S hGeom s hAdj hTan hφ hφPos Gamma hGammaU hFromDeck hToDeck hFree
      gram lower zero hGram hGramPos hLower hZero hOperator
  refine ⟨hB.1,?_⟩
  intro E J g μ Aref Dref φ Tensor Core Jet Native coef
    basePoint ec W hW hWcompact hWU hMaps hTarget rho flat phys mZ Test
    w hw hwPos hwRead hwDeck Qstar Δref adjTest rhoShift physShift
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hWsub : W ⊆ U := subset_closure.trans hWU
  obtain ⟨hr,hrPos,_,_⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨hSmooth,hPos,hShift,hSP,hPS,hSF,hFS,hq, M,hM,hUpper⟩ :=
    shifted_measure U W hW hWcompact hWU hr hrPos hw hwPos
  refine ⟨hSmooth,hPos,hShift,hSP,hPS,hSF,hFS,M,hM,hUpper,?_⟩
  intro Y hY readY v₀ f₀ hv₀ hf₀ v f hGreen
  obtain ⟨vG,fG,hvG,hfG,hvFlat,hfFlat,hDeck,hOld⟩ :=
    hB.2 basePoint W hW hWcompact hWU hMaps hTarget w hw hwPos hwRead hwDeck
      Y hY readY v₀ f₀ hv₀ hf₀ hGreen
  refine ⟨vG,fG,hvG,hfG,hvFlat,hfFlat,hDeck,hOld,?_⟩
  have hvS : MemLp (fun x : V => vG x) 2 physShift :=
    ((Lp.memLp (show Lp ad 2 phys from vG)).smul_measure hM).mono_measure hUpper
  have hfS : MemLp (fun x : V => fG x) 2 physShift :=
    ((Lp.memLp (show Lp ad 2 phys from fG)).smul_measure hM).mono_measure hUpper
  let vShift := hvS.toLp (fun x => vG x)
  let fShift := hfS.toLp (fun x => fG x)
  have hvRead : (fun x : V => vShift x) =ᵐ[physShift] (fun x => vG x) := hvS.coeFn_toLp
  have hfRead : (fun x : V => fShift x) =ᵐ[physShift] (fun x => fG x) := hfS.coeFn_toLp
  refine ⟨vShift,fShift,hvRead,hfRead,?_⟩
  intro ξ hξ
  let ξw : V → ad := fun x => (w x)^2 • ξ x
  have hSupp : Function.support ξw ⊆ Function.support ξ := support_weight_subset _ _
  have hTSupp : tsupport ξw ⊆ tsupport ξ := closure_mono hSupp
  have hTest : Test ξw :=
    ⟨supported_smooth_weight hU (hw.pow 2) hξ.1 (hξ.2.2.trans hWsub),
      hξ.2.1.mono hSupp, hTSupp.trans hξ.2.2⟩
  obtain ⟨_,_,hIv,hIf,hEq⟩ := hOld ξw hTest
  have hWP : ∀ᵐ x ∂phys, x ∈ W :=
    (withDensity_absolutelyContinuous flat (fun x => ENNReal.ofReal (rho x))).ae_le
      (ae_restrict_mem hW.measurableSet)
  have hMove : Qstar ξw =ᵐ[phys] (fun x => (w x)^2 • Pcover ξ x) := by
    filter_upwards [hWP] with x hx
    have hCancel : (fun y => ((w y)⁻¹)^2 • ξw y) =ᶠ[𝓝 x] ξ := by
      filter_upwards [hU.mem_nhds (hWsub hx)] with y hy
      change ((w y)⁻¹)^2 • ((w y)^2 • ξ y) = ξ y
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (hwPos y hy).ne', one_pow, one_smul]
    exact congrArg (fun q : ad => (w x)^2 • q) (local_operator_germ gram lower zero hCancel)
  obtain ⟨hvInt,hvI⟩ := weighted_pairing phys (fun x => (w x)^2) (fun x => sq_nonneg (w x))
    hq (fun x => vG x) (Pcover ξ) (Qstar ξw) hMove hIv
  obtain ⟨hfInt,hfI⟩ := weighted_pairing phys (fun x => (w x)^2) (fun x => sq_nonneg (w x))
    hq (fun x => fG x) ξ ξw (EventuallyEq.rfl) hIf
  rw [← hShift] at hvInt hvI hfInt hfI
  have hvPair : (fun x => inner ℝ (vShift x) (Pcover ξ x)) =ᵐ[physShift]
      (fun x => inner ℝ (vG x) (Pcover ξ x)) :=
    hvRead.mono fun x hx => congrArg (fun q : ad => inner ℝ q (Pcover ξ x)) hx
  have hfPair : (fun x => inner ℝ (fShift x) (ξ x)) =ᵐ[physShift]
      (fun x => inner ℝ (fG x) (ξ x)) :=
    hfRead.mono fun x hx => congrArg (fun q : ad => inner ℝ q (ξ x)) hx
  refine ⟨hvInt.congr hvPair.symm, hfInt.congr hfPair.symm,?_⟩
  exact (integral_congr_ae hvPair).trans (hvI.trans (hEq.trans
    (hfI.symm.trans (integral_congr_ae hfPair.symm))))

run_cmd recordBoundary "SAME_NATIVE_TWO_VALUES_AND_PRIMAL_GREEN_IDENTITY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisReciprocalEquationUsesItsSamePrimalTestWithTheShiftedDensity
