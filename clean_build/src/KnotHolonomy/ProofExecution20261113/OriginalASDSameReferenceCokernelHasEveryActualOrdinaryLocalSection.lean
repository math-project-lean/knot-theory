import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelEntersItsActualOrdinaryEllipticChart
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualOrdinaryLocalSection

universe u


open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
open _root_.Topology
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1402:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1d05fab40cf6_B1402_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  ∀ (Y : Submodule ℝ (Jet 0)), (Y : Set (Jet 0)) = Native 0 →
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Z := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) 0 0;
  let coef := fun (T : Tensor) (p : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g p ASDDomains.coefficientBasis (T p) : Z);
  let φ := S.weight;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  let Δref := scalarNativeDeltaCore E J g Aref Dref;
  let Nnative := fun (T : Tensor) (p : P) => (φ p)⁻¹ •
    Δref (fun q => φ q • T q) p 0;
  ∀ (readY : Y → Tensor) (y : Y),
    (fun p : P => coef (readY y) p) =ᵐ[μ] (fun p => φ p • zeroY y p) →
    let u₀ := fun p : P => (φ p)⁻¹ • readY y p;
    let v₀ := fun p : P => ((φ p)^2)⁻¹ • readY y p;
    (∀ a : Core 2,
      Integrable (fun p : P => inner ℝ (u₀ p 0) (Nnative a.val.val p)) μ ∧
      (∫ p : P, inner ℝ (u₀ p 0) (Nnative a.val.val p) ∂μ) = 0) →
    let sec := fun (T : Tensor) (q : P) =>
      (⟨q,T q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E));
    ∀ q : P, ∃ (U : Set P) (vU : Tensor), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (sec vU) U ∧
      (∀ᵐ p : P ∂(μ.restrict U), vU p 0 = v₀ p 0)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev E4 := Model 4
private abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i 1

private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (dir i)

private abbrev primal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) (x : E4) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4,
      (@Inv.inv Matrix4 Matrix.inv (g x)) i j • D i (D j f) x) +
    (∑ i : Fin 4, b i x (D i f x)) + c x (f x)

private theorem primal_zero_off_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    {f : E4 → F} {x : E4} (hx : x ∉ tsupport f) : primal g b c f x = 0 := by
  have hZero (y : E4) (hy : y ∉ tsupport f) : f =ᶠ[𝓝 y] (fun _ => (0 : F)) :=
    Filter.mem_of_superset ((isClosed_tsupport f).isOpen_compl.mem_nhds hy)
      (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have hD (i : Fin 4) (y : E4) (hy : y ∉ tsupport f) : D i f y = 0 := by
    change fderiv ℝ f y (dir i) = 0
    rw [(hZero y hy).fderiv_eq]
    simp
  have hDD (i j : Fin 4) : D i (D j f) x = 0 := by
    have he : D j f =ᶠ[𝓝 x] (fun _ => (0 : F)) :=
      Filter.mem_of_superset ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
        (fun y hy => hD j y hy)
    change fderiv ℝ (D j f) x (dir i) = 0
    rw [he.fderiv_eq]
    simp
  simp [primal, hD _ _ hx, hDD, image_eq_zero_of_notMem_tsupport hx]

private abbrev weightedOn (vol : Measure E4) (N : Set E4) (ρ : E4 → ℝ) :=
  (vol.restrict N).withDensity (fun x => ENNReal.ofReal (ρ x))

private theorem restrict_weightedOn (vol : Measure E4) (ρ : E4 → ℝ) {U B : Set E4}
    (hB : MeasurableSet B) (hBU : B ⊆ U) :
    (weightedOn vol U ρ).restrict B = weightedOn vol B ρ := by
  rw [weightedOn, weightedOn, restrict_withDensity hB, Measure.restrict_restrict_of_subset hBU]

private abbrev Coeff := Fin ASDDomains.coefficientDimension
private abbrev RankZeroIndex := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0
private abbrev Ad := ASDAdjoint.AdjointModel

private def rankZeroIndex : Coeff ≃ RankZeroIndex where
  toFun i := (Fin.elim0,i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,i⟩
    apply Prod.ext
    · funext t
      exact Fin.elim0 t
    · rfl

private def rankZeroCoordinate :
    EuclideanSpace ℝ Coeff ≃ₗᵢ[ℝ] EuclideanSpace ℝ RankZeroIndex :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex

private def localColor : EuclideanSpace ℝ RankZeroIndex ≃ₗᵢ[ℝ] Ad :=
  rankZeroCoordinate.symm.trans (stdOrthonormalBasis ℝ Ad).repr.symm

private theorem localColor_inv_coord (v : Ad) (i : RankZeroIndex) :
    localColor.symm v i = inner ℝ v ((stdOrthonormalBasis ℝ Ad) i.2) := by
  change (stdOrthonormalBasis ℝ Ad).repr v i.2 = _
  rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]

private theorem reciprocal_density_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ρ φ : ℝ) (hρ : 0 < ρ) (hφ : 0 < φ) (x : F) :
    (ρ * φ)⁻¹ • (ρ • x) = φ⁻¹ • x := by
  rw [smul_smul]
  congr 1
  field_simp [hρ.ne', hφ.ne']

run_cmd recordBoundary "LOCALITY_AND_ACTUAL_RANK_ZERO_COLOR"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_measured_reference_cokernel_yields_an_original_smooth_section_near_every_regular_point : literalOriginalJudgment.{u} := by
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ p : P, NormedAddCommGroup (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.normedFiber S.bundle p
  letI : ∀ p : P, InnerProductSpace ℂ (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle p
  letI : ∀ p : P, NormedSpace ℝ (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle p
  letI : ∀ p : P, IsScalarTower ℝ ℂ (S.bundle.Fiber p) :=
    fun p => ASDSectors.FramedSU2Bundle.scalarTower S.bundle p
  letI : ∀ p : P, FiniteDimensional ℂ (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberFiniteDimensional S.bundle p
  letI : ∀ p : P, CompleteSpace (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberCompleteSpace S.bundle p
  letI : ∀ p : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  letI : ∀ p : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  letI : ∀ p : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref ad hGeom hRegular Adj Tan AdjMap TanMap adjPreferred tanFixed
    hAdj hTan μ Core Native Jet coreJet Y hY Tensor Z coef φ zeroY Δref Nnative readY y hReadY
    u0 v0 hGreen sec a
  obtain ⟨_,hWeightS,hWeightP,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hφ (p : P) : 0 < φ p := (hWeightP p).1
  have hCFC : coef u0 =ᵐ[μ] (fun p => zeroY y p) := by
    filter_upwards [hReadY] with p hp
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
      ad g p ASDDomains.coefficientBasis ((φ p)⁻¹ • readY y p) = zeroY y p
    rw [map_smul]
    change (φ p)⁻¹ • coef (readY y) p = _
    rw [hp, smul_smul, inv_mul_cancel₀ (hφ p).ne', one_smul]
  have hu0 : MemLp (coef u0) 2 μ := (memLp_congr_ae hCFC).2 (Lp.memLp (zeroY y))
  run_tac liftM (recordBoundary "SAME_RECIPROCAL_COEFFICIENT_AND_PHYSICAL_WEIGHT")
  obtain ⟨L,R,Uhat,hUhat,hU0,hCompact,hInside,hDensityS,hDensityP,hLocalWeightS,hLocalWeightP,
    hNativeMap,gram,lower,zero,hGramS,hGramP,hGram0,hLower,hZero,hNativeOp,uG,hRead,hWeak⟩ :=
    OriginalASDReferenceCokernelEntersItsActualOrdinaryEllipticChart.the_same_actual_reference_cokernel_has_a_measured_weak_equation_at_each_ordinary_point
      S hGeom hWeightS hφ hAdj hTan u0 hu0 hGreen a
  run_tac liftM (recordBoundary "SAME_PUBLISHED_ORDINARY_CHART_AND_RECIPROCAL_EQUATION")
  let c := extChartAt (𝓡 4) a
  let Uchart := AdjointTensorChartReadout.chartDomain E J a
  let bF := stdOrthonormalBasis ℝ ad
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
  let r := Fintype.card RankZeroIndex
  let A := EuclideanSpace ℝ (Fin r)
  let vol := (volume : Measure V)
  let coord := fun x : V => c a + L x
  let back := fun z : V => L.symm (z - c a)
  let cp := fun x : V => c.symm (coord x)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x)
  let phat := fun x : V => φ (cp x)
  let phys := weightedOn vol Uhat ρ
  let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi}
  let Pcover := primal gram lower zero
  have hSmallBox : Uhat ⊆ box := fun _ hx => (hInside (subset_closure hx)).2
  have hOrdinary : MapsTo coord Uhat Uchart := fun _ hx => (hInside (subset_closure hx)).1
  have hUTarget : Uchart ⊆ c.target := fun _ hz => hz.1
  have hCoordS : ContDiff ℝ ∞ coord := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hBackS : ContDiff ℝ ∞ back :=
    L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hBack (x : V) : back (coord x) = x := by
    dsimp [back,coord]
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hCoord (z : V) : coord (back z) = z := by
    dsimp [back,coord]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  let coordH : V ≃ₜ V :=
    { toEquiv := ⟨coord,back,hBack,hCoord⟩
      continuous_toFun := hCoordS.continuous
      continuous_invFun := hBackS.continuous }
  obtain ⟨outerMax,hMax,hMaxU,allOuter⟩ :=
    OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet.the_same_measured_reciprocal_equation_supplies_all_weak_orders_on_one_physical_ball
      r Uhat (0 : V) hUhat hU0 hSmallBox gram lower zero ρ
        hGramS hGramP hGram0 hLower hZero hDensityS hDensityP
  run_tac liftM (recordBoundary "B1386_SAME_ACTUAL_CENTERED_RADIUS")
  let radius := outerMax / 2
  have hRadius : 0 < radius := half_pos hMax
  have hRadiusMax : radius < outerMax := half_lt_self hMax
  let outer := Metric.ball (0 : V) radius
  let innerBall := Metric.ball (0 : V) (radius / 2)
  have hOuter : outer ⊆ Uhat :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hRadiusMax.le)).trans hMaxU
  have hInnerOuter : innerBall ⊆ outer := Metric.ball_subset_ball (half_lt_self hRadius).le
  have hInner : innerBall ⊆ Uhat := hInnerOuter.trans hOuter
  let physOuter := weightedOn vol outer ρ
  let flatInner := vol.restrict innerBall
  have hOuterMeasure : phys.restrict outer = physOuter :=
    restrict_weightedOn vol ρ Metric.isOpen_ball.measurableSet hOuter
  have huOuter : MemLp (fun x : V => uG x) 2 physOuter := by
    rw [← hOuterMeasure]
    exact (Lp.memLp uG).restrict _
  let uOuter := huOuter.toLp (fun x : V => uG x)
  have huOuterEq : (fun x : V => uOuter x) =ᵐ[physOuter] fun x => uG x := huOuter.coeFn_toLp
  have hOuterWeak (f : V → A)
      (hf : ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ outer) :
      (∫ x : V, inner ℝ (uOuter x) (Pcover f x) ∂physOuter) = 0 := by
    have hAgree : (fun x : V => inner ℝ (uOuter x) (Pcover f x)) =ᵐ[physOuter]
        fun x => inner ℝ (uG x) (Pcover f x) :=
      huOuterEq.mono (fun x hx => congrArg (fun a : A => inner ℝ a (Pcover f x)) hx)
    have hRest : (∫ x : V, inner ℝ (uG x) (Pcover f x) ∂physOuter) = 0 := by
      rw [← hOuterMeasure]
      have hVanish (x : V) (hx : x ∉ outer) : inner ℝ (uG x) (Pcover f x) = 0 := by
        have he : Pcover f x = 0 :=
          primal_zero_off_support gram lower zero (fun h => hx (hf.2.2 h))
        rw [he, inner_zero_right]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hVanish).trans
        (hWeak f hf.1 hf.2.1 (hf.2.2.trans hOuter)).2
    exact (integral_congr_ae hAgree).trans hRest
  obtain ⟨W,hW,_,hJets⟩ := allOuter radius hRadius hRadiusMax uOuter hOuterWeak
  run_tac liftM (recordBoundary "B1386_SAME_WEIGHTED_RESTRICTION_AND_ALL_WEAK_JETS")
  let Rphys : A ≃ₗᵢ[ℝ] ad := R.symm.trans localColor
  obtain ⟨s,hsS,hsRead,_,_⟩ :=
    OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative.the_actual_weak_density_and_native_weight_recover_the_unique_smooth_physical_local_value
      r Rphys innerBall Metric.isOpen_ball W hJets ρ phat
        (hDensityS.mono hInner) (fun x hx => hDensityP x (hInner hx))
        (hLocalWeightS.mono hInner) (fun x hx => hLocalWeightP x (hInner hx))
  run_tac liftM (recordBoundary "SAME_DENSITY_ALL_WEAK_JETS_AND_SMOOTH_RECIPROCAL_COLOR")
  let χ : ContDiffBump (0 : V) := ⟨radius / 4,radius * 3 / 8,by positivity,by linarith⟩
  let small := Metric.ball (0 : V) (radius / 4)
  let thick := Metric.closedBall (0 : V) χ.rOut
  have hThick : thick ⊆ innerBall := Metric.closedBall_subset_ball (by dsimp [thick,χ]; linarith)
  have hSmallThick : small ⊆ thick :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by dsimp [χ]; linarith))
  have hSmallInner : small ⊆ innerBall := hSmallThick.trans hThick
  have hSmallOuter : small ⊆ outer := hSmallInner.trans hInnerOuter
  have hSmallHat : small ⊆ Uhat := hSmallInner.trans hInner
  have hχSupp : tsupport (χ : V → ℝ) = thick := χ.tsupport_eq
  let cut : V → ad := fun x => χ x • s x
  have hCut : ContDiff ℝ ∞ cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ innerBall
    · exact χ.contDiff.contDiffAt.smul (hsS.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have hNot : x ∉ tsupport (χ : V → ℝ) := fun h => hx (hThick (hχSupp ▸ h))
      apply (contDiffAt_const (c := (0 : ad))).congr_of_eventuallyEq
      filter_upwards [((isClosed_tsupport (χ : V → ℝ)).isOpen_compl.mem_nhds hNot)] with z hz
      simp [cut, image_eq_zero_of_notMem_tsupport hz]
  have hPlateau (x : V) (hx : x ∈ small) : χ x = 1 :=
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  let test := fun z : V => localColor.symm (cut (back z))
  have hTest : ContDiff ℝ ∞ test :=
    localColor.symm.toContinuousLinearMap.contDiff.comp (hCut.comp hBackS)
  let Q := coord '' thick
  have hQC : IsCompact Q := (isCompact_closedBall _ _).image hCoordS.continuous
  have hQU : Q ⊆ Uchart := by
    rintro z ⟨x,hx,rfl⟩
    exact hOrdinary (hInner (hThick hx))
  have hTestSupp : tsupport test ⊆ Q := by
    apply hQC.isClosed.closure_subset_iff.mpr
    intro z hz
    by_contra h
    have hOut : back z ∉ tsupport (χ : V → ℝ) := fun hw => h ⟨back z,hχSupp ▸ hw,hCoord z⟩
    exact (mem_support.mp hz) (by simp [test,cut,image_eq_zero_of_notMem_tsupport hOut])
  obtain ⟨T,_,_,hLocalRead,_,_,_⟩ :=
    OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
      S hGeom a Q hQC hQU test hTest hTestSupp
  run_tac liftM (recordBoundary "B1233_SAME_NATIVE_TENSOR_AND_CHART_READ")
  let tr := trivializationAt ad Adj a
  have hFrameRead (F : Tensor) (z : V) :
      localColor (read0 F z) = tr.continuousLinearMapAt ℝ (c.symm z) (F (c.symm z) 0) := by
    apply localColor.symm.injective
    rw [localColor.symm_apply_apply]
    apply PiLp.ext
    intro i
    have hValue := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a bF
    have he := congrArg (fun f : Tensor → V → EuclideanSpace ℝ RankZeroIndex => f F z i) hValue
    have hArg : (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j)) = 0 :=
      Subsingleton.elim _ _
    change read0 F z i = inner ℝ
      (tr.continuousLinearMapAt ℝ (c.symm z)
        (F (c.symm z) (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j))))
      (bF i.2) at he
    rw [hArg] at he
    exact he.trans (localColor_inv_coord _ _).symm
  let U := c.source ∩ c ⁻¹' (coord '' small)
  let oldU := c.source ∩ c ⁻¹' (coord '' Uhat)
  have hUopen : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) (coordH.isOpenMap _ Metric.isOpen_ball)
  have hSource : a ∈ c.source := mem_extChartAt_source a
  have hZeroSmall : (0 : V) ∈ small := Metric.mem_ball_self (by positivity)
  have haU : a ∈ U := ⟨hSource,⟨0,hZeroSmall,by simp [coord]⟩⟩
  have hUold : U ⊆ oldU := fun _ h => ⟨h.1, Set.image_mono hSmallHat h.2⟩
  have hUp (p : P) (hp : p ∈ U) : c p ∈ Uchart := by
    obtain ⟨x,hx,hcp⟩ := hp.2
    rw [← hcp]
    exact hOrdinary (hSmallHat hx)
  have hBase (p : P) (hp : p ∈ U) : p ∈ tr.baseSet := by
    have hall : c.symm (c p) ∈ tr.baseSet := (hUp p hp).2
    rwa [c.left_inv hp.1] at hall
  have hSec : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (sec T) U := by
    intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply (Bundle.Trivialization.contMDiffAt_section_iff (IB := 𝓡 4) (n := ∞) tr (hBase p hp)).2
    have hs0 : ContMDiffAt (𝓡 4) 𝓘(ℝ,ad) ∞ (localColor ∘ test ∘ c) p :=
      localColor.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt.comp p
        (hTest.contDiffAt.contMDiffAt.comp p
          (contMDiffAt_extChartAt' (I := 𝓡 4) (by simpa only [c, extChartAt_source] using hp.1)))
    apply hs0.congr_of_eventuallyEq
    filter_upwards [hUopen.mem_nhds hp] with w hw
    have hReadAt := hFrameRead T (c w)
    rw [c.left_inv hw.1] at hReadAt
    have he : read0 T (c w) = test (c w) := hLocalRead (hUp w hw)
    change (tr ⟨w,T w 0⟩).2 = localColor (test (c w))
    exact ((tr.continuousLinearMapAt_apply_of_mem ℝ (hBase w hw) (T w 0)).symm.trans hReadAt.symm).trans
      (congrArg localColor he)
  run_tac liftM (recordBoundary "SAME_ORIGINAL_BUNDLE_RESTORATION_AND_SMOOTH_SECTION")
  let physSmall := phys.restrict small
  have hSmallMeasure : physSmall = weightedOn vol small ρ :=
    restrict_weightedOn vol ρ Metric.isOpen_ball.measurableSet hSmallHat
  have hSmallMeasure' : physOuter.restrict small = physSmall :=
    (restrict_weightedOn vol ρ Metric.isOpen_ball.measurableSet hSmallOuter).trans hSmallMeasure.symm
  have hSmallFlat : physSmall ≪ flatInner := by
    rw [hSmallMeasure]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hSmallInner le_rfl))
  have hSmallAE : ∀ᵐ x ∂physSmall, x ∈ small := by
    rw [hSmallMeasure]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  have hWsmall : (fun x : V => W x) =ᵐ[physSmall] fun x => ρ x • uOuter x :=
    hSmallFlat.ae_eq hW
  have hsSmall : s =ᵐ[physSmall] (fun x => (ρ x * phat x)⁻¹ • Rphys (W x)) :=
    hSmallFlat.ae_eq hsRead
  have huSmall : (fun x : V => uOuter x) =ᵐ[physSmall] fun x => uG x :=
    hSmallMeasure' ▸ ae_restrict_of_ae huOuterEq
  have hReadSmall : (fun x : V => uG x) =ᵐ[physSmall] (fun x => R (read0 u0 (coord x))) :=
    ae_restrict_of_ae hRead
  have hPair : ∀ᵐ x ∂physSmall, T (cp x) 0 = v0 (cp x) 0 := by
    filter_upwards [hSmallAE,hWsmall,hsSmall,huSmall,hReadSmall] with x hx hw hsm hu hr
    have hxH := hSmallHat hx
    have hz := hOrdinary hxH
    have hb : cp x ∈ tr.baseSet := hz.2
    let color := tr.continuousLinearMapAt ℝ (cp x)
    have hColorInj : Function.Injective color := by
      rw [show color = tr.continuousLinearMapAt ℝ (cp x) from rfl,
        ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' tr hb]
      exact (tr.continuousLinearEquivAt ℝ (cp x) hb).injective
    apply hColorInj
    have hT : color (T (cp x) 0) = s x := by
      have he : read0 T (coord x) = test (coord x) := hLocalRead hz
      have hf := hFrameRead T (coord x)
      rw [he] at hf
      calc
        color (T (cp x) 0) = localColor (test (coord x)) := hf.symm
        _ = s x := by simp [test, cut, hBack x, hPlateau x hx]
    have hScalar : v0 (cp x) 0 = (phat x)⁻¹ • u0 (cp x) 0 := by
      change ((φ (cp x)) ^ 2)⁻¹ • readY y (cp x) 0 =
        (φ (cp x))⁻¹ • ((φ (cp x))⁻¹ • readY y (cp x) 0)
      rw [smul_smul, ← inv_pow, pow_two]
    calc
      color (T (cp x) 0) = s x := hT
      _ = (ρ x * phat x)⁻¹ • Rphys (W x) := hsm
      _ = (ρ x * phat x)⁻¹ • (ρ x • Rphys (uOuter x)) := by rw [hw, map_smul]
      _ = (phat x)⁻¹ • Rphys (uOuter x) :=
        reciprocal_density_smul _ _ (hDensityP x hxH) (hLocalWeightP x hxH) _
      _ = (phat x)⁻¹ • localColor (read0 u0 (coord x)) := by
        rw [hu,hr]
        change (phat x)⁻¹ • localColor (R.symm (R (read0 u0 (coord x)))) = _
        rw [R.symm_apply_apply]
      _ = color (v0 (cp x) 0) := by rw [hScalar, map_smul, hFrameRead]
  run_tac liftM (recordBoundary "SAME_ROUGH_PHYSICAL_FIBER_ON_THE_NORMALIZED_BALL")
  have hPhysAE : ∀ᵐ x ∂phys, x ∈ Uhat :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hUhat.measurableSet)
  have hcpAM : AEMeasurable cp phys := by
    have hcS : ContinuousOn cp Uhat :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hCoordS.continuous.continuousOn
        (fun _ hx => hUTarget (hOrdinary hx))
    exact (hcS.aemeasurable hUhat.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hPre : cp ⁻¹' U =ᵐ[phys] small := by
    filter_upwards [hPhysAE] with x hx
    have hz := hUTarget (hOrdinary hx)
    have hs := c.map_target hz
    have hcx : c (cp x) = coord x := c.right_inv hz
    change (cp x ∈ U) = (x ∈ small)
    apply propext
    constructor
    · intro h
      have hh := h.2
      change c (cp x) ∈ coord '' small at hh
      rw [hcx] at hh
      obtain ⟨y,hy,he⟩ := hh
      have hyx : y = x := coordH.injective he
      exact hyx ▸ hy
    · intro h
      exact ⟨hs,⟨x,h,hcx.symm⟩⟩
  have hPhysical : Measure.map cp physSmall = μ.restrict U := by
    change Measure.map cp (phys.restrict small) = _
    rw [← Measure.restrict_congr_set hPre, ← Measure.restrict_map_of_aemeasurable hcpAM hUopen.measurableSet]
    change (Measure.map cp phys).restrict U = _
    rw [show Measure.map cp phys = μ.restrict oldU from hNativeMap,
      Measure.restrict_restrict_of_subset hUold]
  let bc := back ∘ c
  have hbcAM : AEMeasurable bc (μ.restrict U) :=
    (hBackS.continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := 𝓡 4) a).mono inter_subset_left)).aemeasurable hUopen.measurableSet
  have hMapBack : Measure.map bc (μ.restrict U) = physSmall := by
    have hbcAM' : AEMeasurable bc (Measure.map cp physSmall) := hPhysical.symm ▸ hbcAM
    rw [← hPhysical, AEMeasurable.map_map_of_aemeasurable hbcAM' (hcpAM.mono_measure Measure.restrict_le_self)]
    have hId : bc ∘ cp =ᵐ[physSmall] id := by
      filter_upwards [hSmallAE] with x hx
      have hz := hUTarget (hOrdinary (hSmallHat hx))
      have hh : c (cp x) = coord x := c.right_inv hz
      change back (c (cp x)) = x
      rw [hh, hBack]
    exact (Measure.map_congr hId).trans Measure.map_id
  have hPhysicalAE : ∀ᵐ p ∂μ.restrict U, T (cp (bc p)) 0 = v0 (cp (bc p)) 0 := by
    have hMeasured : ∀ᵐ x ∂Measure.map bc (μ.restrict U), T (cp x) 0 = v0 (cp x) 0 :=
      hMapBack.symm ▸ hPair
    exact ae_of_ae_map hbcAM hMeasured
  refine ⟨U,T,hUopen,haU,hSec,?_⟩
  filter_upwards [hPhysicalAE, ae_restrict_mem hUopen.measurableSet] with p hp hpu
  have hcpbc : cp (bc p) = p := by
    change c.symm (coord (back (c p))) = p
    rw [hCoord, c.left_inv hpu.1]
  exact Eq.mp (congrArg (fun q : P => T q 0 = v0 q 0) hcpbc) hp




run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_measured_reference_cokernel_yields_an_original_smooth_section_near_every_regular_point

end KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualOrdinaryLocalSection
