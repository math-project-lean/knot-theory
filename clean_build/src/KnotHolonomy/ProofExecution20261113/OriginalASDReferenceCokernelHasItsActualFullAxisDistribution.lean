import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDActualScalarCokernelHasItsReciprocalWeightAndCartanPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1362:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e1e2782be1f5_B1362_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d),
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
      ∀ (Y : Submodule ℝ Jet), (Y : Set Jet) = Native →
      ∀ (readY : Y → Tensor) (y : Y),
        (fun p : P => coef (readY y) p) =ᵐ[μ] (fun p => φ p • y.val.ofLp 0 p) →
      let u := fun p : P => (φ p)⁻¹ • readY y p;
      (∀ a : Core,
        Integrable (fun p : P => inner ℝ (u p 0) (Nnative a.val.val p)) μ ∧
        (∫ p : P, inner ℝ (u p 0) (Nnative a.val.val p) ∂μ) = 0) →
      ∃ uG : Lp ad 2 phys,
        (fun z : Z => uG z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z (u (pc z) 0)) ∧
        MemLp (fun x : V => uG x) 2 flat ∧
        (∀ h : Gamma, act h (fun x : V => uG x) =ᵐ[phys] (fun x : V => uG x)) ∧
        ∀ f : V → ad, Test f →
          Integrable (fun x : V => inner ℝ (uG x) (Pcover f x)) phys ∧
          (∫ x : V, inner ℝ (uG x) (Pcover f x) ∂phys) = 0


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

open scoped ENNReal

private abbrev RankZero :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

private def rankZeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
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
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] RankZero :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex

private theorem ae_eq_from_two_lp_limits {P Q Z A B H : Type*}
    [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace Z]
    [NormedAddCommGroup A] [NormedAddCommGroup B] [TopologicalSpace H] [T2Space H]
    {μ : Measure P} {ν : Measure Q} {ξ : Measure Z}
    {p : Z → P} {q : Z → Q} (hp : Measure.QuasiMeasurePreserving p ξ μ)
    (hq : Measure.QuasiMeasurePreserving q ξ ν)
    (E : A → H) (C : Z → B → H) (hE : Continuous E) (hC : ∀ z, Continuous (C z))
    {a : ℕ → Lp A 2 μ} {b : ℕ → Lp B 2 ν}
    {a₀ : Lp A 2 μ} {b₀ : Lp B 2 ν}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hSame : ∀ n : ℕ, (fun z => E (a n (p z))) =ᵐ[ξ] fun z => C z (b n (q z))) :
    (fun z => E (a₀ (p z))) =ᵐ[ξ] fun z => C z (b₀ (q z)) := by
  obtain ⟨r,hr,hb'⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  obtain ⟨s,hs,ha'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ha.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  have hbZ := hq.ae hb'
  have haZ := hp.ae ha'
  have hAll := ae_all_iff.mpr hSame
  filter_upwards [haZ,hbZ,hAll] with z hzA hzB hz
  have hLeft : Tendsto (fun i : ℕ => E (a (r (s i)) (p z))) atTop (𝓝 (E (a₀ (p z)))) :=
    (hE.tendsto _).comp hzA
  have hRight : Tendsto (fun i : ℕ => C z (b (r (s i)) (q z))) atTop (𝓝 (C z (b₀ (q z)))) :=
    ((hC z).tendsto _).comp (hzB.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hLeft (hRight.congr fun i => (hz (r (s i))).symm)


private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1
private abbrev Deck := (X4 ≃ₗᵢ[ℝ] X4) × (Ad ≃ₗᵢ[ℝ] Ad)

private abbrev action {Gamma : Subgroup Deck} (h : Gamma) (f : X4 → Ad) : X4 → Ad :=
  fun x => h.val.2 (f (h.val.1.symm x))

private abbrev average (Gamma : Subgroup Deck) [Fintype Gamma] (f : X4 → Ad) : X4 → Ad :=
  fun x => (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, action h f x

private theorem action_smooth {Gamma : Subgroup Deck} (h : Gamma)
    {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (action h f) :=
  h.val.2.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hf.comp h.val.1.symm.toLinearIsometry.toContinuousLinearMap.contDiff)

private theorem continuous_of_open_support {W : Set X4} (hW : IsOpen W) {f : X4 → Ad}
    (hf : ContinuousOn f W) (hSupp : tsupport f ⊆ W) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact (hf x hx).continuousAt (hW.mem_nhds hx)
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (fun hxF => hx (hSupp hxF))] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private def smoothFields : Submodule ℝ (X4 → Ad) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : X4 => (0 : Ad))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    exact hf.const_smul c

private theorem smooth_field (f : smoothFields) : ContDiff ℝ ∞ f.val := f.property

private def directionDerivative (i : Fin 4) : smoothFields →ₗ[ℝ] smoothFields where
  toFun f := ⟨fun x => fderiv ℝ (f : X4 → Ad) x (axis i), by
    change ContDiff ℝ ∞ (fun x => fderiv ℝ f.val x (axis i))
    exact ((smooth_field f).fderiv_right (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => f.val y + g.val y) x (axis i) =
      fderiv ℝ f.val x (axis i) + fderiv ℝ g.val x (axis i)
    exact congrArg (fun L : X4 →L[ℝ] Ad => L (axis i))
      (fderiv_fun_add ((smooth_field f).differentiable (by simp) x)
        ((smooth_field g).differentiable (by simp) x))
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => c • f.val y) x (axis i) = c • fderiv ℝ f.val x (axis i)
    exact congrArg (fun L : X4 →L[ℝ] Ad => L (axis i))
      (fderiv_fun_const_smul ((smooth_field f).differentiable (by simp) x) c)

private abbrev nativeOp (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem operator_scaled_sum {I : Type*} [Fintype I]
    (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd) (zero : X4 → EndAd)
    (v : I → X4 → Ad) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (c : ℝ) (x : X4) :
    nativeOp gram lower zero (fun y => c • ∑ h, v h y) x =
      c • ∑ h, nativeOp gram lower zero (v h) x := by
  let eval : smoothFields →ₗ[ℝ] Ad := (LinearMap.proj x).comp smoothFields.subtype
  let read : smoothFields →ₗ[ℝ] Ad :=
    -(∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x)) i j •
      (eval.comp ((directionDerivative i).comp (directionDerivative j)))) +
    (∑ i : Fin 4, (lower i x).toLinearMap.comp (eval.comp (directionDerivative i))) +
    (zero x).toLinearMap.comp eval
  have hEval (f : smoothFields) : read f = nativeOp gram lower zero f.val x := by
    simp only [read, eval, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    rfl
  let fields (h : I) : smoothFields := ⟨v h,hv h⟩
  have hBody : (c • ∑ h, fields h : smoothFields).val = fun y => c • ∑ h, v h y := by
    funext y
    simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply]
    rfl
  calc
    _ = read (c • ∑ h, fields h) := by rw [hEval,hBody]
    _ = c • ∑ h, read (fields h) := by rw [map_smul,map_sum]
    _ = _ := by simp only [hEval,fields]

run_cmd recordBoundary "EXACT_DECK_LIFTS_AND_FINITE_DIFFERENTIAL_LINEARITY"

private theorem inner_integrable_from_two_l2 (μ : Measure X4) {f g : X4 → Ad}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun x => norm_inner_le_norm (f x) (g x))

private theorem integral_deck_average {Gamma : Subgroup Deck} [Fintype Gamma]
    (μ : Measure X4) (hμ : ∀ h : Gamma,
      MeasurePreserving (h.val.1.symm : X4 → X4) μ μ)
    (f g : X4 → Ad) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hInv : ∀ h : Gamma, action h f =ᵐ[μ] f) :
    (∫ x, inner ℝ (f x) (average Gamma g x) ∂μ) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  let I : X4 → ℝ := fun x => inner ℝ (f x) (g x)
  let J (h : Gamma) : X4 → ℝ := fun x => inner ℝ (f x) (action h g x)
  have hI : Integrable I μ := inner_integrable_from_two_l2 μ hf hg
  have hJ (h : Gamma) : J h =ᵐ[μ] I ∘ h.val.1.symm := by
    filter_upwards [hInv h] with x hx
    change h.val.2 (f (h.val.1.symm x)) = f x at hx
    change inner ℝ (f x) (h.val.2 (g (h.val.1.symm x))) =
      inner ℝ (f (h.val.1.symm x)) (g (h.val.1.symm x))
    rw [← hx]
    exact h.val.2.inner_map_map _ _
  have hInt (h : Gamma) : Integrable (J h) μ :=
    ((hμ h).integrable_comp_of_integrable hI).congr (hJ h).symm
  have hSame (h : Gamma) : (∫ x, J h x ∂μ) = ∫ x, I x ∂μ := by
    calc
      _ = ∫ x, I (h.val.1.symm x) ∂μ := integral_congr_ae (hJ h)
      _ = _ := (hμ h).integral_comp h.val.1.symm.toHomeomorph.measurableEmbedding I
  have hPoint (x : X4) : inner ℝ (f x) (average Gamma g x) =
      (Fintype.card Gamma : ℝ)⁻¹ * ∑ h, J h x := by
    simp only [average,inner_smul_right,inner_sum,J]
  have hc : (Fintype.card Gamma : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp_rw [hPoint,integral_const_mul,integral_finsetSum _ (fun h _ => hInt h),hSame]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

run_cmd recordBoundary "EXACT_NORMALIZED_AVERAGE_PAIRING_REMOVAL"


private abbrev packZero (f : X4 → Ad) (x : X4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X4) Ad :=
  ContinuousMultilinearMap.uncurry0 ℝ X4 (f x)

private theorem pack_smooth {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (packZero f) := by
  let uncurry := ContinuousMultilinearMap.uncurry0 ℝ X4 (G' := Ad)
  have hUncurry : IsBoundedLinearMap ℝ uncurry := by
    refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
    · intro a b
      exact ContinuousMultilinearMap.ext (fun _ => rfl)
    · intro c a
      exact ContinuousMultilinearMap.ext (fun _ => rfl)
    · intro a
      change ‖ContinuousMultilinearMap.uncurry0 ℝ X4 a‖ ≤ 1 * ‖a‖
      simp only [ContinuousMultilinearMap.uncurry0_norm, one_mul, le_refl]
  exact hUncurry.contDiff.comp hf

private theorem pack_support (f : X4 → Ad) : tsupport (packZero f) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra h
  apply hx
  apply ContinuousMultilinearMap.ext
  intro v
  change f x = (0 : Ad)
  exact image_eq_zero_of_notMem_tsupport h



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_native_reference_dual_solves_the_reciprocal_weak_equation_on_every_full_cover : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S hGeom s G P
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
  intro ad0 Adj Tan AdjMap TanMap hAdj hTan hφ hφPos C U V ad Mat End dir Z pc Nnative
    Gamma iGamma hGammaU IsActual hFromDeck hToDeck hFree gram lower zero hGram hGramPos
    hLower hZero Pcover hOperator act
  letI : Fintype Gamma := iGamma
  have hPrimal :=
    (OriginalASDReciprocalCoverOperatorHasItsExactLocalPhysicalGreenPairing.the_same_reciprocal_reference_operator_is_the_physical_green_partner_off_axis
      S hGeom s hAdj hTan hφ hφPos Gamma hGammaU hFromDeck hToDeck hFree
      gram lower zero hGram hGramPos hLower hZero hOperator).1
  refine ⟨hPrimal,?_⟩
  run_tac liftM (recordBoundary "SAME_B1286_PRIMAL_SUPPORT_AND_DECK_LAW")
  intro E J g μ Aref Dref φ Tensor Core Jet Native coef
    basePoint ec W hW hWcompact hWU hMaps hTarget rho flat phys mZ Test Y hY readY y hReadY u hGreen
  let Q : Set V := closure W
  let mQ : Measure V := (volume : Measure V).restrict Q
  let inc : Z → V := Subtype.val
  let density : V → ℝ≥0∞ := fun x => ENNReal.ofReal (rho x)
  let fullZ : Measure Z := ((volume : Measure V).comap inc).withDensity (density ∘ inc)
  let AX : Set V := {x | ASDGeometry.normalProjection x = 0}
  have hWsub : W ⊆ U := subset_closure.trans hWU
  have hOffOpen : IsOpen Z := original_off_axis_source_isOpen G ν C.chart
  have hIncEmbed : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  obtain ⟨hDens,hDensPos,_,hDensity⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hGeom.metric.1 (S.metricData.surfaceMetrics s)
  obtain ⟨_,_,hDeckPres,⟨lo,hi,hLo,hLoTop,hHiTop,hLowerD,hUpperD⟩,hIncl⟩ :=
    hDensity Gamma (fun h => by obtain ⟨k,hk,_⟩ := hFromDeck h; exact ⟨k,hk⟩)
      W hW hWcompact hMaps
  have hWOff : W \ AX ⊆ Z := by
    intro x hx
    exact (Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) x).mpr
      ⟨hWsub hx.1,hx.2⟩
  have hIncMP : MeasurePreserving inc mZ phys := hIncl Z hOffOpen.measurableSet hWOff
  have hLowerAC : flat ≪ phys := by
    have hLe : flat ≤ lo⁻¹ • phys := by
      intro B
      have hb := hLowerD B
      simp only [Measure.smul_apply,smul_eq_mul] at hb ⊢
      calc
        _ = lo⁻¹ * (lo * flat B) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hLo.ne' hLoTop,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (zero_le : (0 : ℝ≥0∞) ≤ lo⁻¹)
    exact Measure.absolutelyContinuous_of_le_smul hLe
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hFlatQ : flat ≤ mQ := Measure.restrict_mono subset_closure le_rfl
  have hIncQMP : Measure.QuasiMeasurePreserving inc mZ mQ :=
    hIncMP.quasiMeasurePreserving.mono_right (hPhysAC.trans hFlatQ.absolutelyContinuous)
  let HasPush (B : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let O := ASDAdjoint.OffAxisSource (G := G) ν B
    let incl : O → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν B)
      (((volume : Measure V).comap incl).withDensity (density ∘ incl))
      (μ.restrict (originalComplementAdaptedChart G B basePoint).target)
  have hC : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
  have hOld : HasPush (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s basePoint).2.1
  have hFull : HasPush C.chart := hC.symm ▸ hOld
  have hPhi : MeasurePreserving pc fullZ (μ.restrict ec.target) := hFull
  have hNativeQMP : Measure.QuasiMeasurePreserving pc mZ μ :=
    (hPhi.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous).mono_right
      (Measure.restrict_le_self : μ.restrict ec.target ≤ μ).absolutelyContinuous
  have hQMaps (h : Gamma) : MapsTo (h.val.1 : V → V) Q Q := (hMaps h).closure h.val.1.continuous
  have hInverseMaps (h : Gamma) : MapsTo (h.val.1.symm : V → V) Q Q := by
    simpa only [Subgroup.coe_inv,Prod.fst_inv,LinearIsometryEquiv.inv_def] using hQMaps h⁻¹
  have hQPres (h : Gamma) : MeasurePreserving (h.val.1.symm : V → V) mQ mQ := by
    have hpre : (h.val.1.symm : V → V) ⁻¹' Q = Q := by
      ext x
      constructor
      · intro hx
        have he := hQMaps h hx
        rwa [LinearIsometryEquiv.apply_symm_apply] at he
      · intro hx
        exact hInverseMaps h hx
    have hq : MeasurePreserving (h.val.1.symm : V → V)
        ((volume : Measure V).restrict ((h.val.1.symm : V → V) ⁻¹' Q))
        ((volume : Measure V).restrict Q) :=
      h.val.1.symm.measurePreserving.restrict_preimage hWcompact.measurableSet
    rw [hpre] at hq
    exact hq
  let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad
  obtain ⟨bound,_,Read,_,hReadCore,hReadDeck⟩ :=
    OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead.same_native_zero_target_has_its_literal_local_deck_invariant_L2_read
      S hGeom s basePoint Q hWcompact hWU Y hY
  run_tac liftM (recordBoundary "SAME_DEGREE_ZERO_READ_AND_NATIVE_MEASURE_PUSH")
  let basis := ASDDomains.coefficientBasis
  let modelIso := originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension basis
  let fIso (p : P) := CFCMetricReadout.originalFiberIsometry (V := Adj) ad p basis
  have hOnto (p : P) : Function.Surjective (fIso p) := by
    intro v
    let fib := CovariantSobolev.fiberCoordinates ad (V := Adj) p
    let a := fib.symm (modelIso.symm v)
    refine ⟨a,?_⟩
    change CFCMetricReadout.originalFiberIsometry ad p basis a = v
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J
      ASDDomains.coefficientDimension basis p a]
    change modelIso (fib (fib.symm (modelIso.symm v))) = v
    rw [fib.apply_symm_apply,modelIso.apply_symm_apply]
  let cfc (p : P) : Adj p ≃ₗᵢ[ℝ] RankZero :=
    (LinearIsometryEquiv.ofSurjective (fIso p) (hOnto p)).trans rankZeroCoordinate
  let Change (z : Z) : RankZero ≃ₗᵢ[ℝ] ad := (cfc (pc z)).symm.trans (C.fiberIsometry z)
  have hCFC (T : Tensor) (p : P) : coef T p = cfc p (T p 0) := by
    apply PiLp.ext
    intro i
    change CovariantSobolev.metricFiberCoefficient ad basis p
        (T p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad basis p (T p 0) i.2
    rw [show (fun j => CovariantSobolev.metricFrame g p (i.1 j)) = 0 from Subsingleton.elim _ _]
  have hChange (z : Z) (T : Tensor) :
      Change z (coef T (pc z)) = C.fiberIsometry z (T (pc z) 0) := by
    rw [hCFC]
    change C.fiberIsometry z ((cfc (pc z)).symm (cfc (pc z) (T (pc z) 0))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  let Core0 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0
  let embed : Core0 → Jet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0
  let nativeZero (x : Y) : Lp RankZero 2 μ := x.val.ofLp 0
  have hCoreZero (a : Core0) : (fun p : P => (embed a).ofLp 0 p) =ᵐ[μ] coef a.val.val := by
    let zz := CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) a.val.val 0
    have hm : MemLp zz 2 μ := a.val.property.2 (0 : Fin 1)
    have hm' : (fun p : P => (embed a).ofLp 0 p) =ᵐ[μ] zz := hm.coeFn_toLp
    apply hm'.trans
    apply Eventually.of_forall
    intro p
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad basis p
        (CovariantSobolev.jetAt ad g Dref.val a.val.val 0 p
          (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad basis p
        (a.val.val p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj p => CovariantSobolev.metricFiberCoefficient ad basis p x i.2)
    change a.val.val p _ = a.val.val p _
    exact congrArg (a.val.val p) (Subsingleton.elim _ _)
  have hCoreSame (a : Core0) (x : Y) (hx : x.val = embed a) :
      (fun z : Z => Read x (inc z) 0) =ᵐ[mZ] fun z => Change z (nativeZero x (pc z)) := by
    obtain ⟨theta,hθ,hValue,_⟩ := a.property s
    have hl := hIncQMP.ae (hReadCore a x hx theta hθ hValue)
    have hNative : (fun p : P => nativeZero x p) =ᵐ[μ] coef a.val.val := by
      change (fun p : P => x.val.ofLp 0 p) =ᵐ[μ] coef a.val.val
      rw [hx]
      exact hCoreZero a
    have hn := hNativeQMP.ae hNative
    filter_upwards [hl,hn] with z hL hR
    change Read x (inc z) = theta (inc z) at hL
    rw [hL,hR,hChange]
    have hTheta := hValue z (0 : Fin 0 → V)
    refine hTheta.trans (congrArg (fun v => C.fiberIsometry z (a.val.val (pc z) v)) ?_)
    exact Subsingleton.elim _ _
  have hReadExact : (fun z : Z => Read y (inc z) 0) =ᵐ[mZ] fun z =>
      Change z (nativeZero y (pc z)) := by
    have hClosure : y.val ∈ closure (range embed) := by
      change y.val ∈ Native
      rw [← hY]
      exact y.property
    obtain ⟨seq,hseq,hl⟩ := mem_closure_iff_seq_limit.mp hClosure
    choose aa haa using hseq
    let xs (n : ℕ) : Y := ⟨seq n,by
      change seq n ∈ (Y : Set Jet)
      rw [hY]
      exact subset_closure ⟨aa n,haa n⟩⟩
    have hxs : Tendsto xs atTop (𝓝 y) := tendsto_subtype_rng.mpr hl
    have hN : Continuous nativeZero :=
      (PiLp.continuous_apply 2 (fun j : Fin 1 =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ)
        0).comp continuous_subtype_val
    have hEval : Continuous (fun f : Cf => f 0) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ad 0).continuous
    exact ae_eq_from_two_lp_limits hIncQMP hNativeQMP (fun f : Cf => f 0) (fun z v => Change z v)
      hEval (fun z => (Change z).continuous)
      ((Read.continuous.tendsto y).comp hxs) ((hN.tendsto y).comp hxs)
      (fun n => hCoreSame (aa n) (xs n) (haa n).symm)
  have hUcoef : (fun p : P => coef u p) =ᵐ[μ] nativeZero y := by
    filter_upwards [hReadY] with p hp
    have he : coef u p = (φ p)⁻¹ • coef (readY y) p :=
      (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p basis).map_smul _ _
    rw [he,hp]
    apply PiLp.ext
    intro i
    change (φ p)⁻¹ * (φ p * (nativeZero y p).ofLp i) = (nativeZero y p).ofLp i
    rw [← mul_assoc,inv_mul_cancel₀ (hφPos p).ne',one_mul]
  let lift : V → ad := fun x => Read y x 0
  have hreada : (fun z : Z => lift (inc z)) =ᵐ[mZ]
      fun z => C.fiberIsometry z (u (pc z) 0) := by
    have hu := hNativeQMP.ae_eq_comp hUcoef
    filter_upwards [hReadExact,hu] with z h₁ h₂
    change coef u (pc z) = nativeZero y (pc z) at h₂
    change Read y (inc z) 0 = C.fiberIsometry z (u (pc z) 0)
    exact h₁.trans ((congrArg (Change z) h₂).symm.trans (hChange z u))
  have hMemQ : MemLp lift 2 mQ := by
    have hEval : Continuous (fun v : Cf => v (0 : Fin 0 → V)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ad 0).continuous
    have hMeas : AEStronglyMeasurable lift mQ :=
      hEval.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (Read y))
    exact MemLp.of_le_mul (c := (1 : ℝ)) (Lp.memLp (Read y)) hMeas
      (Eventually.of_forall fun x => by
        change ‖(Read y x) (0 : Fin 0 → V)‖ ≤ (1 : ℝ) * ‖Read y x‖
        simpa using (Read y x).le_opNorm (0 : Fin 0 → V))
  have hMemFlat : MemLp lift 2 flat := hMemQ.mono_measure hFlatQ
  have hMemPhys : MemLp lift 2 phys := hMemFlat.of_measure_le_smul hHiTop hUpperD
  let uG : Lp ad 2 phys := hMemPhys.toLp lift
  have hUeq : (fun x : V => uG x) =ᵐ[phys] lift := hMemPhys.coeFn_toLp
  have hUread : (fun z : Z => uG z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (u (pc z) 0) :=
    (hIncMP.quasiMeasurePreserving.ae_eq_comp hUeq).trans hreada
  have hUflat : MemLp (fun x : V => uG x) 2 flat :=
    (memLp_congr_ae (hLowerAC.ae_eq hUeq)).mpr hMemFlat
  have hInv (h : Gamma) : act h (fun x : V => uG x) =ᵐ[phys] fun x : V => uG x := by
    have hc := (hPhysAC.trans hFlatQ.absolutelyContinuous).ae_le
      (hReadDeck Gamma hQMaps hQPres hFromDeck y h)
    have hpre := (hDeckPres h⁻¹).2.2.quasiMeasurePreserving.ae_eq_comp hUeq
    filter_upwards [hc,hpre,hUeq] with x hx hb hu
    have hz := congrArg (fun A : Cf => A 0) hx
    change h.val.2 (Read y (h.val.1.symm x) _) = Read y x 0 at hz
    have hZeroValue (args : Fin 0 → V) :
        h.val.2 (Read y (h.val.1.symm x) 0) = h.val.2 (Read y (h.val.1.symm x) args) :=
      congrArg (fun q : Fin 0 → V => h.val.2 (Read y (h.val.1.symm x) q))
        (Subsingleton.elim _ _)
    have hz' : h.val.2 (lift (h.val.1.symm x)) = lift x := (hZeroValue _).trans hz
    change uG ((h⁻¹).val.1 x) = lift ((h⁻¹).val.1 x) at hb
    have hb' : uG (h.val.1.symm x) = lift (h.val.1.symm x) := by
      simpa only [Subgroup.coe_inv,Prod.fst_inv,LinearIsometryEquiv.inv_def] using hb
    change h.val.2 (uG (h.val.1.symm x)) = uG x
    exact (congrArg h.val.2 hb').trans (hz'.trans hu.symm)
  run_tac liftM (recordBoundary "SAME_NATIVE_RECIPROCAL_VALUE_ON_ACTUAL_COVER_AND_DECK_INVARIANCE")

  have hSymPres (h : Gamma) : MeasurePreserving (h.val.1.symm : V → V) phys phys := by
    simpa only [Subgroup.coe_inv,Prod.fst_inv,LinearIsometryEquiv.inv_def] using
      (hDeckPres h⁻¹).2.2
  have hFlatFin : flat univ < ⊤ := by
    change ((volume : Measure V).restrict W) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hWcompact.measure_lt_top
  letI : IsFiniteMeasure flat := ⟨hFlatFin⟩
  have hPMem (f : V → ad) (hf : Test f) : MemLp (Pcover f) 2 phys := by
    have hprop := hPrimal f hf.1
    have hSupp : tsupport (Pcover f) ⊆ W := hprop.2.1.trans hf.2.2
    have hCont : Continuous (Pcover f) :=
      continuous_of_open_support hW (hprop.1.continuousOn.mono hWsub) hSupp
    have hC : IsCompact (tsupport (Pcover f)) :=
      hf.2.1.of_isClosed_subset (isClosed_tsupport _) hprop.2.1
    obtain ⟨bound,hbound⟩ := hC.exists_bound_of_continuousOn hCont.continuousOn
    have hBound (x : V) : ‖Pcover f x‖ ≤ max bound 0 := by
      by_cases hx : x ∈ tsupport (Pcover f)
      · exact (hbound x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
        exact le_max_right _ _
    have hm : MemLp (Pcover f) 2 flat :=
      MemLp.of_bound hCont.aestronglyMeasurable _ (Eventually.of_forall hBound)
    exact hm.of_measure_le_smul hHiTop hUpperD
  obtain ⟨boundCore,_,hCore⟩ :=
    OriginalASDSameFullAxisScalarDescentsEnterTheMeasuredH2Core.the_actual_smooth_full_axis_scalar_value_has_its_same_native_H2_core_and_norm_bound
      S hGeom hAdj hTan s Q hWcompact hWU
  refine ⟨uG,hUread,hUflat,hInv,?_⟩
  intro f hf
  let favg : V → ad := average Gamma f
  have hAct (h : Gamma) : ContDiff ℝ ∞ (act h f) := action_smooth h hf.1
  have hfavg : ContDiff ℝ ∞ favg :=
    (ContDiff.sum (fun h _ => hAct h)).const_smul _
  let OrbitSupp : Set V := ⋃ h : Gamma, (h.val.1 : V → V) '' tsupport f
  have hOrbitCompact : IsCompact OrbitSupp :=
    isCompact_iUnion (fun h => hf.2.1.image h.val.1.continuous)
  have hAvgOrbit : tsupport favg ⊆ OrbitSupp := by
    apply closure_minimal _ hOrbitCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    change (Fintype.card Gamma : ℝ)⁻¹ • (∑ h : Gamma, act h f x) = 0
    have hSum : (∑ h : Gamma, act h f x) = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      have ht : h.val.1.symm x ∉ tsupport f := fun htx =>
        hn (mem_iUnion.mpr ⟨h,h.val.1.symm x,htx,h.val.1.apply_symm_apply x⟩)
      change h.val.2 (f (h.val.1.symm x)) = 0
      rw [image_eq_zero_of_notMem_tsupport ht,map_zero]
    rw [hSum,smul_zero]
  have hAvgComp : IsCompact (tsupport favg) :=
    hOrbitCompact.of_isClosed_subset (isClosed_tsupport favg) hAvgOrbit
  have hAvgW : tsupport favg ⊆ W := by
    intro x hx
    obtain ⟨h,z,hz,rfl⟩ := mem_iUnion.mp (hAvgOrbit hx)
    exact hMaps h (hf.2.2 hz)
  have hAvgDeck (h : Gamma) (x : V) : favg (h.val.1 x) = h.val.2 (favg x) := by
    have he (y : V) : h.val.2 (∑ k : Gamma, act k f (h.val.1.symm y)) =
        ∑ k : Gamma, act k f y := by
      rw [map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft h)
      intro k
      rfl
    have hx := he (h.val.1 x)
    rw [h.val.1.symm_apply_apply] at hx
    change (Fintype.card Gamma : ℝ)⁻¹ • (∑ k : Gamma, act k f (h.val.1 x)) =
      h.val.2 ((Fintype.card Gamma : ℝ)⁻¹ • (∑ k : Gamma, act k f x))
    rw [map_smul,hx]
  have hPackSupport : tsupport (packZero favg) ⊆ tsupport favg := pack_support favg
  have hPackComp : HasCompactSupport (packZero favg) :=
    hAvgComp.of_isClosed_subset (isClosed_tsupport _) hPackSupport
  have hPackW : tsupport (packZero favg) ⊆ W := hPackSupport.trans hAvgW
  have hPackDeck (k : ℤ) (x : V) (v : Fin 0 → V) :
      packZero favg (ASDAdjoint.deckCoordinates ν k x)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v i)) =
        C.isotropy k (packZero favg x v) := by
    obtain ⟨h,hx,hv⟩ := hToDeck k
    change favg (ASDAdjoint.deckCoordinates ν k x) = C.isotropy k (favg x)
    rw [← hx x,hAvgDeck h x,hv]
  obtain ⟨aa,hAA,_⟩ := hCore (packZero favg) (pack_smooth hfavg)
    (hPackW.trans subset_closure) hPackDeck
  obtain ⟨_,hNativeS,_,_,hTheta⟩ :=
    OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s (packZero favg) (pack_smooth hfavg) hPackComp (hPackW.trans hWsub) hPackDeck
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let PhysSupp : Set P := {q | q.val ∈ F '' tsupport favg}
  have hFC : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hPhysCl : IsClosed PhysSupp :=
    (hAvgComp.image_of_continuousOn (hFC.mono (hAvgW.trans hWsub))).isClosed.preimage continuous_subtype_val
  have hPhysTarget : PhysSupp ⊆ ec.target := by
    intro q hq
    obtain ⟨x,hx,hEq⟩ := hq
    have hxZ : x ∈ Z := ⟨hWsub (hAvgW hx),fun hBad => q.property (hEq ▸ hBad)⟩
    let z : Z := ⟨x,hxZ⟩
    have hz : pc z = q := Subtype.ext hEq
    rw [← hz]
    exact hTarget z (subset_closure (hAvgW hx))
  have hAAS (q : P) (hq : q ∉ PhysSupp) : aa.val.val q = 0 := by
    rw [hAA]
    exact hNativeS q (fun h => hq (Set.image_mono hPackSupport h))
  have hAARead (z : Z) : favg z.val = C.fiberIsometry z (aa.val.val (pc z) 0) := by
    rw [hAA]
    have h := hTheta z (0 : Fin 0 → V)
    change C.fiberIsometry z
      (actualOriginalCoverTensorDescend S hGeom s 0 (packZero favg) (pc z)
        (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → V) i))) = favg z.val at h
    have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → V) i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (pc z)) := Subsingleton.elim _ _
    rw [he] at h
    exact h.symm
  run_tac liftM (recordBoundary "SAME_COMPACT_AVERAGE_AND_ACTUAL_SUPPORTED_DESCENDED_CORE")
  have hPrimalRead (z : Z) : Pcover favg z.val = C.fiberIsometry z (Nnative aa.val.val (pc z)) :=
    hOperator aa.val.val favg aa.val.property.1 hfavg.contDiffOn hAARead z
  let ip (q : P) : ℝ := inner ℝ (u q 0) (Nnative aa.val.val q)
  let ig (x : V) : ℝ := inner ℝ (uG x) (Pcover favg x)
  have hPhysGreen : Integrable ip μ ∧ (∫ q : P, ip q ∂μ) = 0 := hGreen aa
  have hSupportedOp :=
    (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
      S PhysSupp hPhysCl).1 aa hAAS
  have hPhysZero (q : P) (hq : q ∉ ec.target) : ip q = 0 := by
    have he := congrArg (fun T : ContinuousMultilinearMap ℝ
        (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (Adj q) => T 0)
      (hSupportedOp q (fun h => hq (hPhysTarget h)))
    change Nnative aa.val.val q = 0 at he
    simp only [ip,he,inner_zero_right]
  have hOffZero (z : Z) (hz : z ∉ inc ⁻¹' W) : ip (pc z) = 0 := by
    have hP0 : Pcover favg z.val = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz (hAvgW ((hPrimal favg hfavg).2.1 h)))
    have hz0 : Nnative aa.val.val (pc z) = 0 := (C.fiberIsometry z).injective
      ((hPrimalRead z).symm.trans (hP0.trans (map_zero (C.fiberIsometry z)).symm))
    simp only [ip,hz0,inner_zero_right]
  have hLiftPair : (fun z : Z => ig (inc z)) =ᵐ[mZ] ip ∘ pc := by
    filter_upwards [hUread] with z h
    change inner ℝ (uG z.val) (Pcover favg z.val) =
      inner ℝ (u (pc z) 0) (Nnative aa.val.val (pc z))
    rw [h,hPrimalRead]
    exact (C.fiberIsometry z).inner_map_map _ _
  have hChangeVar : (∫ q : P, ip q ∂(μ.restrict ec.target)) =
      ∫ z : Z, ip (pc z) ∂fullZ := by
    rw [← hPhi.map_eq]
    exact integral_map hPhi.measurable.aemeasurable (by
      rw [hPhi.map_eq]
      exact hPhysGreen.1.integrableOn.aestronglyMeasurable)
  have hAvgGreen : (∫ x : V, ig x ∂phys) = 0 := by
    calc
      _ = ∫ z : Z, ig (inc z) ∂mZ := (hIncMP.integral_comp hIncEmbed ig).symm
      _ = ∫ z : Z, ip (pc z) ∂mZ := integral_congr_ae hLiftPair
      _ = ∫ z : Z, ip (pc z) ∂fullZ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hOffZero
      _ = ∫ q : P, ip q ∂(μ.restrict ec.target) := hChangeVar.symm
      _ = ∫ q : P, ip q ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hPhysZero
      _ = 0 := hPhysGreen.2
  run_tac liftM (recordBoundary "EXACT_WEIGHTED_MEASURE_TRANSFER_OF_ORIGINAL_CORE_ORTHOGONALITY")
  have hMeanOp (x : V) (hx : x ∈ W) : Pcover favg x = average Gamma (Pcover f) x := by
    have hSum := operator_scaled_sum gram lower zero (fun h : Gamma => act h f)
      hAct (Fintype.card Gamma : ℝ)⁻¹ x
    change Pcover favg x = (Fintype.card Gamma : ℝ)⁻¹ •
      (∑ h : Gamma, Pcover (act h f) x) at hSum
    rw [hSum]
    change (Fintype.card Gamma : ℝ)⁻¹ • (∑ h : Gamma, Pcover (act h f) x) =
      (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h (Pcover f) x
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    exact (hPrimal f hf.1).2.2 h x (hWsub hx)
  have hAeW : ∀ᵐ x ∂phys, x ∈ W :=
    hPhysAC.ae_le (ae_restrict_mem hW.measurableSet (μ := (volume : Measure V)))
  have hInter (f' : V → ad) (hf' : Test f') :
      Integrable (fun x => inner ℝ (uG x) (Pcover f' x)) phys :=
    inner_integrable_from_two_l2 phys (Lp.memLp uG) (hPMem f' hf')
  refine ⟨hInter f hf,?_⟩
  calc
    _ = ∫ x : V, inner ℝ (uG x) (average Gamma (Pcover f) x) ∂phys :=
      (integral_deck_average phys hSymPres uG (Pcover f) (Lp.memLp uG) (hPMem f hf) hInv).symm
    _ = ∫ x : V, ig x ∂phys := integral_congr_ae (hAeW.mono fun x hx =>
      congrArg (inner ℝ (uG x)) (hMeanOp x hx).symm)
    _ = 0 := hAvgGreen


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_native_reference_dual_solves_the_reciprocal_weak_equation_on_every_full_cover

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution
