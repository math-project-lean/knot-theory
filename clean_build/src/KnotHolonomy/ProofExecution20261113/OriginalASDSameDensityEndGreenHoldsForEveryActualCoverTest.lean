import KnotHolonomy.ProofExecution20261113.OriginalASDSameEndWeakGreenMovesToItsActualDensityChart
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open scoped Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameDensityEndGreenHoldsForEveryActualCoverTest

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1282:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1282_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_167916c5ca78_B1282_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem weighted_band_embedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (i : X → Y) (hi : MeasurableEmbedding i)
    (μ : Measure Y) (W : Set Y) (hW : MeasurableSet W) (ρ : Y → ℝ≥0∞)
    (hRange : (μ.restrict W).restrict (Set.range i) = μ.restrict W) :
    MeasurePreserving i (((μ.comap i).withDensity (ρ ∘ i)).restrict (i ⁻¹' W))
      ((μ.restrict W).withDensity ρ) := by
  have hBase : MeasurePreserving i ((μ.restrict W).comap i) (μ.restrict W) :=
    ⟨hi.measurable, (hi.map_comap _).trans hRange⟩
  refine ⟨hi.measurable,?_⟩
  rw [restrict_withDensity (hi.measurable hW), ← hi.comap_restrict μ W]
  apply Measure.ext
  intro A hA
  rw [hi.map_apply, withDensity_apply _ (hi.measurable hA), withDensity_apply _ hA]
  exact hBase.setLIntegral_comp_preimage_emb hi ρ A

set_option linter.unusedTactic false in
private theorem same_measured_read_respects_action {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (i : X → Y) (hi : MeasurableEmbedding i)
    {m : Measure X} {n : Measure Y} (hI : MeasurePreserving i m n)
    (d : X → X) (e : Y → Y) (hE : MeasurePreserving e n n)
    (hComp : i ∘ d = e ∘ i) (s : A → A) (a : X → A) (f : Y → A)
    (hRead : (f ∘ i) =ᵐ[m] a) (hReadAction : ∀ x, s (a (d x)) = a x) :
    (fun y => s (f (e y))) =ᵐ[n] f := by
  have hd : Measurable d := hi.measurable_comp_iff.mp
    (hComp.symm ▸ hE.measurable.comp hi.measurable)
  have hMap : Measure.map i (Measure.map d m) = Measure.map i m := by
    rw [Measure.map_map hi.measurable hd, hComp, ← Measure.map_map hE.measurable hi.measurable,
      hI.map_eq, hE.map_eq]
  have hD : MeasurePreserving d m m := ⟨hd,by
    have h := congrArg (Measure.comap i) hMap
    simpa only [hi.comap_map] using h⟩
  rw [← hI.map_eq]
  apply hi.ae_map_iff.mpr
  filter_upwards [hRead,hD.quasiMeasurePreserving.ae_eq_comp hRead] with z hz hdZ
  change f (i z) = a z at hz
  change f (i (d z)) = a (d z) at hdZ
  change s (f (e (i z))) = f (i z)
  have hAt : i (d z) = e (i z) := congrFun hComp z
  rw [← hAt, hdZ, hReadAction, hz]

private theorem read_cast {P A : Type*} {Fiber : P → Type*}
    (read : ∀ p, Fiber p → A) {p q : P} (h : p = q) (v : Fiber p) :
    read q (h ▸ v) = read p v := by
  cases h
  rfl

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

private theorem support_weight_subset (a : X4 → ℝ) (f : X4 → Ad) :
    tsupport (fun x => a x • f x) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra h
  apply hx
  change a x • f x = 0
  rw [image_eq_zero_of_notMem_tsupport h, smul_zero]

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

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_density_weighted_end_green_law_accepts_every_smooth_compact_test :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let Δ := scalarNativeDeltaCore S.bundle J g Aref Dref;
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 2;
  let ad0 := ASDAdjoint.AdjointModel;
  let adjFib := ASDAdjoint.Fiber S.bundle;
  let tanFib := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 adjFib q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 adjFib a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) tanFib a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) tanFib q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) → S.BoundaryIsFlat →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
          let Kb := ASDGeometry.endKnot (K := K) e;
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let EndR := Lp Color 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
          let V := lp (fun _ : ℕ => ℂ) 2;
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          let paired := fun (x₀ x₁ y₀ y₁ : Color) =>
            ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
              Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (C : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] EndH),
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
              (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
              let F := scalarFourierModes b;
              let q := normalWeight freq e;
              let τ := normalTimeFrequency;
              let ang := fun a : ℝ × ℕ => freq e a.2;
              let δ := S.delta false;
              ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
                (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (q a : ℂ)⁻¹ * F f a) →
                (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                  fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                ∃ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) ∧
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) ∧
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) ∧
                  let read := fun (q : P) (x : ASDAdjoint.Fiber S.bundle q) =>
                    (idColor (originalActualAdjointEndCoefficient S.bundle e q x) : Color);
                  let u := fun (s : Core) (q : region e) => read q.val (s.val.val q.val 0);
                  let ustar := fun (s : Core) (q : region e) =>
                    read q.val (φ q.val • Δ (fun p : P => (φ p)⁻¹ • s.val.val p) q.val 0);
                  (∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ (s₀ s₁ : Core),
                      (∀ q : region e, readTime e q.val ∉ Set.Icc a b →
                        s₀.val.val q.val 0 = 0 ∧ s₁.val.val q.val 0 = 0) →
                    MemLp (u s₀) 2 (physVol e) ∧ MemLp (u s₁) 2 (physVol e) ∧
                    MemLp (ustar s₀) 2 (physVol e) ∧ MemLp (ustar s₁) 2 (physVol e) ∧
                    ∀ f : L,
                      let left := fun q : region e =>
                        paired (Local 0 (Bop f) q) (Local 1 (Bop f) q) (u s₀ q) (u s₁ q);
                      let right := fun q : region e =>
                        paired (Local 0 (T0 f) q) (Local 1 (T0 f) q) (ustar s₀ q) (ustar s₁ q);
                      Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                      (∫ q : region e, left q ∂(physVol e)) =
                        ∫ q : region e, right q ∂(physVol e)) ∧
                  (∀ (Kphys : Set P), IsClosed Kphys →
                    ∀ (a b : ℝ), 1 < a → a ≤ b →
                    ∀ s : Core,
                      (∀ p : P, p ∉ Kphys → s.val.val p = 0) →
                      (∀ q : region e, readTime e q.val ∉ Icc a b → s.val.val q.val 0 = 0) →
                      (∀ q : region e, q.val ∉ Kphys → u s q = 0 ∧ ustar s q = 0) ∧
                      MemLp (u s) 2 (physVol e) ∧ MemLp (ustar s) 2 (physVol e) ∧
                      ∀ (D : Set (region e : Set P)), MeasurableSet D →
                        (∀ q : region e, q.val ∈ Kphys → q ∈ D) →
                        ∀ (f : L) (j : Fin 2),
                          let left := fun q : region e =>
                            inner ℝ (Local j (Bop f) q) (u s q);
                          let right := fun q : region e =>
                            inner ℝ (Local j (T0 f) q) (ustar s q);
                          Integrable left (physVol e) ∧ Integrable right (physVol e) ∧
                          (∫ q : region e, left q ∂((physVol e).restrict D)) =
                            ∫ q : region e, right q ∂((physVol e).restrict D)) ∧
                  (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
                  ∀ (s : Completion.Surface disk) (basePoint : P),
                    let V4 := Model 4;
                    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
                    let ad := ASDAdjoint.AdjointModel;
                    let Cb := S.atlas.charts s;
                    let U := ASDGeometry.uniformizingSource G ν Cb.chart;
                    let F := ASDGeometry.uniformizingMap G ν Cb.chart;
                    let off := ASDAdjoint.OffAxisSource (G := G) ν Cb.chart;
                    let pc := fun z : off => ASDAdjoint.coverPoint ν Cb.chart z;
                    let ec := originalComplementAdaptedChart G Cb.chart basePoint;
                    let ht := actualCompletedHeight disk;
                    ∀ (W : Set V4), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                      (∀ x ∈ closure W, 1 < ht (F x)) →
                      (∀ z : off, z.val ∈ closure W → pc z ∈ region e ∧ pc z ∈ ec.target) →
                      ∀ (w : V4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
                        (∀ z : off, w z.val = φ (pc z)) →
                      ∀ (Gamma : Subgroup ((V4 ≃ₗᵢ[ℝ] V4) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
                        (∀ h : Gamma, MapsTo (h.val.1 : V4 → V4) U U ∧
                          MapsTo (h.val.1 : V4 → V4) W W) →
                        let IsActual := fun (h : Gamma) (k : ℤ) =>
                          (∀ x : V4, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) ∧
                          (∀ v : ad, h.val.2 v = Cb.isotropy k v);
                        (∀ h : Gamma, ∃ k : ℤ, IsActual h k) →
                        (∀ k : ℤ, ∃ h : Gamma, IsActual h k) →
                        (∀ (z : off) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
                        let ρ := fun x : V4 => ENNReal.ofReal
                          (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) x);
                        let μW := ((volume : Measure V4).restrict W).withDensity ρ;
                        let ZR := {z : off // pc z ∈ region e};
                        let p := fun z : ZR => (⟨pc z.val,z.property⟩ : region e);
                        let pos := fun z : ZR => z.val.val;
                        let μZ := ((volume : Measure V4).comap pos).withDensity (ρ ∘ pos);
                        let avg := fun (v : V4 → ad) x =>
                          (Fintype.card Gamma : ℝ)⁻¹ •
                            ∑ h : Gamma, h.val.2 (v (h.val.1.symm x));
                        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                        let EndA := ad →L[ℝ] ad;
                        let mi := fun (M : Mat) => @Inv.inv Mat Matrix.inv M;
                        ∃ (Read : ZR → Color ≃ₗᵢ[ℝ] ad)
                          (gram : V4 → Mat) (lower : Fin 4 → V4 → EndA) (zero : V4 → EndA),
                          (∀ (z : ZR) (a : ASDAdjoint.Fiber S.bundle (pc z.val)),
                            Read z (read (pc z.val) a) = Cb.fiberIsometry z.val a) ∧
                          ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) ∧
                          (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
                          let Pcover := fun (v : V4 → ad) (x : V4) =>
                            -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
                              fderiv ℝ (fun y => fderiv ℝ v y (dir j)) x (dir i)) +
                            (∑ i : Fin 4, lower i x (fderiv ℝ v x (dir i))) + zero x (v x);
                          (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (v : V4 → ad),
                            CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ v U →
                            (∀ z : off, v z.val = Cb.fiberIsometry z (T (pc z) 0)) →
                            ∀ z : off, Cb.fiberIsometry z ((φ (pc z))⁻¹ •
                              Δ (fun q => φ q • T q) (pc z) 0) = Pcover v z.val) ∧
                          let Qstar := fun (v : V4 → ad) (x : V4) =>
                            (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
                          ∀ (f : L) (j : Fin 2), ∃ uG yG : Lp ad 2 μW,
                            (fun z : ZR => uG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                              (fun z : ZR => Read z (Local j (T0 f) (p z))) ∧
                            (fun z : ZR => yG (pos z)) =ᵐ[μZ.restrict (pos ⁻¹' W)]
                              (fun z : ZR => Read z (Local j (Bop f) (p z))) ∧
                            (∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                              HasCompactSupport (avg v) ∧ tsupport (avg v) ⊆ W ∧
                              (∫ x : V4, inner ℝ (uG x) (Qstar (avg v) x) ∂μW) =
                                ∫ x : V4, inner ℝ (yG x) (avg v x) ∂μW) ∧
                            let act := fun (h : Gamma) (v : V4 → ad) x =>
                              h.val.2 (v (h.val.1.symm x));
                            (∀ h : Gamma,
                              act h (fun x => uG x) =ᵐ[μW] (fun x => uG x) ∧
                              act h (fun x => yG x) =ᵐ[μW] (fun x => yG x)) ∧
                            ∀ v : V4 → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                              ContinuousOn (Qstar v) W ∧ tsupport (Qstar v) ⊆ tsupport v ∧
                              Integrable (fun x => inner ℝ (uG x) (Qstar v x)) μW ∧
                              Integrable (fun x => inner ℝ (yG x) (v x)) μW ∧
                              (∫ x : V4, inner ℝ (uG x) (Qstar v x) ∂μW) =
                                ∫ x : V4, inner ℝ (yG x) (v x) ∂μW) := by
  classical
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
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ Core
    ad0 adjFib tanFib AdjMap TanMap hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime physVol
  obtain ⟨cyl,hPoint,hReadTime,hVol,hPhysical⟩ :=
    OriginalASDSameEndWeakGreenMovesToItsActualDensityChart.the_actual_end_green_test_is_the_same_local_density_weighted_adjoint_equation
      S hAdj hTan hGeom hReg hFlat region readTime hOpen hRegion hTime
  refine ⟨cyl,hPoint,hReadTime,hVol,?_⟩
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T V dt L paired
    basis freq C ι hι hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  obtain ⟨Full,Local,hNorm,hFull,hLocal,hComplexGreen,hRealGreen,hCover⟩ :=
    hPhysical e hν z₀ basis freq C ι hι hFreq hRot hClosed hSym hModes TB hTB hFinite
      T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  refine ⟨Full,Local,hNorm,hFull,hLocal,?_⟩
  intro read u ustar
  refine ⟨hComplexGreen,hRealGreen,?_⟩
  intro hWeight hWeightPos s basePoint V4 Mat ad Cb U Fcover off pc ec ht
    Wband hW hWcompact hWU hAbove hEndCover w hw hwPos hwRead
    Gamma iGamma hMaps IsActual hFromDeck hToDeck hFree ρ μW ZR p pos μZ avg dir EndA mi
  letI : Fintype Gamma := iGamma
  obtain ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,hPrimal,hAvgGreen⟩ :=
    hCover hWeight hWeightPos s basePoint Wband hW hWcompact hWU hAbove hEndCover
      w hw hwPos hwRead Gamma hMaps hFromDeck hToDeck hFree
  refine ⟨Read,gram,lower,zero,hRead,hGram,hGPos,hLower,hZero,?_⟩
  intro Pcover
  refine ⟨hPrimal,?_⟩
  intro Qstar
  run_tac liftM (recordBoundary "SAME_B1280_COLORS_COVER_AND_RECIPROCAL_GREEN")
  have hNat : 0 < ν := by exact_mod_cast hν
  obtain ⟨_hDensity,_hDensityPos,_hDeckDensity,hMeasure⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hNat (S.metricData.surfaceMetrics s)
  let AX : Set V4 := {x | ASDGeometry.normalProjection x = 0}
  let μflat : Measure V4 := volume.restrict Wband
  obtain ⟨hNull,_hNullWeighted,hMeasureDeck,hCompare,_hRestrict⟩ :=
    hMeasure Gamma (fun h => ⟨(hFromDeck h).choose,(hFromDeck h).choose_spec.1⟩)
      Wband hW hWcompact (fun h => (hMaps h).2)
  have hSymmMap (h : Gamma) : MeasurePreserving (h.val.1.symm : V4 → V4) μW μW :=
    (hMeasureDeck h⁻¹).2.2
  obtain ⟨_lo,hi,_hlo,_hloTop,hHiTop,_hLower, hUpper⟩ := hCompare
  have hMeasureFinite : μW univ < ⊤ := by
    have hFlatFinite : μflat univ < ⊤ := by
      rw [show μflat univ = (volume : Measure V4) Wband from Measure.restrict_apply_univ Wband]
      exact (measure_mono subset_closure).trans_lt hWcompact.measure_lt_top
    exact (hUpper univ).trans_lt (by
      change (hi • μflat) univ < ⊤
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hHiTop.lt_top hFlatFinite)
  letI : IsFiniteMeasure μW := ⟨hMeasureFinite⟩
  have hAEW : ∀ᵐ x ∂μW, x ∈ Wband :=
    (withDensity_absolutelyContinuous μflat ρ).ae_le (ae_restrict_mem hW.measurableSet)
  have hOffOpen : IsOpen (off : Set V4) := original_off_axis_source_isOpen G ν Cb.chart
  have hPC : Continuous pc := by
    have hFCont : ContinuousOn Fcover U := fun x hx =>
      (actual_original_uniformizing_map_continuousAt G ν Cb.chart x hx).continuousWithinAt
    exact (hFCont.comp_continuous continuous_subtype_val (fun z : off => z.property.1)).subtype_mk
      (fun z : off => z.property.2)
  have hZR : MeasurableSet (pc ⁻¹' region e) := hPC.measurable ((hOpen e).measurableSet)
  have hPos : MeasurableEmbedding pos :=
    (MeasurableEmbedding.subtype_coe hOffOpen.measurableSet).comp
      (MeasurableEmbedding.subtype_coe hZR)
  have hRangeAE : ∀ᵐ x ∂μflat, x ∈ Set.range pos := by
    have hNoAxis : ∀ᵐ x ∂μflat, x ∉ AX := by
      rw [ae_iff]
      have hBad : {x : V4 | ¬ (x ∉ AX)} = AX := by
        ext x
        exact not_not
      rw [hBad]
      exact hNull
    filter_upwards [ae_restrict_mem hW.measurableSet,hNoAxis] with x hx hAx
    have hxQ : x ∈ closure Wband := subset_closure hx
    have hxOff : x ∈ off := by
      change x ∈ ASDAdjoint.OffAxisSource (G := G) ν Cb.chart
      rw [original_off_axis_source_eq]
      exact ⟨hWU hxQ,hAx⟩
    let z : off := ⟨x,hxOff⟩
    exact ⟨⟨z,(hEndCover z hxQ).1⟩,rfl⟩
  let m := μZ.restrict (pos ⁻¹' Wband)
  have hBand : MeasurePreserving pos m μW :=
    weighted_band_embedding pos hPos volume Wband hW.measurableSet ρ
      (Measure.restrict_eq_self_of_ae_mem hRangeAE)
  run_tac liftM (recordBoundary "SAME_PHYSICAL_WEIGHTED_MEASURE_AND_INVERSE_DECK_MEASURE")
  have hU : IsOpen U := Cb.uniformizing_open
  have hInvU (h : Gamma) : MapsTo (h.val.1.symm : V4 → V4) U U := (hMaps h⁻¹).1
  have hBase (h : Gamma) (x : V4) (hx : x ∈ U) : Fcover (h.val.1 x) = Fcover x := by
    obtain ⟨k,hk,_⟩ := hFromDeck h
    rw [hk x]
    exact Cb.deck_base k x hx
  have hBaseInv (h : Gamma) (x : V4) (hx : x ∈ U) :
      Fcover x = Fcover (h.val.1.symm x) :=
    (congrArg Fcover (h.val.1.apply_symm_apply x).symm).trans
      (hBase h (h.val.1.symm x) (hInvU h hx))
  let liftOff (h : Gamma) (z : off) : off :=
    ⟨h.val.1.symm z.val, hInvU h z.property.1, by
      change Fcover (h.val.1.symm z.val) ∉ Set.range (Completion.surfaceMap disk)
      rw [← hBaseInv h z.val z.property.1]
      exact z.property.2⟩
  have hLiftPoint (h : Gamma) (z : off) : pc z = pc (liftOff h z) :=
    Subtype.ext (hBaseInv h z.val z.property.1)
  let lift (h : Gamma) (z : ZR) : ZR :=
    ⟨liftOff h z.val, by rw [← hLiftPoint h z.val]; exact z.property⟩
  have hLiftCoord (h : Gamma) : pos ∘ lift h = (h.val.1.symm : V4 → V4) ∘ pos := rfl
  have hReadEq (h : Gamma) (R : region e → Color) (z : ZR) :
      h.val.2 (Read (lift h z) (R (p (lift h z)))) = Read z (R (p z)) := by
    obtain ⟨k,hkBase,hkFiber⟩ := hFromDeck h
    let x := lift h z
    have hEq : pc z.val = pc x.val := hLiftPoint h z.val
    have hSame : p z = p x := Subtype.ext hEq
    let c := R (p x)
    let a : ASDAdjoint.Fiber S.bundle (pc x.val) := (Cb.fiberIsometry x.val).symm (Read x c)
    have ha : Cb.fiberIsometry x.val a = Read x c :=
      (Cb.fiberIsometry x.val).apply_symm_apply _
    have hReadA : read (pc x.val) a = c :=
      (Read x).injective ((hRead x a).trans ha)
    let transported : ASDAdjoint.Fiber S.bundle (pc z.val) :=
      Eq.ndrec (motive := fun p => ASDAdjoint.Fiber S.bundle p) a hEq.symm
    have hReadCast : read (pc z.val) transported = c :=
      (read_cast read hEq.symm a).trans hReadA
    have hDeck : z.val.val = ASDAdjoint.deckCoordinates ν k x.val.val :=
      (h.val.1.apply_symm_apply z.val.val).symm.trans (hkBase x.val.val)
    have hFib := Cb.deck_fibers k x.val z.val hDeck hEq a
    change h.val.2 (Read x c) = Read z (R (p z))
    rw [hSame]
    calc
      _ = h.val.2 (Cb.fiberIsometry x.val a) := congrArg h.val.2 ha.symm
      _ = Cb.fiberIsometry z.val transported := (hkFiber _).trans hFib.symm
      _ = Read z c := (hRead z _).symm.trans (congrArg (Read z) hReadCast)
  have hWeightInv (h : Gamma) : EqOn (w ∘ h.val.1.symm) w U := by
    have hOff : EqOn (w ∘ h.val.1.symm) w off := by
      intro x hx
      let z : off := ⟨x,hx⟩
      exact (hwRead (liftOff h z)).trans (congrArg φ (hLiftPoint h z).symm |>.trans (hwRead z).symm)
    exact hOff.of_subset_closure
      (hw.continuousOn.comp h.val.1.symm.continuous.continuousOn (hInvU h))
      hw.continuousOn (fun _ hx => hx.1) (actual_full_source_subset_closure_off_axis ν Cb.chart)
  run_tac liftM (recordBoundary "SAME_POINTWISE_READ_AND_WEIGHT_INVERSE_DECK_LAW")
  have hOperator :=
    OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck.the_actual_weighted_scalar_local_operator_is_deck_equivariant_at_every_point_of_the_cover
      S hGeom s Gamma (fun h => (hMaps h).1) hFromDeck hToDeck hFree
      gram lower zero hGram hGPos hLower hZero
      (fun T v hT hv hrv z => (hPrimal T v hT hv hrv z).symm)
  let recip (v : V4 → ad) : V4 → ad := fun x => ((w x)⁻¹)^2 • v x
  have hRecCoef : ContDiffOn ℝ ∞ (fun x => ((w x)⁻¹)^2) U :=
    (hw.inv (fun x hx => (hwPos x hx).ne')).pow 2
  have hSubU : Wband ⊆ U := subset_closure.trans hWU
  run_tac liftM (recordBoundary "SAME_ACTUAL_PRIMAL_DECK_OPERATOR")
  intro f j
  obtain ⟨uG,yG,huG,hyG,hOld⟩ := hAvgGreen f j
  refine ⟨uG,yG,huG,hyG,hOld,?_⟩
  intro act
  have hInv (r : region e → Color) (g : V4 → ad)
      (hr : (fun z : ZR => g (pos z)) =ᵐ[m] fun z => Read z (r (p z))) (h : Gamma) :
      act h g =ᵐ[μW] g :=
    same_measured_read_respects_action pos hPos hBand (lift h) h.val.1.symm
      (hSymmMap h) (hLiftCoord h) h.val.2 (fun z => Read z (r (p z))) g hr (hReadEq h r)
  have hUInv (h : Gamma) : act h (fun x => uG x) =ᵐ[μW] fun x => uG x :=
    hInv (Local j (T0 f)) uG huG h
  have hYInv (h : Gamma) : act h (fun x => yG x) =ᵐ[μW] fun x => yG x :=
    hInv (Local j (Bop f)) yG hyG h
  refine ⟨fun h => ⟨hUInv h,hYInv h⟩,?_⟩
  intro v hv hvC hvW
  have hRecSmooth : ContDiff ℝ ∞ (recip v) :=
    supported_smooth_weight hU hRecCoef hv (hvW.trans hSubU)
  have hRecDeck (h : Gamma) : recip (act h v) = action h (recip v) := by
    funext x
    change ((w x)⁻¹)^2 • h.val.2 (v (h.val.1.symm x)) =
      h.val.2 (((w (h.val.1.symm x))⁻¹)^2 • v (h.val.1.symm x))
    rw [map_smul]
    by_cases hx : x ∈ U
    · rw [show w (h.val.1.symm x) = w x from hWeightInv h hx]
    · have hInvOut : h.val.1.symm x ∉ U := by
        intro hIn
        apply hx
        simpa only [LinearIsometryEquiv.apply_symm_apply] using (hMaps h).1 hIn
      have hZeroAt : v (h.val.1.symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hIn => hInvOut (hSubU (hvW hIn)))
      rw [hZeroAt,map_zero,smul_zero,smul_zero]
  have hMain := hOperator (recip v) hRecSmooth
  have hQcont : ContinuousOn (Qstar v) Wband :=
    (((hw.continuousOn.pow 2).smul hMain.1.continuousOn).mono hSubU)
  have hQsupp : tsupport (Qstar v) ⊆ tsupport v :=
    (support_weight_subset (fun x => (w x)^2) (Pcover (recip v))).trans
      (hMain.2.1.trans (support_weight_subset (fun x => ((w x)⁻¹)^2) v))
  have hQdeck (h : Gamma) (x : V4) (hx : x ∈ U) :
      Qstar (act h v) x = action h (Qstar v) x := by
    have hPoint := hMain.2.2 h x hx
    change Pcover (action h (recip v)) x = h.val.2 (Pcover (recip v) (h.val.1.symm x)) at hPoint
    change (w x)^2 • Pcover (recip (act h v)) x =
      h.val.2 ((w (h.val.1.symm x))^2 • Pcover (recip v) (h.val.1.symm x))
    rw [hRecDeck h,hPoint,map_smul,show w (h.val.1.symm x) = w x from hWeightInv h hx]
  let c := (Fintype.card Gamma : ℝ)⁻¹
  have hRecAvg : recip (avg v) = fun x => c • ∑ h : Gamma, recip (act h v) x := by
    funext x
    change ((w x)⁻¹)^2 • (c • ∑ h : Gamma, act h v x) =
      c • ∑ h : Gamma, ((w x)⁻¹)^2 • act h v x
    rw [smul_comm, Finset.smul_sum]
  have hAvgQ (x : V4) (hx : x ∈ Wband) : Qstar (avg v) x = avg (Qstar v) x := by
    have hLinear :
        Pcover (recip (avg v)) x = c • ∑ h : Gamma, Pcover (recip (act h v)) x := by
      rw [hRecAvg]
      exact operator_scaled_sum gram lower zero (fun h : Gamma => recip (act h v))
        (fun h => (hRecDeck h).symm ▸ action_smooth h hRecSmooth) c x
    calc
      Qstar (avg v) x = (w x)^2 • (c • ∑ h : Gamma, Pcover (recip (act h v)) x) :=
        congrArg (fun a : ad => (w x)^2 • a) hLinear
      _ = c • ∑ h : Gamma, Qstar (act h v) x := by
        rw [smul_comm, Finset.smul_sum]
      _ = avg (Qstar v) x :=
        congrArg (fun a : ad => c • a)
          (Finset.sum_congr rfl (fun h _ => hQdeck h x (hSubU hx)))
  run_tac liftM (recordBoundary "SAME_RECIPROCAL_OPERATOR_COVARIANCE_SUPPORT_AND_FINITE_SUM")
  have hQcompact : HasCompactSupport (Qstar v) :=
    hvC.of_isClosed_subset (isClosed_tsupport (Qstar v)) hQsupp
  have hQglobal : Continuous (Qstar v) :=
    continuous_of_open_support hW hQcont (hQsupp.trans hvW)
  have hQlp : MemLp (Qstar v) 2 μW := hQglobal.memLp_of_hasCompactSupport hQcompact
  have hVlp : MemLp v 2 μW := hv.continuous.memLp_of_hasCompactSupport hvC
  have hQint := inner_integrable_from_two_l2 μW (Lp.memLp uG) hQlp
  have hVint := inner_integrable_from_two_l2 μW (Lp.memLp yG) hVlp
  have hTestEq := (hOld v hv hvC hvW).2.2
  refine ⟨hQcont,hQsupp,hQint,hVint,?_⟩
  calc
    _ = ∫ x : V4, inner ℝ (uG x) (avg (Qstar v) x) ∂μW :=
      (integral_deck_average μW hSymmMap uG (Qstar v) (Lp.memLp _) hQlp hUInv).symm
    _ = ∫ x : V4, inner ℝ (uG x) (Qstar (avg v) x) ∂μW := by
      apply integral_congr_ae
      filter_upwards [hAEW] with x hx
      exact congrArg (inner ℝ (uG x)) (hAvgQ x hx).symm
    _ = ∫ x : V4, inner ℝ (yG x) (avg v x) ∂μW := hTestEq
    _ = _ := integral_deck_average μW hSymmMap yG v (Lp.memLp _) hVlp hYInv

run_cmd recordBoundary "EVERY_ACTUAL_SMOOTH_COMPACT_COVER_TEST"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameDensityEndGreenHoldsForEveryActualCoverTest
