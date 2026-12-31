import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryEndReferenceBootstrapOnItsSamePhysicalChart
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDShiftedRegularScalarHasItsActualSourceTensorAndOrderedReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryEndReturnsTheSameHighScalarOnItsActualWindow

universe u

open private exists_constant_val_model_vector from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

private theorem actual_weak_end_pair :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
      ∀ (e : Bool) (a : P) (Uend : Set P), IsOpen Uend → a ∈ Uend → Uend ⊆ region e →
          ∀ (Aref : ASDConfiguration.SmoothSU2Connection E), Aref.val.val = S.reference.val.val →
          let V := Model 4;
          let Mat := Matrix (Fin 4) (Fin 4) ℝ;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad);
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let vol := (volume : Measure V);
          let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
          ∃ (Read : P → Z →L[ℝ] H) (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V),
            let coord := fun x : V => c a + L x;
            let qMap := fun x : V => c.symm (coord x);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x);
            let phys := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x));
            let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
            IsOpen Uhat ∧ 0 ∈ Uhat ∧ IsCompact (closure Uhat) ∧
            closure Uhat ⊆ coord ⁻¹' U ∩ box ∧ IsOpen Ω ∧ Ω ⊆ Uend ∧
            ContDiffOn ℝ ∞ ρ Uhat ∧ (∀ x ∈ Uhat, 0 < ρ x) ∧
            (∀ q ∈ region e, Isometry (Read q)) ∧
            (∀ q ∈ region e, ∀ v : Tensor,
              Read q (val v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) ∧
            Measure.map qMap phys = μ.restrict Ω ∧
            ∃ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad)
              (zero : V → ad →L[ℝ] ad) (Dread : V → H →L[ℝ] ad),
              ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, (gram x).PosDef) ∧ gram 0 = 1 ∧
              (∀ i, ContDiffOn ℝ ∞ (lower i) Uhat) ∧ ContDiffOn ℝ ∞ zero Uhat ∧
              (∀ x ∈ Uhat, Isometry (Dread x)) ∧
              (∀ v : H, @Measurable V ad (borel V) (borel ad) (Uhat.indicator (fun x => Dread x v))) ∧
              (∀ x ∈ Uhat, ∀ v : Tensor,
                Dread x (Read (qMap x) (val v (qMap x))) = R (read0 v (coord x))) ∧
              let Pstar := fun (v : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4,
                  ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
                    fderiv ℝ (fun y => fderiv ℝ v y (d j)) x (d i)) +
                (∑ i : Fin 4, lower i x (fderiv ℝ v x (d i))) + zero x (v x);
              (∀ v : Tensor, CovariantSobolev.SmoothTensor ad v → ∀ x ∈ Uhat,
                Pstar (fun y => R (read0 v (coord y))) x = R (read0 (T v) (coord x))) ∧
              ∀ (shift : ℝ) (hShift : 0 ≤ shift),
                let tail := {q : P | q ∈ region e ∧ 1 + shift < readTime e q};
                ∃ f : OpenPartialHomeomorph P P,
                  f.source = region e ∧ f.target = tail ∧
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
                  (∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
                    g.tensor q v v' = g.tensor (f q)
                      (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) ∧
                  (∀ (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
                    (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                    f (ASDGeometry.endPoint G e z hz) =
                      ASDGeometry.endPoint G e (originalCylinderTimeShift shift hShift z)
                        (original_actual_end_time_shift_preserves_complement G e z hz shift hShift)) ∧
                  let push : P → P := by classical exact (region e).piecewise f id;
                  let target := {q : P | q ∈ tail ∧ f.symm q ∈ Ω};
                  let targetWhole := {q : P | q ∈ tail ∧ f.symm q ∈ Uend};
                  MeasurePreserving push (μ.restrict Ω) (μ.restrict target) ∧
                  IsOpen targetWhole ∧
                  ∀ (u b : Lp Z 2 μ),
                    (∀ v : Tensor, Test targetWhole v →
                      (∫ q : P, inner ℝ (u q) (val (T v) q) ∂(μ.restrict targetWhole)) =
                        ∫ q : P, inner ℝ (b q) (val v q) ∂(μ.restrict targetWhole)) →
                    ∃ uG fG : Lp ad 2 phys,
                      (fun x : V => uG x) =ᵐ[phys]
                        (fun x => Dread x (Read (f (qMap x)) (u (f (qMap x))))) ∧
                      (fun x : V => fG x) =ᵐ[phys]
                        (fun x => Dread x (Read (f (qMap x)) (b (f (qMap x))))) ∧
                      ∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
                        (∫ x : V, inner ℝ (uG x) (Pstar v x) ∂phys) =
                          ∫ x : V, inner ℝ (fG x) (v x) ∂phys
:= by
  classical
  intro K disk ν omega S G P E J g Dref μ ad endMap hGeom reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpenReg hRegion hTime Z H I Tensor val dref T Test
    e a Uend hUendOpen haUend hUendSub Aref hAref
    V Mat W0 c U read0 d vol box
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨p0, hp0, _, _⟩ := (hRegion e a).mp (hUendSub haUend)
  have hTransport := KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart.the_same_original_reference_weak_pair_pulls_back_to_each_actual_end_chart
    S hGeom reducible hRegular hFrames region readTime hOpenReg hRegion hTime e
  obtain ⟨_, Read, _, _, _, hReadIso, hReadVal, _⟩ := hTransport 0 le_rfl p0 hp0
  obtain ⟨L,R,Uhat,hUhat,h0,hCompact,hInside,hΩ,hΩUend,hρ,hρpos,hMap,
    gram,lower,zero,Dread,hGram,hGramP,hGram0,hLower,hZero,hDreadIso,hDreadMeas,hDreadVal,hOp,
    _,_,_,_,_,_,_,_,hChartPair⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDTransportedEndReferenceWeakPairHasItsActualOrdinaryHighChart.the_same_transported_original_end_pair_has_the_regular_chart_and_the_exact_higher_return S hGeom reducible hRegular hFrames
      region readTime hOpenReg hRegion hTime e a Uend hUendOpen haUend hUendSub Read hReadIso hReadVal Aref hAref
  refine ⟨Read,L,R,Uhat,hUhat,h0,hCompact,hInside,hΩ,hΩUend,hρ,hρpos,hReadIso,hReadVal,hMap,
    gram,lower,zero,Dread,hGram,hGramP,hGram0,hLower,hZero,hDreadIso,hDreadMeas,hDreadVal,hOp,?_⟩
  let coord := fun x : V => c a + L x
  let qMap := fun x : V => c.symm (coord x)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x)
  let phys := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x))
  let Ω := c.source ∩ c ⁻¹' (coord '' Uhat)
  intro shift hShift tail
  obtain ⟨f,ReadShift,hSrc,hTgt,hForward,_,hReadShift,hPairShift⟩ := hTransport shift hShift p0 hp0
  have hSameRead (q : P) (hq : q ∈ region e) (x : Z) : ReadShift q x = Read q x := by
    obtain ⟨b,hb⟩ := exists_constant_val_model_vector E J g x
    let v : Tensor := fun q =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q b)
    have hv : val v q = x := by simpa only [val, v, ad] using hb q
    rw [← hv, hReadShift q hq v, hReadVal q hq v]
  obtain ⟨fIso,hIsoSrc,_,hfs,hfis,hgm,hIsoForward,_⟩ :=
    original_actual_whole_end_has_smooth_partial_time_isometry G ν S.metricData hGeom.metric
      e (region e) (hOpenReg e) (hRegion e) p0 hp0 shift hShift
  have hEq : EqOn f fIso (region e) := by
    intro q hq
    obtain ⟨z,hz,ht,rfl⟩ := (hRegion e q).mp hq
    rw [hForward z ht hz,hIsoForward z ht hz]
  have hIsoTarget : fIso.target = f.target := by
    ext q
    constructor
    · intro hq
      have hSourceQ : fIso.symm q ∈ region e := hIsoSrc ▸ fIso.map_target hq
      have h := hEq hSourceQ
      rw [fIso.right_inv hq] at h
      rw [← h]
      exact f.map_source (hSrc.symm ▸ hSourceQ)
    · intro hq
      have hSourceQ : f.symm q ∈ region e := hSrc ▸ f.map_target hq
      have h := hEq hSourceQ
      rw [f.right_inv hq] at h
      rw [h]
      exact fIso.map_source (hIsoSrc.symm ▸ hSourceQ)
  have hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source := by
    rw [hSrc] at ⊢
    rw [hIsoSrc] at hfs
    exact hfs.congr hEq
  have hfi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target := by
    rw [hIsoTarget] at hfis
    apply hfis.congr
    intro q hq
    have hSourceQ : f.symm q ∈ region e := hSrc ▸ f.map_target hq
    have h := hEq hSourceQ
    rw [f.right_inv hq] at h
    exact ((congrArg (fun y : P => fIso.symm y) h).trans
      (fIso.left_inv (hIsoSrc.symm ▸ hSourceQ))).symm
  have hMetric (q : P) (hq : q ∈ region e) (v v' : TangentSpace (𝓡 4) q) :
      g.tensor q v v' = g.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v') := by
    have hEvent : (f : P → P) =ᶠ[𝓝 q] fIso := by
      filter_upwards [(hOpenReg e).mem_nhds hq] with z hz
      exact hEq hz
    rw [hEvent.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4), hEq hq]
    exact hgm q hq v v'
  have hFreg : MapsTo f (region e) (region e) := by
    intro q hq
    have hqTarget := f.map_source (hSrc.symm ▸ hq)
    rw [hTgt] at hqTarget
    exact hqTarget.1
  have hPush := (hPairShift Ω hΩ (hΩUend.trans hUendSub)).1
  let targetWhole : Set P := {q : P | q ∈ tail ∧ f.symm q ∈ Uend}
  have hTargetOpen : IsOpen targetWhole := by
    change IsOpen (tail ∩ f.symm ⁻¹' Uend)
    have hTail : f.target = tail := hTgt
    rw [← hTail]
    exact f.isOpen_inter_preimage_symm hUendOpen
  refine ⟨f,hSrc,hTgt,hf,hfi,hMetric,hForward,hPush,hTargetOpen,?_⟩
  intro u b hWeak
  obtain ⟨u₀,f₀,hu₀,hf₀,_,_,hEqShift⟩ :=
    (hPairShift Uend hUendOpen hUendSub).2.2.2 u b hWeak
  have hEq0 (v : Tensor) (hv : Test Uend v) :
      (∫ q : P, inner ℝ (u₀ q) (Read q (val (T v) q)) ∂(μ.restrict Uend)) =
        ∫ q : P, inner ℝ (f₀ q) (Read q (val v q)) ∂(μ.restrict Uend) := by
    have hSame (A : Tensor) (x : Lp H 2 (μ.restrict Uend)) :
        (fun q : P => inner ℝ (x q) (ReadShift q (val A q))) =ᵐ[μ.restrict Uend]
          fun q => inner ℝ (x q) (Read q (val A q)) := by
      filter_upwards [ae_restrict_mem hUendOpen.measurableSet] with q hq
      rw [hSameRead q (hUendSub hq)]
    rw [← integral_congr_ae (hSame (T v) u₀), ← integral_congr_ae (hSame v f₀)]
    exact hEqShift v hv
  obtain ⟨uG,fG,hu,hf,_,_,hGreen,_⟩ := hChartPair u₀ f₀ hEq0
  have hQcont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp
      (continuous_const.add L.continuous).continuousOn
      (fun z hz => ((hInside (subset_closure hz)).1).1)
  have hQmeas : AEMeasurable qMap phys :=
    (hQcont.aemeasurable hUhat.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hAE : ∀ᵐ z ∂phys, z ∈ Uhat :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hUhat.measurableSet)
  have hIn (z : V) (hz : z ∈ Uhat) : qMap z ∈ Ω := by
    have hzTarget : coord z ∈ c.target := ((hInside (subset_closure hz)).1).1
    refine ⟨c.map_target hzTarget,z,hz,?_⟩
    exact (c.right_inv hzTarget).symm
  have hLift (x : Lp Z 2 μ) (x₀ : Lp H 2 (μ.restrict Uend)) (v : Lp ad 2 phys)
      (hx : (fun q : P => x₀ q) =ᵐ[μ.restrict Uend] fun q => ReadShift (f q) (x (f q)))
      (hv : (fun z : V => v z) =ᵐ[phys] fun z => Dread z (x₀ (qMap z))) :
      (fun z : V => v z) =ᵐ[phys] fun z => Dread z (Read (f (qMap z)) (x (f (qMap z)))) := by
    have hxMap := (ae_mono (Measure.restrict_mono hΩUend le_rfl)) hx
    have hxComp := ae_eq_comp hQmeas (hMap.symm ▸ hxMap)
    filter_upwards [hAE,hv,hxComp] with z hz hV hX
    change x₀ (qMap z) = ReadShift (f (qMap z)) (x (f (qMap z))) at hX
    rw [hV,hX,hSameRead _ (hFreg (hUendSub (hΩUend (hIn z hz))))]
  exact ⟨uG,fG,hLift u u₀ uG hu₀ hu,hLift b f₀ fG hf₀ hf,hGreen⟩

open private transport_weak_slots ordered_sum_le_card_mul ordered_slot_count_pos from
  KnotHolonomy.ProofExecution20261113.OriginalASDShiftedRegularScalarHasItsActualSourceTensorAndOrderedReadout
open private smooth_cutoff_div_weight ordered_sum_square_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighChartReturnsAllNativeSlotsToItsActualShiftedEnd

private theorem inverse_agrees_on_target {P : Type*} [TopologicalSpace P]
    (f g : OpenPartialHomeomorph P P) (region tail : Set P)
    (hfs : f.source = region) (hgs : g.source = region)
    (hft : f.target = tail)
    (hfg : EqOn f g region) : EqOn f.symm g.symm tail := by
  intro q hq
  have hfq : q ∈ f.target := hft.symm ▸ hq
  have hpf : f.symm q ∈ f.source := f.map_target hfq
  have hpg : f.symm q ∈ g.source := hgs.symm ▸ (hfs ▸ hpf)
  have heq := hfg (hfs ▸ hpf)
  rw [f.right_inv hfq] at heq
  exact (g.left_inv hpg).symm.trans (congrArg (fun p => g.symm p) heq.symm)

private theorem restrict_slot_energy_mono {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    {μ : Measure M} {s t : Set M} (hst : s ⊆ t) (v : Lp F 2 μ) :
    (∫ q in s, ‖v q‖ ^ 2 ∂μ) ≤ ∫ q in t, ‖v q‖ ^ 2 ∂μ := by
  have hv : Integrable (fun q => ‖v q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  exact integral_mono_measure (Measure.restrict_mono hst le_rfl)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (hv.mono_measure Measure.restrict_le_self)

private theorem affine_volume (x : Model 4) (L : Model 4 ≃L[ℝ] Model 4) :
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    0 < jac ∧ Measure.map (fun z => x + L z) (volume : Measure (Model 4)) =
      ENNReal.ofReal (jac⁻¹) • volume := by
  intro jac
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨abs_pos.mpr hdet, ?_⟩
  have hlin : Measure.map L (volume : Measure (Model 4)) =
      ENNReal.ofReal (jac⁻¹) • volume := by
    change Measure.map (L.toLinearEquiv.toLinearMap : Model 4 → Model 4)
      (volume : Measure (Model 4)) = ENNReal.ofReal (jac⁻¹) • volume
    simpa only [jac, abs_inv] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Model 4)) hdet
  have hadd : Measurable (fun y : Model 4 => x + y) := measurable_const.add measurable_id
  rw [show (fun z => x + L z) = (fun y => x + y) ∘ L from rfl, ← Measure.map_map hadd L.continuous.measurable,
    hlin, Measure.map_smul _ hadd.aemeasurable, MeasureTheory.map_add_left_eq_self]

private theorem equal_seeds_of_zero_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (k : ℕ) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    S.GeometryConditions →
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace S.measure 0 k)),
      (X : Set (ASDDomains.JetSpace S.measure 0 k)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 k →
      ∀ a b : X, ((fun q : P => a.val.ofLp 0 q) =ᵐ[S.measure] fun q => b.val.ofLp 0 q) → a = b := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hGeom X hX a b hRead
  let Y := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 0 k
  let aY : Y := ⟨a.val, hX ▸ a.property⟩
  let bY : Y := ⟨b.val, hX ▸ b.property⟩
  have h :=
    AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 k hGeom.volume
  have hY : aY = bY := h (Lp.ext hRead)
  apply Subtype.ext
  exact congrArg (fun v : Y => v.val) hY

theorem the_same_original_scalar_returns_with_all_high_jets_on_a_shifted_regular_window :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    S.EndWeightConditions reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
      ∀ (e : Bool) (a : P) (Uend : Set P), IsOpen Uend → a ∈ Uend → Uend ⊆ region e →
          ∀ (ATime : Set ℝ), MeasurableSet ATime →
          (∀ q ∈ Uend, readTime e q ∈ ATime) →
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (readTime e) Uend →
          let V := Model 4;
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            let s := S.order;
            let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
            let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
            let C2 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 2;
            let C0 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 0;
            let jet2 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 2;
            let jet0 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 0;
            4 ≤ s →
            ∀ (XA : Submodule ℝ (Jet 1 s)), (XA : Set (Jet 1 s)) = Native 1 s →
            ∀ (A : ASDAdjoint.CovariantTensor E 1) (aH : XA)
              (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
              CovariantSobolev.SmoothTensor ad A →
              (∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout
                  (V := AdjV) (p := 1) ad g q ASDDomains.coefficientBasis (A q) = S.weight q • aH.val.ofLp 0 q) →
            ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
              (∀ j, (X j : Set (Jet 0 j)) = Native 0 j) →
              ∀ (L₀ Nref : X 2 →L[ℝ] X 0),
                (∀ (u : C2) (x : X 2), x.val = jet2 u →
                  let U := fun q => S.weight q • u.val.val q;
                  ∃ v : C0, v.val.val = (fun q => (S.weight q)⁻¹ • dref U q) ∧
                    (Nref x).val = jet0 v) →
                (∀ (u : C2) (x : X 2), x.val = jet2 u →
                  let U := fun q => S.weight q • u.val.val q;
                  let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA U;
                  (fun q => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
                    val (fun q => (S.weight q)⁻¹ • (actual q - dref U q))) →
                ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V) (radius : ℝ),
                  let coord := fun z : V => c a + L z;
                  let qMap := fun z : V => c.symm (coord z);
                  let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
                  IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ closure Uhat ⊆ coord ⁻¹' U ∩ box ∧
                  IsOpen Ω ∧ Ω ⊆ Uend ∧
                  0 < radius ∧ Metric.closedBall (0 : V) radius ⊆ Uhat ∧
                  let ball := Metric.ball (0 : V) radius;
                  ∀ (Q : Set V), IsCompact Q → Q ⊆ ball →
                    ∀ (β : P → ℝ) (χ : V → ℝ), Measurable β →
                      (∀ q ∉ qMap '' Q, β q = 0) →
                      ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
                      (∀ z ∈ ball, χ z = β (qMap z)) →
                    ∃ D : ℝ, 0 < D ∧
                      ∀ (shift : ℝ) (hShift : 0 ≤ shift),
                        let tail := {q : P | q ∈ region e ∧ 1 + shift < readTime e q};
                        ∃ f : OpenPartialHomeomorph P P,
                          f.source = region e ∧ f.target = tail ∧
                          (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                            (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                            f (ASDGeometry.endPoint G e z hz) =
                              ASDGeometry.endPoint G e (originalCylinderTimeShift shift hShift z)
                                (original_actual_end_time_shift_preserves_complement G e z hz shift hShift)) ∧
                          let target := {q : P | q ∈ tail ∧ f.symm q ∈ Ω};
                          let targetWhole := {q : P | q ∈ tail ∧ f.symm q ∈ Uend};
                          let strip := {q : P | q ∈ tail ∧ readTime e q - shift ∈ ATime};
                          let α : P → ℝ := by classical exact tail.piecewise (β ∘ f.symm) 0;
                          target ⊆ strip ∧ IsOpen targetWhole ∧
                          ∀ (x : X 2) (y : X (s - 1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                            (∀ v : Tensor, Test targetWhole v →
                              (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict targetWhole)) =
                                ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val v q) ∂(μ.restrict targetWhole)) →
                            ∃ moved : X (s + 1),
                              (fun q : P => moved.val.ofLp 0 q) =ᵐ[μ]
                                (fun q => α q • x.val.ofLp 0 q) ∧
                              (∀ j : Fin (s + 1 + 1), ∀ᵐ q ∂μ,
                                q ∉ strip → moved.val.ofLp j q = 0) ∧
                              ‖moved‖ ^ 2 ≤ D *
                                ((∑ i : Fin 3, ∫ q in strip, ‖x.val.ofLp i q‖ ^ 2 ∂μ) +
                                  (∑ i : Fin (s - 1 + 1), ∫ q in strip, ‖y.val.ofLp i q‖ ^ 2 ∂μ)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Dref μ ad endMap hGeom reducible hRegular hWeights
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpenReg hRegion hTime Z H I Tensor val dref T Test
    e a Uend hUendOpen haUend hUendSub ATime hATime hUTime hTimeSmooth
    V c U W0 box s Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hASmooth hARead
    X hX L₀ Nref hNativeRef hNativeDiff
  obtain ⟨Read, L, R, Uhat, hUhat, hCenter, hCompact, hInside, hΩOpen, hΩUend,
    hρSmooth, hρPos, hReadIso, hReadActual, hPhysMap,
    gramStar, lowerStar, zeroStar, Dread, hGramStar, hGramStarPos, _hGramStarZero,
    hLowerStar, hZeroStar, hDreadIso, hDreadMeas, hDreadActual, hPstar, hShiftPair⟩ :=
    actual_weak_end_pair S hGeom reducible hRegular hFrames region readTime hOpenReg hRegion hTime
      e a Uend hUendOpen haUend hUendSub S.reference rfl
  let coord := fun z : V => c a + L z
  let qMap := fun z : V => c.symm (coord z)
  let Ω := c.source ∩ c ⁻¹' (coord '' Uhat)
  let vol : Measure V := volume
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let ρ := fun z : V => jac * AdjointCoordinateDensity.density G g a (coord z)
  let phys := (vol.restrict Uhat).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hCoordTarget (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target :=
    ((hInside (subset_closure hz)).1).1
  have hImageΩ (z : V) (hz : z ∈ Uhat) : qMap z ∈ Ω := by
    have hTarget := hCoordTarget z hz
    exact ⟨c.map_target hTarget, z, hz, (c.right_inv hTarget).symm⟩
  have hQSmooth : ContMDiffOn 𝓘(ℝ, V) (𝓡 4) ∞ qMap Uhat := by
    have hCoord : ContDiff ℝ ∞ coord :=
      contDiff_const.add L.toContinuousLinearMap.contDiff
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 4) a).comp hCoord.contMDiff.contMDiffOn hCoordTarget
  have hTimeChart : ContDiffOn ℝ ∞ (fun z => readTime e (qMap z)) Uhat :=
    (hTimeSmooth.comp hQSmooth (fun z hz => hΩUend (hImageΩ z hz))).contDiffOn
  have hWeightUniv : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.weight (univ : Set P) :=
    hWeights.1.1.contMDiffOn
  have hWeightChart : ContDiffOn ℝ ∞ (fun z => S.weight (qMap z)) Uhat :=
    (hWeightUniv.comp hQSmooth (fun _ _ => mem_univ _)).contDiffOn
  have hWeightPos (q : P) : 0 < S.weight q := (hWeights.1.2.1 q).1
  have hJac : 0 < jac := (affine_volume (c a) L).1
  have hCoordMap : Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol :=
    (affine_volume (c a) L).2
  obtain ⟨Uwide, gV, conn, bracket, _, hWide, _, _, hGramPos, hMetric, hConn,
    hBracket, _, hBrFormula, hConnFormula⟩ :=
    OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients.the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients
      S hGeom a L Uhat hUhat hCompact (fun _ hz => (hInside hz).1)
  have hSubWide : Uhat ⊆ Uwide := subset_closure.trans hWide
  have hBootstrap :=
    OriginalASDOrdinaryEndReferenceBootstrapOnItsSamePhysicalChart.the_same_actual_low_scalar_solution_has_high_order_jets_on_the_translated_regular_interior
      S hGeom reducible hRegular hFrames region readTime hOpenReg hRegion hTime
      e a Uend hUendOpen haUend hUendSub L R Uhat hUhat hCenter hInside hΩOpen hΩUend
      hρSmooth hρPos hPhysMap hTimeChart gV conn bracket
      (fun z hz => hGramPos z (hSubWide hz)) (fun z hz => hMetric z (hSubWide hz))
      (fun i => (hConn i).mono hSubWide) (hBracket.mono hSubWide)
      (fun z hz => hBrFormula z (hSubWide hz))
      (fun v hv z hz => hConnFormula v hv z (hSubWide hz))
      gramStar lowerStar zeroStar hGramStar hGramStarPos hLowerStar hZeroStar hPstar
      hs XA hXA A aH DA hASmooth hARead X hX L₀ Nref hNativeRef hNativeDiff
  obtain ⟨ε, hε, hεUhat⟩ := Metric.isOpen_iff.mp hUhat 0 hCenter
  let rMax := ε / 2
  have hRMax : 0 < rMax := half_pos hε
  have hClosedMax : Metric.closedBall (0 : V) rMax ⊆ Uhat :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεUhat
  obtain ⟨radius, Dhigh, hRad, hRadMax, hDhigh, hGain⟩ := hBootstrap rMax hRMax hClosedMax
  have hClosedUhat : Metric.closedBall (0 : V) radius ⊆ Uhat :=
    (Metric.closedBall_subset_closedBall hRadMax).trans hClosedMax
  have hClosedBox : Metric.closedBall (0 : V) radius ⊆ box :=
    fun z hz => (hInside (subset_closure (hClosedUhat hz))).2
  have hClosedChart : coord '' Metric.closedBall (0 : V) radius ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hInside (subset_closure (hClosedUhat hz))).1
  have hB1541 :=
    OriginalASDShiftedRegularScalarHasItsActualSourceTensorAndOrderedReadout.the_same_original_high_scalar_supplies_the_shifted_native_strip_window
      S hGeom (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2)
      (fun a => (hFrames a).2.1) reducible hWeights region readTime hOpenReg hRegion hTime
  obtain ⟨cyl, hCylPoint, _hCylTime, _hCylMeasure, hWindow⟩ := hB1541
  obtain ⟨p0, hp0, _, _⟩ := (hRegion e a).mp (hUendSub haUend)
  refine ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRad, hClosedUhat, ?_⟩
  intro ball Q hQ hQBall β χ hβ hβSupp hχ hχSupp hχβ
  let flat := vol.restrict ball
  have hBallOpen : IsOpen ball := Metric.isOpen_ball
  have hBallUhat : ball ⊆ Uhat := Metric.ball_subset_closedBall.trans hClosedUhat
  have hBallTime : qMap '' ball ⊆ {q : P | q ∈ region e ∧ readTime e q ∈ ATime} := by
    rintro _ ⟨z, hz, rfl⟩
    have hIn := hΩUend (hImageΩ z (hBallUhat hz))
    exact ⟨hUendSub hIn, hUTime _ hIn⟩
  have hBallWeight : ContDiffOn ℝ ∞ (fun z => S.weight (qMap z)) ball :=
    hWeightChart.mono hBallUhat
  let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0
  let AF := EuclideanSpace ℝ (Fin (Fintype.card I0))
  let Ra : W0 ≃ₗᵢ[ℝ] AF := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I0)
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad))
  let lith := (stdOrthonormalBasis ℝ ad).repr
  let rankZeroIndex : Fin ASDDomains.coefficientDimension ≃ I0 :=
    { toFun := fun j => (Fin.elim0, j)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := by
        intro j
        apply Prod.ext
        · exact Subsingleton.elim _ _
        · rfl }
  let slotIso : F ≃ₗᵢ[ℝ] W0 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex
  let restore : F ≃ₗᵢ[ℝ] F := (slotIso.trans (R.trans lith)).symm
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad)
  let βref := fun q : P => β q / S.weight q
  let χref := fun z : V => χ z / S.weight (qMap z)
  have hβref : Measurable βref := hβ.div hWeights.1.1.continuous.measurable
  have hβrefSupp (q : P) (hq : q ∉ c.symm '' (coord '' Q)) : βref q = 0 := by
    rw [Set.image_image] at hq
    simp only [βref, hβSupp q hq, zero_div]
  obtain ⟨hχref, hχrefSupp⟩ :=
    smooth_cutoff_div_weight Metric.isOpen_ball hQ hQBall hχ hχSupp
      hBallWeight (fun z _ => hWeightPos (qMap z))
  have hχrefβref (z : V) (hz : z ∈ ball) : χref z = βref (qMap z) := by
    exact congrArg (fun r : ℝ => r / S.weight (qMap z)) (hχβ z hz)
  let k := s + 1
  obtain ⟨Qref, _hQref, _hQQref, _hQrefBall, C, hC, hSeedRef⟩ :=
    OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch.the_same_cutoff_regular_high_scalar_solution_returns_its_actual_native_patch
      S hGeom (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2)
      a L Ra radius hRad hJac hCoordMap hClosedBox hClosedChart hBallWeight
      Q hQ hQBall βref χref hβref hβrefSupp hχref hχrefSupp hχrefβref k (X k) (hX k)
  let WordSlots := Σ j : Fin (k + 1), Fin j.val → Fin 4
  let count := (Fintype.card WordSlots : ℝ)
  have hCount : 0 < count := ordered_slot_count_pos k
  let D := (C ^ 2 * count) * (count * Dhigh)
  have hD : 0 < D := mul_pos (mul_pos (pow_pos hC _) hCount) (mul_pos hCount hDhigh)
  refine ⟨D, hD, ?_⟩
  intro shift hShift tail
  obtain ⟨f, hSource, hTarget, hFSmooth, hFInvSmooth, hFMetric, hForward, hPush, hTargetOpen, hPair⟩ :=
    hShiftPair shift hShift
  obtain ⟨fReturn, hRSource, hRTarget, _hRSmooth, _hRInvSmooth, _hRMetric,
    hRCylShift, hRTimeWeight, hRRest⟩ := hWindow e shift hShift p0 hp0
  obtain ⟨ReadReturn, _hRInjective, hReadReturnActual, hReturnChart⟩ := hRRest.2.2.2
  have hSameShift : EqOn fReturn f (region e) := by
    intro q hq
    let w := (cyl e).symm ⟨q, hq⟩
    have hqCyl : (cyl e w).val = q :=
      congrArg Subtype.val ((cyl e).apply_symm_apply ⟨q, hq⟩)
    have hwTime : (1 : ℝ) < w.2.val := Set.mem_Ioi.mp w.2.property
    let p : UnitS3 × Completion.PositiveTime :=
      (w.1.val, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) hwTime⟩)
    have hpoint : (((cyl e w).val : P).val : Completion.Ambient disk) = endMap e p :=
      hCylPoint e w
    have hp : endMap e p ∉ Set.range (Completion.surfaceMap disk) := by
      rw [← hpoint]
      exact (cyl e w).val.property
    have hpCyl : ASDGeometry.endPoint G e p hp = (cyl e w).val :=
      Subtype.ext hpoint.symm
    let wShift : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e) ×
        ↥(Set.Ioi (1 : ℝ)) := (w.1, ⟨w.2.val + shift,
      lt_of_lt_of_le w.2.property (le_add_of_nonneg_right hShift)⟩)
    have hpShiftCyl :
        ASDGeometry.endPoint G e (originalCylinderTimeShift shift hShift p)
          (original_actual_end_time_shift_preserves_complement G e p hp shift hShift) =
            (cyl e wShift).val := by
      apply Subtype.ext
      exact (hCylPoint e wShift).symm
    calc
      fReturn q = fReturn (cyl e w).val := congrArg fReturn hqCyl.symm
      _ = (cyl e wShift).val := hRCylShift w
      _ = f (ASDGeometry.endPoint G e p hp) :=
        hpShiftCyl.symm.trans (hForward p hwTime hp).symm
      _ = f q := congrArg f (hpCyl.trans hqCyl)
  have hSameInv : EqOn fReturn.symm f.symm tail :=
    inverse_agrees_on_target fReturn f (region e) tail hRSource hSource hRTarget hSameShift
  have hSameRead (q : P) (hq : q ∈ region e) (z : Z) : ReadReturn q z = Read q z := by
    obtain ⟨b, hb⟩ := exists_constant_val_model_vector E J g z
    let v : Tensor := fun p =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) p).symmL ℝ p b)
    have hv : val v q = z := by simpa only [val, v, ad] using hb q
    rw [← hv, hReadReturnActual q hq v, hReadActual q hq v]
  refine ⟨f, hSource, hTarget, hForward, ?_⟩
  intro target targetWhole strip α
  have hTargetStrip : target ⊆ strip := by
    intro q hq
    have hpre := hΩUend hq.2
    have hpreReg := hUendSub hpre
    have hqEq : fReturn (f.symm q) = q :=
      (hSameShift hpreReg).trans (f.right_inv (hTarget.symm ▸ hq.1))
    have hTimeEq := (hRTimeWeight (f.symm q) hpreReg).1
    rw [hqEq] at hTimeEq
    have hAdjusted : readTime e q - shift = readTime e (f.symm q) := by linarith
    exact ⟨hq.1, hAdjusted.symm ▸ hUTime _ hpre⟩
  refine ⟨hTargetStrip, hTargetOpen, ?_⟩
  have hReadCompatible (z : V) (hz : z ∈ ball) (v : Tensor) :
      Dread z (ReadReturn (qMap z) (val v (qMap z))) = R (read0 v (coord z)) := by
    have hzU := hBallUhat hz
    have hq := hUendSub (hΩUend (hImageΩ z hzU))
    rw [hSameRead _ hq]
    exact hDreadActual z hzU v
  have hαTail (q : P) (hq : q ∈ tail) : α q = β (fReturn.symm q) := by
    change tail.piecewise (β ∘ f.symm) 0 q = _
    rw [Set.piecewise_eq_of_mem _ _ _ hq, Function.comp_apply, hSameInv hq]
  have hαOff (q : P) (hq : q ∉ tail) : α q = 0 :=
    Set.piecewise_eq_of_notMem _ _ _ hq
  obtain ⟨Qret, _hQret, _hQQret, _hQretW, _Dsum, _Dslot, _hDsum, _hDslot, hApply⟩ :=
    hReturnChart a L R Ra restore Dread radius hRad hJac hCoordMap hClosedBox hClosedChart
      hBallWeight hReadCompatible ATime hATime hBallTime Q hQ hQBall β χ hβ hβSupp hχ hχSupp
      hχβ α hαTail hαOff k (X k) (hX k)
  have hDensityMeas :
      AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (vol.restrict Uhat) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hρSmooth.continuousOn.aemeasurable hUhat.measurableSet)
  have hDensityNonzero : ∀ᵐ z ∂(vol.restrict Uhat), ENNReal.ofReal (ρ z) ≠ 0 := by
    filter_upwards [ae_restrict_mem hUhat.measurableSet] with z hz
    exact (ENNReal.ofReal_pos.mpr (hρPos z hz)).ne'
  have hFlatPhys : flat ≪ phys :=
    (Measure.restrict_mono hBallUhat le_rfl).absolutelyContinuous.trans
      (withDensity_absolutelyContinuous' hDensityMeas hDensityNonzero)
  intro x y hXY hWeakOriginal
  obtain ⟨uG, fG, huG, hfG, hGreen⟩ :=
    hPair (x.val.ofLp 0) ((Nref x).val.ofLp 0) hWeakOriginal
  obtain ⟨jets, hJetsWeak, hJetsZero, hJetsEnergy⟩ :=
    hGain shift hShift f Read Dread hSource hTarget hFSmooth hFInvSmooth hFMetric hForward
      hReadIso hReadActual hDreadIso hDreadMeas hDreadActual hPush x y hXY uG fG huG hfG hGreen
  have hHighZero : (fun z : V => jets [] z) =ᵐ[flat] fun z =>
      restore (lith (Dread z (ReadReturn (fReturn (qMap z)) (x.val.ofLp 0 (fReturn (qMap z)))))) := by
    filter_upwards [hJetsZero, hFlatPhys.ae_eq huG, ae_restrict_mem hBallOpen.measurableSet]
      with z hz hUG hBall
    have hq := hUendSub (hΩUend (hImageΩ z (hBallUhat hBall)))
    have hSameTail : fReturn.target = tail := hRTarget
    have hqReturn : fReturn (qMap z) ∈ tail :=
      hSameTail ▸ fReturn.map_source (hRSource.symm ▸ hq)
    rw [hz, hUG, hSameRead _ hqReturn.1, hSameShift hq]
  obtain ⟨source, seed, moved, hSourceMem, _hSourceZero, hSourceRead, _hSourceEnergy,
    hSeedRead, hMovedNorm, hMovedRead, hReturnSupport, _hSeedSupport, hReturnSlotSupport,
    _hSlotEnergy, _hReturnSum, _hReturnBound⟩ :=
    hApply (x.val.ofLp 0) jets hHighZero hJetsWeak
  let changeBasis : F ≃ₗᵢ[ℝ] AF := restore.symm.trans (lith.symm.trans (R.symm.trans Ra))
  obtain ⟨out, hOutWeak, hOutNorm, hOut⟩ := transport_weak_slots changeBasis ball k jets hJetsWeak
  have hOutZero : (fun z : V => out [] z) =ᵐ[flat] fun z => Ra (read0 source (coord z)) := by
    filter_upwards [hOut [], hHighZero, ae_restrict_mem hBallOpen.measurableSet]
      with z hOutZ hJet hBall
    have hq := hUendSub (hΩUend (hImageΩ z (hBallUhat hBall)))
    have hPhysRead := hSourceRead (qMap z) hq
    have hLocalRead := hReadCompatible z hBall source
    rw [hOutZ, hJet, ← hPhysRead, hLocalRead]
    simp only [changeBasis, LinearIsometryEquiv.trans_apply, restore.symm_apply_apply]
    rw [lith.symm_apply_apply, R.symm_apply_apply]
  obtain ⟨referenceSeed, _, _, hReferenceNorm, _, hReferenceRead⟩ :=
    hSeedRef source hSourceMem out hOutZero hOutWeak
  have hReferenceZero : (fun q : P => referenceSeed.val.ofLp 0 q) =ᵐ[μ]
      fun q => β q • val source q := by
    refine hReferenceRead.trans (Eventually.of_forall fun q => ?_)
    have hCancel : βref q * S.weight q = β q :=
      div_mul_cancel₀ (β q) (hWeightPos q).ne'
    change val (fun p => (βref p * S.weight p) • source p) q = β q • val source q
    simp only [val, hCancel, map_smul]
  have hSeedEq : seed = referenceSeed :=
    equal_seeds_of_zero_read S k hGeom (X k) (hX k) seed referenceSeed (hSeedRead.trans hReferenceZero.symm)
  let targetEnergy :=
    (∑ i : Fin 3, ∫ q in target, ‖x.val.ofLp i q‖ ^ 2 ∂μ) +
      (∑ i : Fin (s - 1 + 1), ∫ q in target, ‖y.val.ofLp i q‖ ^ 2 ∂μ)
  let stripEnergy :=
    (∑ i : Fin 3, ∫ q in strip, ‖x.val.ofLp i q‖ ^ 2 ∂μ) +
      (∑ i : Fin (s - 1 + 1), ∫ q in strip, ‖y.val.ofLp i q‖ ^ 2 ∂μ)
  have hEnergyLe : targetEnergy ≤ stripEnergy := by
    apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _
    · exact restrict_slot_energy_mono hTargetStrip (x.val.ofLp i)
    · exact restrict_slot_energy_mono hTargetStrip (y.val.ofLp i)
  have hEachOut (word : List (Fin 4)) (hw : word.length ≤ k) :
      ‖out word‖ ^ 2 ≤ Dhigh * stripEnergy := by
    rw [hOutNorm]
    exact (hJetsEnergy word hw).trans (mul_le_mul_of_nonneg_left hEnergyLe hDhigh.le)
  have hSum : (∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖out (List.ofFn i)‖ ^ 2) ≤
      count * (Dhigh * stripEnergy) :=
    ordered_sum_le_card_mul (fun word => ‖out word‖ ^ 2) hEachOut
  have hEstimate : ‖moved‖ ^ 2 ≤ D * stripEnergy := by
    rw [hMovedNorm, hSeedEq]
    calc
      ‖referenceSeed‖ ^ 2 ≤ (C ^ 2 * count) *
          ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖out (List.ofFn i)‖ ^ 2 :=
        ordered_sum_square_bound k (fun _ i => ‖out (List.ofFn i)‖) C ‖referenceSeed‖
          (norm_nonneg _) hReferenceNorm
      _ ≤ (C ^ 2 * count) * (count * (Dhigh * stripEnergy)) :=
        mul_le_mul_of_nonneg_left hSum (mul_nonneg (sq_nonneg C) hCount.le)
      _ = D * stripEnergy := by simp only [D, mul_assoc]
  refine ⟨moved, hMovedRead, ?_, hEstimate⟩
  intro j
  filter_upwards [hReturnSlotSupport j] with q hq
  exact fun hn => hq (fun h => hn (hReturnSupport h))

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryEndReturnsTheSameHighScalarOnItsActualWindow
