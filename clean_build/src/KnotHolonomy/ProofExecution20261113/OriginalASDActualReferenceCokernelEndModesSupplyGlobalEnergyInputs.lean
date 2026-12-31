import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasBothActualPhysicalFourierTails
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceColorAndNativeSpeedAreJointlyMeasurable
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndColorPreservesActualCartanFluxAndSpeed
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanPairingControlsItsActualIncomingFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingFluxZeroGivesActualCartanCorrectedTemporalDecay
import KnotHolonomy.ProofExecution20261113.OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanCorrectedEndTailsGiveGlobalNativeEnergyInputs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualReferenceCokernelEndModesSupplyGlobalEnergyInputs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1397:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_95a00c654e4e_B1397_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



open OriginalASDSameReferenceCokernelHasBothActualPhysicalFourierTails
open OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative
open OriginalASDReferenceColorAndNativeSpeedAreJointlyMeasurable
open OriginalASDPhysicalEndColorPreservesActualCartanFluxAndSpeed
open OriginalASDReferenceCartanPairingControlsItsActualIncomingFlux
open OriginalASDIncomingFluxZeroGivesActualCartanCorrectedTemporalDecay
open OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2
open OriginalASDSameCartanCorrectedEndTailsGiveGlobalNativeEnergyInputs

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 360000 in
theorem the_same_reference_harmonic_field_and_zero_cartan_pairing_supply_the_actual_global_energy_inputs :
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions → S.BoundaryIsFlat →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp C 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let I := Set.Ioi (1 : ℝ);
      let Time := ↥I;
      let dt := (volume : Measure ℝ);
      let mt := dt.restrict I;
      let mtSub := dt.comap (Subtype.val : Time → ℝ);
      let V := lp (fun _ : ℕ => ℂ) 2;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let read := fun (e : Bool) (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
        (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
      let Opp := fun e : Bool => -κ e;
      let Test := fun ψ : ℝ → ℝ => ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        ∀ v : Tensor, CovariantSobolev.SmoothTensor ad v →
          ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v →
          (∀ᵐ q : P ∂μ, Δ v q 0 = 0) →
          MemLp (fun q : P => ‖φ q • v q 0‖) 2 μ →
        let color := FixedCone.referenceColor;
        ∀ hc : MemLp (fun _ : B false => color) 2 (μb false),
          let fR := hc.toLp (fun _ : B false => color);
          0 < ‖fR‖⁻¹ →
          readScalar false (b 0) = WithLp.toLp 2 (‖fR‖⁻¹ • fR,0) →
        ∀ ζ : Tensor,
          ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
            (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
          (∀ q ∈ region false, ∀ i : Fin 4,
            CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0) →
          (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧
            OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E false q
              (ζ q 0) = idColor.symm color) →
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q => if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
        let cR : Tensor := fun q => step false 2 q • ζ q;
        let β := ASDDomains.coefficientBasis;
        let zero := fun (T : Tensor) => CovariantSobolev.weightedJet ad g Dref.val β
          (fun _ => 1) T (0 : ℕ);
        let grad := fun (T : Tensor) => CovariantSobolev.weightedJet ad g Dref.val β
          (fun _ => 1) T (1 : ℕ);
        MemLp (zero cR) ∞ μ → MemLp (grad cR) 2 μ →
        (∀ q ∉ region false, Δ cR q 0 = 0) →
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          let q := ASDGeometry.endPoint G false z hz;
          Δ cR q 0 = (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ q 0) →
        (∫ q : P, inner ℝ (v q 0) (Δ cR q 0) ∂μ) = 0 →
        ∃ (c : ℝ) (speed : P → ℝ),
          let V₀ := v - c • cR;
          v = (fun q => V₀ q + c • (step false 2 q • ζ q)) ∧
          (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) ∧
          MemLp (zero V₀) 2 μ ∧
          (∀ q, 0 ≤ speed q) ∧ MemLp speed 2 μ ∧
          (∀ e (z : cyl) (hz : off e z), 3 < z.2.val →
            let q := ASDGeometry.endPoint G e z hz;
            speed q = ‖Dref.val (fun p => v p 0) q (ASDGeometry.endVector G e z hz (0,1))‖) ∧
          (∀ q, (∀ e, ¬ (q ∈ region e ∧ 3 < r e q)) → speed q = 0) ∧
          ∃ (cylRead : ∀ e, (B e × Time) ≃ₜ (region e : Set P))
            (uR : Lp V 2 mt) (a : ℂ),
            (∀ e (p : B e × Time),
              (((cylRead e p).val : P).val : Completion.Ambient disk) =
                ASDGeometry.openEndMap (d := disk) e
                  (p.1.val, ⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
            (∀ e (p : B e × Time), r e (cylRead e p).val = p.2.val) ∧
            (∀ e, Measure.map (fun z : B e × Time => (cylRead e z).val) ((μb e).prod mtSub) =
              μ.restrict (region e)) ∧
            let physR := fun t : ℝ => (Real.exp (Opp false * t) : ℂ) • uR t;
            (∀ᵐ t : Time ∂mtSub, ∀ᵐ x : B false ∂(μb false),
              let xy := WithLp.ofLp (readScalar false (physR t.val));
              let q := (cylRead false (x,t)).val;
              xy.1 x = read false q (v q 0) ∧ xy.2 x = 0) ∧
            (∀ᵐ t : ℝ ∂mt, b.repr (physR t) 0 = a) ∧
            a.im = 0 ∧ c = a.re / ‖fR‖ ∧
            readScalar false (a • b 0) = WithLp.toLp 2 (c • fR,0)


:= by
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
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ ad Adj Tan AdjMap TanMap
    hAdj hTan hGeom hFlat hReg region r hOpen hDisj hRegion hClock hClockMeas hν z₀
    Kb B μb EndR EndH H I Time dt mt mtSub V Tensor read Opp Test
    b freq readScalar ι TB hRot hι hPhysical hDiag γ hγ hδ hδγ hFreq0 hGap
    v hv hvOrb hHarm hWeighted color hc fR hfInv hb ζ hζ hζJet hζRead
    step cR β zero grad hRTop hRGrad hΔOff hΔTime hPairZero
  obtain ⟨cylRead,hCyl,hCylTime,hMap,u,_hWeightedRead,hPhysicalRead,_hTest,hTails⟩ :=
    the_same_original_reference_field_supplies_its_actual_two_reciprocal_fourier_tails
      S hAdj hTan hGeom hFlat hReg region r hOpen hDisj hRegion hClock hν z₀
      b freq readScalar ι TB hRot hι hPhysical hDiag γ hγ hδ hδγ hFreq0 hGap v hv hvOrb hHarm hWeighted
  let phys (e : Bool) (t : ℝ) : V := (Real.exp (Opp e * t) : ℂ) • u e t
  obtain ⟨tR,a,k,tailR,dTailR,htR,hSmallR,_hZeroR,hAffineR,hTailR,_hCoeffR,_hdCoeffR,
    hDerivR,_hBoundR,_hDBoundR,hMemTailR,hMemDTailR⟩ := hTails false
  obtain ⟨tC,aC,kC,tailC,dTailC,_htC,hSmallC,hZeroC,_hAffineC,hTailC,_hCoeffC,_hdCoeffC,
    hDerivC,_hBoundC,_hDBoundC,hMemTailC,hMemDTailC⟩ := hTails true
  obtain ⟨haC,hkC⟩ := hZeroC rfl
  run_tac liftM (recordBoundary "SAME_NATIVE_CHARTS_AND_BOTH_PHYSICAL_FOURIER_TAILS")

  let pos (t : Time) : Completion.PositiveTime :=
    ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩
  have hOff (e : Bool) (y : B e) (t : Time) : off e (y.val,pos t) := by
    change ASDGeometry.openEndMap (d := disk) e (y.val,pos t) ∉ Set.range (Completion.surfaceMap disk)
    rw [← hCyl e (y,t)]
    exact (cylRead e (y,t)).val.property
  let p (e : Bool) (y : B e) (t : Time) : P := ASDGeometry.endPoint G e (y.val,pos t) (hOff e y t)
  let τ (e : Bool) (y : B e) (t : Time) := ASDGeometry.endVector G e (y.val,pos t) (hOff e y t) (0,1)
  let F (e : Bool) (z : B e × ℝ) : C :=
    if ht : z.2 ∈ I then
      let q := p e z.1 ⟨z.2,ht⟩
      read e q (v q 0)
    else 0
  let dF (e : Bool) (z : B e × ℝ) : C :=
    if ht : z.2 ∈ I then
      let q := p e z.1 ⟨z.2,ht⟩
      read e q (Dref.val (fun x => v x 0) q (τ e z.1 ⟨z.2,ht⟩))
    else 0
  have hPoint (e : Bool) (y : B e) (t : Time) : p e y t = (cylRead e (y,t)).val :=
    Subtype.ext (hCyl e (y,t)).symm
  have hFValue (e : Bool) (y : B e) (t : Time) :
      F e (y,t.val) = read e (cylRead e (y,t)).val (v (cylRead e (y,t)).val 0) := by
    calc
      F e (y,t.val) = read e (p e y t) (v (p e y t) 0) := by
        obtain ⟨t,ht⟩ := t
        exact dite_eq_left ht
      _ = _ := by rw [hPoint]
  have hReadSub (e : Bool) : ∀ᵐ t : Time ∂mtSub, ∀ᵐ y : B e ∂(μb e),
      let xy := WithLp.ofLp (readScalar e (phys e t.val))
      xy.1 y = F e (y,t.val) ∧ xy.2 y = 0 := by
    filter_upwards [hPhysicalRead e] with t ht
    filter_upwards [ht] with y hy
    exact ⟨hy.1.trans (hFValue e y t).symm, hy.2⟩
  have hRegTime (e : Bool) :=
    the_same_original_physical_color_has_its_native_time_derivative_and_measured_local_envelope
      S hAdj hTan hGeom hFlat hReg region r hOpen hDisj hRegion hClock e hν (z₀ e)
      (ι e) (hι e) (cylRead e) (hCyl e) v hv hvOrb
  have hBorelTime (e : Bool) : StronglyMeasurable (F e) ∧ StronglyMeasurable (dF e) :=
    the_same_physical_reference_color_and_native_time_derivative_are_jointly_measurable
      S hAdj hTan hGeom hFlat hReg region r hOpen hDisj hRegion hClock e hν (z₀ e)
      (ι e) (hι e) (cylRead e) (hCyl e) v hv hvOrb
  obtain ⟨hNorms,σ,_hσOff,hσ,_hσPoint,hσIntegral⟩ :=
    the_same_native_end_time_derivative_has_its_actual_color_norm_and_cartan_pairing
      S region hRegion cylRead hCyl v ζ (fun q hq => (hζRead q hq).2)
  let slope (t : ℝ) : ℝ := ∫ y : B false, inner ℝ (dF false (y,t)) color ∂(μb false)
  have hSlope (t : Time) : slope t.val = ∫ y : B false, σ (cylRead false (y,t)).val ∂(μb false) :=
    (hσIntegral t).symm
  have hStepOff (q : P) (hq : q ∉ region false) : step false 2 q = 0 := by
    simp [step,hq]
  have hStepRead (z : cyl) (hz : off false z) (ht : 1 < z.2.val) :
      step false 2 (ASDGeometry.endPoint G false z hz) = Real.smoothTransition (z.2.val-2) := by
    have hq := (hRegion false (ASDGeometry.endPoint G false z hz)).2 ⟨z,hz,ht,rfl⟩
    simp [step,hq,hClock false z hz ht]
  obtain ⟨_hPairIntegrable,hFlux⟩ :=
    the_same_reference_cartan_pairing_equals_every_actual_incoming_cutoff_flux
      S hGeom hAdj hTan region r hOpen hDisj hRegion hClock cylRead hCyl hCylTime hMap
      ζ hζ hζJet (fun q hq => (hζRead q hq).1) (step false 2) hStepOff hStepRead
      hRGrad hΔOff hΔTime v hv hvOrb hHarm σ hσ slope hSlope
  let ρ (n : ℕ) (t : ℝ) := 2 * (1 - Real.smoothTransition (t - (3 + (n : ℝ)))) *
    deriv Real.smoothTransition (t - (3 + (n : ℝ)))
  have hOneZero : ∃ n : ℕ, (∫ t : ℝ, ρ n t * slope t ∂dt) = 0 :=
    ⟨0, (hFlux 0).2.trans hPairZero⟩
  have hSlopeExact (t : ℝ) (_ht : t ∈ I) :
      slope t = ∫ y : B false, inner ℝ (dF false (y,t)) color ∂(μb false) := rfl
  run_tac liftM (recordBoundary "SAME_ZERO_CARTAN_PAIRING_IS_THE_EXACT_NATIVE_INCOMING_FLUX")

  obtain ⟨haIm,hk,hCartan,_hTailReadR,hL2R,hDL2R⟩ :=
    the_same_incoming_zero_flux_kills_the_affine_mode_and_leaves_actual_cartan_corrected_temporal_decay
      (Kb false) (ν : ℝ) hν b (readScalar false) (hRot false) hc hfInv hb
      (Opp false) (u false) a k tR tailR dTailR (hAffineR rfl) htR hSmallR hTailR
      hDerivR hMemTailR hMemDTailR (F false) (dF false) (hReadSub false)
      (hBorelTime false).1 (hBorelTime false).2 (hRegTime false).2.1 (hRegTime false).2.2
      slope hSlopeExact hOneZero
  let c : ℝ := a.re / ‖fR‖
  have hModeConstant : ∀ᵐ t : ℝ ∂mt, b.repr (phys false t) 0 = a := by
    simpa only [hk,zero_mul,add_zero] using hAffineR rfl
  run_tac liftM (recordBoundary "ACTUAL_INCOMING_MODE_HAS_ITS_EXACT_REAL_CARTAN_COEFFICIENT")

  let I₃ := Ioi (3 : ℝ)
  let mt₃ := dt.restrict I₃
  let m₃ (e : Bool) := (μb e).prod mt₃
  have hIncl : I₃ ⊆ I := fun t ht => (by norm_num : (1 : ℝ) < 3).trans ht
  have hInclC : I₃ ⊆ Ioi tC := fun t ht => hSmallC.trans ((by norm_num : (2 : ℝ) < 3).trans ht)
  let sub : Time → ℝ := Subtype.val
  have hEmb : MeasurableEmbedding sub := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hMapTime : Measure.map sub mtSub = mt := map_comap_subtype_coe measurableSet_Ioi dt
  have hReadCReal : ∀ᵐ t : ℝ ∂mt,
      let xy := WithLp.ofLp (readScalar true (phys true t))
      ((fun y : B true => xy.1 y) =ᵐ[μb true] fun y => F true (y,t)) ∧ xy.2 = 0 := by
    rw [← hMapTime,hEmb.ae_map_iff]
    filter_upwards [hReadSub true] with t ht
    let xy := WithLp.ofLp (readScalar true (phys true t.val))
    refine ⟨ht.mono (fun y hy => hy.1),?_⟩
    change xy.2 = (0 : EndR true)
    apply Lp.ext
    filter_upwards [ht,Lp.coeFn_zero (E := C) (p := 2) (μ := μb true)] with y hy h0
    exact hy.2.trans h0.symm
  have hReadCTail : ∀ᵐ t : ℝ ∂mt₃,
      let xy := WithLp.ofLp (readScalar true ((0 : V) + tailC t))
      ((fun y : B true => xy.1 y) =ᵐ[μb true] fun y => F true (y,t)) ∧ xy.2 = 0 := by
    have hRead := ae_restrict_of_ae_restrict_of_subset hIncl hReadCReal
    have hCompare := ae_restrict_of_ae_restrict_of_subset hInclC hTailC
    filter_upwards [hRead,hCompare] with t ht he
    have hEq : phys true t = (0 : V) + tailC t := by
      change phys true t = (aC + kC * ((t - 1 : ℝ) : ℂ)) • b 0 + tailC t at he
      have hCoeff : aC + kC * ((t - 1 : ℝ) : ℂ) = 0 := by rw [haC,hkC,zero_mul,add_zero]
      rwa [hCoeff,zero_smul] at he
    rw [← hEq]
    exact ht
  have hDerivCTail (t : ℝ) (ht : t ∈ I₃) : HasDerivAt tailC (dTailC t) t := by
    change 3 < t at ht
    exact hDerivC t (by linarith)
  have hLocalC (t : ℝ) (ht : t ∈ I₃) :
      ∃ lo hi : ℝ, 3 ≤ lo ∧ lo < t ∧ t < hi ∧ ∃ M : B true → ℝ, MemLp M 2 (μb true) ∧
        ∀ᵐ y ∂(μb true), ∀ s ∈ Ioo lo hi,
          HasDerivAt (fun z : ℝ => F true (y,z)) (dF true (y,s)) s ∧
          ‖F true (y,s)‖ ≤ M y ∧ ‖dF true (y,s)‖ ≤ M y := by
    obtain ⟨lo,hi,_hlo,hlt,hth,M,hM,hW⟩ := (hRegTime true).2.2 t (hIncl ht)
    refine ⟨max lo 3,hi,le_max_right _ _,max_lt_iff.mpr ⟨hlt,ht⟩,hth,M,hM,?_⟩
    exact hW.mono fun y hy s hs => hy s ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  obtain ⟨_hTailReadC,hL2C,hDL2C⟩ :=
    the_same_constant_removed_tail_gives_its_actual_first_color_and_native_time_l2
      (Kb true) (ν : ℝ) hν (readScalar true) (0 : V) tailC dTailC
      hDerivCTail hMemTailC hMemDTailC (F true) (dF true) hReadCTail
      (hBorelTime true).1.aestronglyMeasurable (hBorelTime true).2.aestronglyMeasurable
      (fun t ht => (hRegTime true).2.1 t (hIncl ht)) hLocalC
  have hzColor : (WithLp.ofLp (readScalar true (0 : V))).1 = (0 : EndR true) := by
    rw [map_zero]
    rfl
  have hL2CActual : MemLp (F true) 2 (m₃ true) := by
    have he : (fun z : B true × ℝ => F true z - (WithLp.ofLp (readScalar true (0 : V))).1 z.1)
        =ᵐ[m₃ true] F true := by
      rw [hzColor]
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μb true) (ν := mt₃)).ae_eq_comp
        (Lp.coeFn_zero (E := C) (p := 2) (μ := μb true))] with z hz
      rw [show (0 : EndR true) z.1 = 0 from hz,sub_zero]
    exact MemLp.ae_eq he hL2C
  have hTwoTails (e : Bool) :
      let ce := if e then (0 : ℝ) else c
      MemLp (fun z : B e × ℝ => F e z - ce • color) 2 (m₃ e) ∧
        MemLp (dF e) 2 (m₃ e) := by
    cases e
    · exact ⟨hL2R,hDL2R⟩
    · change MemLp (fun z : B true × ℝ => F true z - (0 : ℝ) • color) 2 (m₃ true) ∧ _
      simpa only [zero_smul,sub_zero] using And.intro hL2CActual hDL2C
  run_tac liftM (recordBoundary "BOTH_SAME_NATIVE_TAILS_HAVE_CORRECTED_PHYSICAL_TEMPORAL_L2")

  obtain ⟨hCorrected,hζBound,hGlobalV,speed,hSpeedPos,hGlobalSpeed,hNativeSpeed,hSpeedOff⟩ :=
    the_actual_two_end_tails_and_compact_middle_supply_the_global_corrected_scalar_and_native_time_speed
      S hAdj hTan hGeom region r hOpen hDisj hRegion hClock hClockMeas
      cylRead hCyl hCylTime hMap v ζ hv hvOrb (fun q hq => (hζRead q hq).1.le)
      c hRTop (fun e y t => ⟨(hNorms e y t).1,(hNorms e y t).2 c⟩) hTwoTails
  exact ⟨c,speed,hCorrected,hζBound,hGlobalV,hSpeedPos,hGlobalSpeed,hNativeSpeed,hSpeedOff,
    cylRead,u false,a,hCyl,hCylTime,hMap,hPhysicalRead false,hModeConstant,haIm,rfl,hCartan⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualReferenceCokernelEndModesSupplyGlobalEnergyInputs
