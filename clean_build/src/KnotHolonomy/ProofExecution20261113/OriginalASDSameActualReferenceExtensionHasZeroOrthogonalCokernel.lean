import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualFullAxisLocalLift
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasEveryActualOrdinaryLocalSection
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalCokernelRepresentativesGlueAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSmoothReferenceCokernelSuppliesHarmonicAndZeroCartanData
import KnotHolonomy.ProofExecution20261113.OriginalASDActualReferenceCokernelEndModesSupplyGlobalEnergyInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicEnergyVanishesFromActualTemporalDecay
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParallelScalarVanishesOnTheActualComplement
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameActualReferenceExtensionHasZeroOrthogonalCokernel

universe u v


open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
open _root_.Topology
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1404:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a12db7cbfaf2_B1404_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let Jet0 := ASDDomains.JetSpace μ 0 0;
      let Native0 := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let coef := fun (T : Tensor) (p : P) =>
        CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
          ad g p ASDDomains.coefficientBasis (T p);
      ∀ (Y : Submodule ℝ Jet0), (Y : Set Jet0) = Native0 →
      ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (liftCore : Core2 → X) (readY : Y → Tensor)
        (Nref : X →L[ℝ] Y) (gRef : ℝ →L[ℝ] Y)
        (LrefExt : WithLp 2 (X × ℝ) →L[ℝ] Y),
        (∀ y : Y, (fun p : P => coef (readY y) p) =ᵐ[μ]
          (fun p => φ p • y.val.ofLp 0 p)) →
        (∀ a : Core2, ∀ᵐ p : P ∂μ,
          readY (Nref (liftCore a)) p 0 = Δ (fun q => φ q • a.val.val q) p 0) →
        (∀ c : ℝ, ∀ᵐ p : P ∂μ, readY (gRef c) p 0 = Δ (c • cR) p 0) →
        (∀ x : WithLp 2 (X × ℝ),
          LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) →
        LrefExt.rangeᗮ = ⊥ ∧ ∀ y : Y, y ∈ LrefExt.rangeᗮ → y = 0


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_extended_reference_scalar_operator_has_trivial_orthogonal_cokernel : literalOriginalJudgment.{u,v} := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ ad Adj Tan AdjMap TanMap hAdj hTan hGeom hFlat
    hRegular region r hOpen hDisj hRegion hTime hTimeMeas hν z0 Kb B μb EndR EndH H
    I Time dt mt mtSub V Tensor read Opp Test b freq readScalar ι TB hComplex hInclusion hGraph
    hSpectral γ hγ hδ hGap hFreqZero hGapAll color hc fR hNormR hLead ζ hζSmooth hζGrad hζValue
    step cR β zero grad hcRZero hcRGrad hcROff hcROn Core2 Jet0 Native0 coef Y hY X _ _
    liftCore readY Nref gRef LrefExt hReadY hReadRef hReadCartan hLref
  let tail : Set P := {p | p ∈ region true ∧ (2 : ℝ) ≤ r true p}
  have hInfinite : μ tail = ⊤ :=
    (OriginalASDBothActualEndsHaveInfiniteVolumeTails.each_same_original_physical_end_tail_has_infinite_volume
      S hGeom region r hOpen hRegion hTime hTimeMeas).2 true 2 |>.2
  have hNonempty : tail.Nonempty := by
    by_contra h
    have hEmpty : tail = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [hEmpty] at hInfinite
  obtain ⟨a0,_⟩ := hNonempty
  run_tac liftM (recordBoundary "ACTUAL_OUTGOING_TAIL_SUPPLIES_A_COMPLEMENT_POINT")
  have hNormalized :=
    OriginalASDReferenceCokernelSuppliesItsActualNormalizedGreenTests.the_actual_reference_cokernel_supplies_the_same_normalized_weak_equation_and_cartan_test
      S hGeom hRegular hAdj hTan Y hY X liftCore readY cR Nref gRef LrefExt
        hReadY hReadRef hReadCartan hLref
  have hKill (y : Y) (hy : y ∈ LrefExt.rangeᗮ) : y = 0 := by
    let v₀ : Tensor := fun p => ((φ p)^2)⁻¹ • readY y p
    have hTests := (hNormalized.2.2.2 y hy).1
    run_tac liftM (recordBoundary "SAME_ORTHOGONAL_Y_AND_NORMALIZED_NATIVE_TESTS")
    have hAxisLifts :=
      OriginalASDSameReferenceCokernelHasEveryActualFullAxisLocalLift.the_same_measured_reference_cokernel_supplies_every_original_uniformizing_local_lift
        S hGeom hRegular hAdj hTan Y hY a0 readY y (hReadY y) hTests
    have hOrdinarySections :=
      OriginalASDSameReferenceCokernelHasEveryActualOrdinaryLocalSection.the_same_measured_reference_cokernel_yields_an_original_smooth_section_near_every_regular_point
        S hGeom hRegular hAdj hTan Y hY readY y (hReadY y) hTests
    obtain ⟨T,hSmooth,hOrbifold,hValue,_⟩ :=
      OriginalASDSameLocalCokernelRepresentativesGlueAcrossTheActualAtlas.the_actual_local_smooth_representatives_glue_to_one_native_full_axis_scalar
        S hGeom v₀ hOrdinarySections hAxisLifts
    run_tac liftM (recordBoundary "SAME_RECIPROCAL_FIELD_GLUED_ON_ENTIRE_ATLAS")
    obtain ⟨_,hWeightedT,_,hHarmonic,_,hCartan,hDetect⟩ :=
      OriginalASDSameSmoothReferenceCokernelSuppliesHarmonicAndZeroCartanData.the_same_native_smooth_representative_has_the_original_harmonic_equation_and_zero_cartan_pairing
        S hGeom hRegular hAdj hTan Y hY X liftCore readY cR Nref gRef LrefExt
          hReadY hReadRef hReadCartan hLref y hy T hSmooth hValue
    have hHarmonicAE : ∀ᵐ p ∂μ, Δ T p 0 = 0 := Filter.Eventually.of_forall hHarmonic
    run_tac liftM (recordBoundary "SAME_GLOBAL_T_HARMONIC_WEIGHTED_AND_ZERO_CARTAN_PAIRING")
    obtain ⟨c,speed,hDecomposition,hZetaBound,hCorrectedL2,hSpeedNonnegative,hSpeedL2,hSpeedAtEnd,_,_⟩ :=
      OriginalASDActualReferenceCokernelEndModesSupplyGlobalEnergyInputs.the_same_reference_harmonic_field_and_zero_cartan_pairing_supply_the_actual_global_energy_inputs
        S hAdj hTan hGeom hFlat hRegular region r hOpen hDisj hRegion hTime hTimeMeas hν z0
          b freq readScalar ι TB hComplex hInclusion hGraph hSpectral
          γ hγ hδ hGap hFreqZero hGapAll T hSmooth hOrbifold hHarmonicAE hWeightedT
          hc hNormR hLead ζ hζSmooth hζGrad hζValue hcRZero hcRGrad hcROff hcROn hCartan
    let corrected : Tensor := T - c • cR
    run_tac liftM (recordBoundary "SAME_END_MODES_SELECT_CORRECTION_AND_SPEED")
    have hEnergy :=
      OriginalASDReferenceHarmonicEnergyVanishesFromActualTemporalDecay.the_same_harmonic_reference_scalar_has_zero_native_energy_from_temporal_shell_decay
        S hTan hAdj hGeom region r hOpen hDisj hRegion hTime hTimeMeas
          T corrected ζ c hDecomposition hZetaBound hSmooth hOrbifold
          hCorrectedL2 hHarmonicAE speed hSpeedNonnegative hSpeedL2 hSpeedAtEnd
    have hGradZero := hEnergy.2.2.2.2
    run_tac liftM (recordBoundary "SAME_NATIVE_REFERENCE_ENERGY_ZERO")
    have hTzero :=
      (OriginalASDReferenceParallelScalarVanishesOnTheActualComplement.the_same_zero_energy_reference_scalar_vanishes_using_the_actual_outgoing_infinite_tail
        S hGeom region r hOpen hDisj hRegion hTime hTimeMeas T corrected ζ c
          hDecomposition hSmooth hCorrectedL2 hGradZero).1
    exact hDetect.mp (Filter.Eventually.of_forall hTzero)
  exact ⟨(Submodule.eq_bot_iff _).mpr hKill, hKill⟩


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_extended_reference_scalar_operator_has_trivial_orthogonal_cokernel

end KnotHolonomy.ProofExecution20261113.OriginalASDSameActualReferenceExtensionHasZeroOrthogonalCokernel
