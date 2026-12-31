import KnotHolonomy.ProofExecution20261113.OriginalASDClosedScalarDomainsCarryTheSameWeightedFullInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet
import KnotHolonomy.ProofExecution20261113.OriginalASDOneNativeReferenceOperatorHasTheActualGlobalParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeightedFullInverseHasTheSameInhomogeneousPhysicalWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
namespace KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundariesGiveTheClosedNativeWeightedScalarInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1416:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1416_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_a78cbc628590_B1416_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


private theorem singleton_vector_is_constant {A : Type*} (v : A) :
    (![v] : Fin 1 → A) = fun _ => v := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

run_cmd recordBoundary "ACTUAL_FIRST_JET_SINGLETON_EVALUATION_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_chosen_boundary_data_give_one_weighted_inverse_with_its_physical_weak_form :
∀ (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m),
  let a := KnotHolonomy.Handoff20261011.birthTargetLowerResidue m;
  let b := KnotHolonomy.Handoff20261011.birthTargetUpperResidue m;
  0 < a → a < b → b < 1 / 2 → a < lambda.val →
  ∃ N : ℕ, 0 < N ∧
    ∀ (ν : ℕ), N ≤ ν → ∀ (ell : ℕ), (ν : ℝ) * lambda.val = (ell : ℝ) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let K := SourceMarkedFamilyAlignment.sourceRepresentative m;
      let Ku := ASDGeometry.endKnot (K := K) false;
      let C := SourceOriginalCollarGaugeNormalization.residueB m hm lambda;
      ∃ (Ain : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection Ku)
        (gamma : ℝ), 0 < gamma ∧
        KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm Ku ν ell Ain ∧
        (∀ p : Complement Ku, complementCurvature Ku Ain.val p = 0) ∧
        ∀ {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν lambda.val),
          S.boundary false = Ain →
          ((S.boundary true).val :
            TangentMatrixForm (𝓡 3) (M := Complement K)) = C.form →
          ASDReference.BoundaryNormalForm ν ell S.boundary → S.BoundaryIsFlat →
          S.GeometryConditions →
           KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
             (fun e : Bool => e = false) →
            0 < S.delta false → S.delta false < gamma →
          let G := S.completion;
          let P := ASDGeometry.Complement G;
          letI := G.ambientCharts;
          letI := G.ambientManifold;
          letI := S.adjoint.fiberBundle;
          letI := S.adjoint.vectorBundle;
          letI := S.adjoint.smoothBundle;
          letI : MeasurableSpace P := borel P;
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
          let cyl := UnitS3 × Completion.PositiveTime;
          let off := fun z : cyl => ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk);
          let color := FixedCone.referenceColor;
          let target := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification.val.symm color;
          let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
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
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let PhysAll := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;

  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let M := Completion.Ambient disk;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
  let Sob := fun k => W 0 k;
  let ofCore := fun k (a : Core k) => ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 k a;
  let Phys := fun k (x : Sob k) (a : Tensor 0) => PhysAll 0 k S.weight x a;
  let delta := scalarNativeDeltaCore E J g Aref Dref;
  let phiDelta := fun (T : Tensor 0) (p : P) => (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let χ := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
  ∃ (region : Bool → Set P) (readTime : Bool → P → ℝ)
    (p₀ : Bool → UnitS3 × Completion.PositiveTime),
    (∀ e, region e = (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain)) ∧
    Disjoint (region false) (region true) ∧
    (∀ e, IsOpen (region e)) ∧
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) ∧
    (∀ e q, readTime e q = OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk q.val) ∧
    (∀ e, Continuous (readTime e) ∧ Measurable (readTime e)) ∧
    (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) ∧
    (∀ e, endMap e (p₀ e) ∉ Set.range (Completion.surfaceMap disk) ∧ (p₀ e).2.val = 2) ∧
            ∃ ζ : ASDAdjoint.CovariantTensor S.bundle 0,
              ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
                (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) (region false) ∧
              (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧
                KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q (ζ q 0) = target ∧
                ∀ v : TangentSpace (𝓡 4) q,
                  CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ζ
                    1 q (fun _ => v) = 0) ∧
              (∀ q ∉ region false, ζ q 0 = 0) ∧
              (∀ (z : cyl) (hz : off z), 1 < z.2.val →
                let q := ASDGeometry.endPoint G false z hz;
                let beta := SU2HilbertTrace.toActual color;
                ∀ v : S.bundle.Fiber q,
                  ASDReference.endCoefficient S.bundle false q (ASDAdjoint.AdjointFiber.toEnd _ (ζ q 0) v) =
                    (WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
                      beta.val i j * (ASDReference.endCoefficient S.bundle false q v) j) : ASDSectors.SU2Model)) ∧
                let Kb := fun e : Bool => ASDGeometry.endKnot (K := SourceMarkedFamilyAlignment.sourceRepresentative m) e;
                let A := S.boundary;
                let baseVol := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
                let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (baseVol e);
                let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
                let H := fun e : Bool => minimalHessian (Kb e) hν (z₀ e) (A e).val
                  (A e).property.1 (A e).property.2;
                let V := lp (fun _ : ℕ => ℂ) 2;
                ∃ (eb : HilbertBasis ℕ ℂ V)
                  (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
                  (freq : Bool → ℕ → ℝ)
                  (ι : ∀ e : Bool, EndR e →ₗᵢ[ℝ] EndH e)
                  (TB : Bool → V →ₗ.[ℂ] V),
                  (∀ e x, readScalar e ((Complex.I : ℂ) • x) =
                    WithLp.toLp 2 (-(readScalar e x).snd,(readScalar e x).fst)) ∧
                  (∀ e, (H e).adjoint = H e) ∧
                  (∀ e, IsClosed ((H e).graph : Set (EndH e × EndH e))) ∧
                  (∀ e (x a y z : EndH e), (x,a) ∈ (H e).graph → (y,z) ∈ (H e).graph →
                    inner ℝ a y = inner ℝ x z) ∧
                  (∀ (e : Bool) (f : EndR e),
                    (fun p => ι e f p) =ᵐ[baseVol e] fun p => FixedCone.zeroFormInclusion (f p)) ∧
                  (∀ e j, 0 ≤ freq e j) ∧
                  (∀ (e : Bool) (C : ℝ), Set.Finite {j : ℕ | freq e j ≤ C}) ∧
                  let squared := fun (e : Bool) (x y : EndR e) =>
                    ∃ m : EndH e, (ι e x,m) ∈ (H e).graph ∧ (m,ι e y) ∈ (H e).graph;
                  (∀ e (x : EndR e), squared e x 0 ↔ (ι e x,0) ∈ (H e).graph) ∧
                  (∀ e x y, (x,y) ∈ (TB e).graph ↔
                    squared e (readScalar e x).fst (readScalar e y).fst ∧
                    squared e (readScalar e x).snd (readScalar e y).snd) ∧
                  (∀ e x y, (x,y) ∈ (TB e).graph ↔
                    ∀ j : ℕ, eb.repr y j = ((freq e j : ℂ)^2) * eb.repr x j) ∧
                  (∀ e j, (eb j, ((freq e j : ℂ)^2) • eb j) ∈ (TB e).graph) ∧
                  freq false 0 = 0 ∧
                  (∀ e j, gamma ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) ∧
                  ∃ hc : MemLp (fun _ : Complement (Kb false) => FixedCone.referenceColor) 2 (baseVol false),
                    let f := hc.toLp (fun _ : Complement (Kb false) => FixedCone.referenceColor);
                    0 < ‖f‖⁻¹ ∧
                    readScalar false (eb 0) = WithLp.toLp 2 (‖f‖⁻¹ • f, 0) ∧
                    ∃ (oldEb : HilbertBasis ℕ ℂ V) (oldFreq : Bool → ℕ → ℝ)
                      (perm : ℕ ≃ ℕ) (phase : ℕ → ℂ),
                      (∀ j, ‖phase j‖ = 1) ∧ (∀ j, j ≠ 0 → phase j = 1) ∧
                      (∀ j, eb j = phase j • oldEb (perm j)) ∧
                      (∀ e j, freq e j = oldFreq e (perm j)) ∧
                      (∀ (delta : ℝ) (e : Bool) (x y : Lp (α := ℝ) V 2 (volume : Measure ℝ)),
                        modalCompactWeakNormal eb (freq e) (normalShift delta e) x y ↔
                        modalCompactWeakNormal oldEb (oldFreq e) (normalShift delta e) x y) ∧
                      let L := Lp (α := ℝ) V 2 (volume : Measure ℝ);
                      let F := scalarFourierModes eb;
                      let δ := S.delta false;
                      ∃ normalRead B R : Bool → L →L[ℂ] L,
                        (∀ e x, (fun q => F x q) =ᵐ[ScalarModeMeasure]
                          fun q => (normalWeight freq e q : ℂ) * F (normalRead e x) q) ∧
                        (∀ e x, (fun q => F (B e x) q) =ᵐ[ScalarModeMeasure]
                          fun q => (normalSymbol δ freq e q / (normalWeight freq e q : ℂ)) * F x q) ∧
                        (∀ e, (R e).comp (B e) = ContinuousLinearMap.id ℂ L ∧
                          (B e).comp (R e) = ContinuousLinearMap.id ℂ L) ∧
                        (∀ e f, (fun q => F (R e f) q) =ᵐ[ScalarModeMeasure]
                          fun q => ((normalWeight freq e q : ℂ) / normalSymbol δ freq e q) * F f q) ∧
                        (∀ e u y, modalCompactWeakNormal eb (freq e) (normalShift δ e) u y ↔
                          normalRead e (R e y) = u) ∧
                        ∃ C : ℝ, 0 < C ∧
                          (∀ e q, normalWeight freq e q ≤ C * ‖normalSymbol δ freq e q‖) ∧
                          (∀ e, ‖R e‖ ≤ C) ∧
                          ∃ (Tt Ttt Tw Ttw Tww : Bool → L →L[ℂ] L),
                            (∀ e, ‖normalRead e‖ ≤ 1 ∧ ‖Tt e‖ ≤ 1 ∧ ‖Ttt e‖ ≤ 1 ∧
                              ‖Tw e‖ ≤ 1 ∧ ‖Ttw e‖ ≤ 1 ∧ ‖Tww e‖ ≤ 1) ∧
                            (∀ e (f : L),
                              let q := normalWeight freq e;
                              let τ := normalTimeFrequency;
                              let ang := fun a : ℝ × ℕ => freq e a.2;
                              ((fun a => F (normalRead e f) a) =ᵐ[ScalarModeMeasure]
                                fun a => (q a : ℂ)⁻¹ * F f a) ∧
                              ((fun a => F (Tt e f) a) =ᵐ[ScalarModeMeasure]
                                fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
                              ((fun a => F (Ttt e f) a) =ᵐ[ScalarModeMeasure]
                                fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
                              ((fun a => F (Tw e f) a) =ᵐ[ScalarModeMeasure]
                                fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) ∧
                              ((fun a => F (Ttw e f) a) =ᵐ[ScalarModeMeasure]
                                fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) ∧
                              ((fun a => F (Tww e f) a) =ᵐ[ScalarModeMeasure]
                                fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a)) ∧
                            (∀ e (f : L), ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
                              let u := readScalar e (normalRead e f t);
                              let w := readScalar e (Tww e f t);
                              squared e u.fst w.fst ∧ squared e u.snd w.snd) ∧
                            (∀ e,
                              let κ := normalShift δ e;
                              B e = Tww e - Ttt e - ((2 * κ : ℝ) : ℂ) • Tt e -
                                ((κ ^ 2 : ℝ) : ℂ) • normalRead e) ∧
                              ∃ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
         (X : Set (Jet 2)) = Native 2 ∧ (Y : Set (Jet 0)) = Native 0 ∧
         IsClosed (X : Set (Jet 2)) ∧ IsClosed (Y : Set (Jet 0)) ∧
       ∃ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0)
         (N0 : X →L[ℝ] Y) (readX : X → Tensor 0) (readY : Y → Tensor 0),
         (∀ x, (encX x).val = x.val) ∧ (∀ y, (encY y).val = y.val) ∧
         (∀ x, Phys 2 (encX x) (readX x)) ∧ (∀ y, Phys 0 (encY y) (readY y)) ∧
         (∀ (x y : X) (c : ℝ), readX (x+c•y) = readX x+c•readX y) ∧
         (∀ (x y : Y) (c : ℝ), readY (x+c•y) = readY x+c•readY y) ∧
         (∀ a : Core 2,
           readX (encX.symm (ofCore 2 a)) = (fun p => S.weight p • a.val.val p) ∧
           CovariantSobolev.SmoothTensor ad (readX (encX.symm (ofCore 2 a)))) ∧
         (∀ a : Core 0, readY (encY.symm (ofCore 0 a)) = (fun p => S.weight p • a.val.val p)) ∧
         (∀ a : Core 2, ∃ b : Core 0,
           b.val.val = phiDelta a.val.val ∧ N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b)) ∧
         (∀ a : Core 2, readY (N0 (encX.symm (ofCore 2 a))) =
           delta (fun p => S.weight p • a.val.val p)) ∧
         ∃ Qref : Y →L[ℝ] X,
           IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp N0 : X →L[ℝ] X) ∧
           IsCompactOperator (ContinuousLinearMap.id ℝ Y - N0.comp Qref : Y →L[ℝ] Y) ∧
    ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
      (∀ e z, endWeight e (endMap e z) = χ z.2.val ∧ endWeight (!e) (endMap e z) = 0 ∧
        bodyWeight (endMap e z) = Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2))) ∧
      (∀ x : M, x ∉ Set.range (endMap false) ∪ Set.range (endMap true) →
        bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
      ∃ (n : ℕ) (bodyCut : Fin n → P → ℝ)
        (Bbody : Fin n → Y →L[ℝ] X) (Bend : Bool → Y →L[ℝ] X)
        (CutX EX : Fin n → X →L[ℝ] X) (CutY EY : Fin n → Y →L[ℝ] Y)
        (EndX DX : Bool → X →L[ℝ] X) (EndY DY : Bool → Y →L[ℝ] Y),
        (∀ p : P,
          (∑ i, (bodyCut i p)^2) + (endWeight false p.val)^2 + (endWeight true p.val)^2 = 1) ∧
        (∀ i, CutX i - (Bbody i).comp N0 = EX i ∧ CutY i - N0.comp (Bbody i) = EY i ∧
          IsCompactOperator (EX i) ∧ IsCompactOperator (EY i)) ∧
        (∀ e, EndX e - (Bend e).comp N0 = DX e ∧ EndY e - N0.comp (Bend e) = DY e ∧
          IsCompactOperator (DX e) ∧ IsCompactOperator (DY e)) ∧
        (∀ (e : Bool) (a : Core 2) (x : X), x.val = coreJet 2 a →
          ∃ v : Core 2, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
            (EndX e x).val = coreJet 2 v) ∧
        (∀ (e : Bool) (a : Core 0) (y : Y), y.val = coreJet 0 a →
          ∃ v : Core 0, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
            (EndY e y).val = coreJet 0 v) ∧
        let Q := (∑ i : Fin n, Bbody i) + Bend false + Bend true;
        let Qx := ContinuousLinearMap.id ℝ X - Q.comp N0;
        let Qy := ContinuousLinearMap.id ℝ Y - N0.comp Q;
        Qref = Q ∧
        Qx = (∑ i : Fin n, EX i) + DX false + DX true ∧
        Qy = (∑ i : Fin n, EY i) + DY false + DY true ∧
        IsCompactOperator Qx ∧ IsCompactOperator Qy ∧
      (∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      PhysAll 1 (S.order-1) (fun _ => 1) A.val aRef →
      PhysAll 1 S.order S.weight aH aRef →
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
       let D := WithLp 2 (X × ℝ);
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q =>
            if q ∈ region e then Real.smoothTransition (readTime e q-a) else 0;
        let cR : Tensor 0 := fun q => step false 2 q • ζ q;
        ∃ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (L LrefExt : D →L[ℝ] Y),
          CovariantSobolev.SmoothTensor ad cR ∧
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) ∧
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) ∧
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) ∧
          (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
          (∀ x : D, LrefExt x = N0 (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
          IsCompactOperator (L - LrefExt : D →L[ℝ] Y) ∧
          L.IsFredholm ∧ LrefExt.IsFredholm ∧ LrefExt.rangeᗮ = ⊥ ∧
          L.range = ⊤ ∧ LrefExt.range = ⊤ ∧ L.index = 0 ∧ LrefExt.index = 0 ∧
          ∃ (R : D ≃L[ℝ] L.range) (Rfull : D ≃L[ℝ] Y),
            (∀ x : D, (R x : Y) = L x) ∧ (∀ x : D, Rfull x = L x) ∧
            (∀ y : L.range, Rfull.symm y.val = R.symm y) ∧
            L.comp Rfull.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Y ∧
            Rfull.symm.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ D ∧
            ∃ C > (0 : ℝ),
              (∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖) ∧
              (∀ y : Y, ‖Rfull.symm y‖ ≤ C * ‖y‖) ∧
              let Z := CovariantSobolev.JetValue (n := 4)
                (r := ASDDomains.coefficientDimension) 0 0;
              let val := fun (T : Tensor 0) (q : P) =>
                (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
                  ad g q ASDDomains.coefficientBasis (T q) : Z);
              let testAdj := fun (v : Tensor 0) (q : P) =>
                S.weight q • ΔA (fun p => (S.weight p)⁻¹ • v p) q;
              let Test := fun (U : Set P) (v : Tensor 0) =>
                CovariantSobolev.SmoothTensor ad v ∧
                ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ p : P, p ∉ Kc → v p = 0;
              ∀ (U : Set P), IsOpen U → ∀ (v : Tensor 0), Test U v →
                MemLp (val v) 2 μ ∧ MemLp (val (testAdj v)) 2 μ ∧ Test U (testAdj v) ∧
                ∀ y : Y,
                  let d := Rfull.symm y;
                  let x := (WithLp.ofLp d).1;
                  let c := (WithLp.ofLp d).2;
                  (∫ q : P, inner ℝ ((encX x).val.ofLp 0 q) (val (testAdj v) q) ∂(Measure.restrict μ U)) =
                    ∫ q : P, inner ℝ ((y - gR c).val.ofLp 0 q) (val v q) ∂(Measure.restrict μ U))
:= by
  classical
  intro m hm lambda a b ha hab hb hLower
  obtain ⟨N,hN,hChoose⟩ :=
    OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet.the_cartan_normalized_original_boundary_modes_supply_their_same_weighted_native_jets.{u}
      m hm lambda ha hab hb hLower
  refine ⟨N,hN,?_⟩
  intro ν hNν ell hEll hν z₀ K Ku Cnormal
  obtain ⟨Ain,γ,hγ,hIncomingNormal,hIncomingFlat,hActual⟩ :=
    hChoose ν hNν ell hEll hν z₀
  refine ⟨Ain,γ,hγ,hIncomingNormal,hIncomingFlat,?_⟩
  run_tac liftM (recordBoundary "ORIGINAL_BOUNDARY_AND_COMMON_GAP_CHOSEN_BEFORE_RAW")
  intro disk S hIncoming hOutgoing hNormal hFlat hGeom hReg hδ hδγ G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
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
  intro cyl off color target endMap Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan hBorel
    W Tensor PhysAll E J g μ Aref Dref ad M Core Native Jet coreJet Sob ofCore Phys delta phiDelta domain χ
  have hWeight : S.EndWeightConditions (fun e : Bool => e = false) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hReg).1
  obtain ⟨region,readTime,p₀,hRegionValue,hDisjoint,hOpen,hRegion,hHeight,hTimeCM,hTime,hOrigin,_⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  have hTimeMeas (e : Bool) : Measurable (readTime e) := (hTimeCM e).2
  run_tac liftM (recordBoundary "ACTUAL_OPEN_END_REGION_TIME_AND_ORIGINAL_WEIGHT")
  obtain ⟨ζ,hZSmooth,hZUnitParallel,hZOutside,hZAction,hSpec⟩ :=
    hActual S hIncoming hOutgoing hNormal hFlat hGeom hWeight hδ hδγ
      region readTime hOpen hRegion hTime hTimeMeas
  run_tac liftM (recordBoundary "SAME_CARTAN_TENSOR_AND_NORMAL_SPECTRUM")
  obtain ⟨eb,readScalar,freq,ι,TB,hI,hSelf,hClosed,hSym,hIota,hFreq,hFinite,
    hSquareZero,hPhysical,hModal,hBasis,hFreqZero,hFreqGap,hc,hNorm0,hRead0,
    oldEb,oldFreq,perm,phase,hPhase1,hPhaseOther,hEb,hFreqPerm,hWeakPerm,
    normalRead,Bn,Rn,hNormDivision,hB,hInverse,hRSymbol,hWeakInv,Cb,hCb,hPointBound,hRBound,
    Tt,Ttt,Tw,Ttw,Tww,hMaps,hSymbols,hSquareRead,hDrift⟩ := hSpec
  refine ⟨region,readTime,p₀,hRegionValue,hDisjoint,hOpen,hRegion,hHeight,hTimeCM,hTime,hOrigin,
    ζ,hZSmooth,hZUnitParallel,hZOutside,hZAction,
    eb,readScalar,freq,ι,TB,hI,hSelf,hClosed,hSym,hIota,hFreq,hFinite,
    hSquareZero,hPhysical,hModal,hBasis,hFreqZero,hFreqGap,hc,hNorm0,hRead0,
    oldEb,oldFreq,perm,phase,hPhase1,hPhaseOther,hEb,hFreqPerm,hWeakPerm,
    normalRead,Bn,Rn,hNormDivision,hB,hInverse,hRSymbol,hWeakInv,Cb,hCb,hPointBound,hRBound,
    Tt,Ttt,Tw,Ttw,Tww,hMaps,hSymbols,hSquareRead,hDrift,?_⟩
  have hAdj (q : P) : @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj q) :=
    (hBorel q).1
  have hTan (q : P) : @Measurable P TanMap (borel P) (borel TanMap) (fixedTan q) :=
    (hBorel q).2.2.2
  have hGap (e : Bool) (j : ℕ) : γ ≤ freq e j ∨ e = false ∧ freq e j = 0 :=
    (hFreqGap e j).imp id (fun h => ⟨h.1,h.2.2⟩)
  run_tac liftM (recordBoundary "ORIGINAL_NORMAL_MAPS_AND_ALL_CHOSEN_WITNESSES_RETAINED")
  have hAssembly :=
    OriginalASDOneNativeReferenceOperatorHasTheActualGlobalParametrix.the_original_open_ends_and_closed_native_pair_supply_the_same_reference_parametrix
      S hGeom hReg hFlat ell hEll hNormal (1/32) (by norm_num) (by norm_num)
      (fun _ => Set.univ) (fun _ => ⟨isOpen_univ,mem_univ _⟩) hAdj hTan
      hν z₀ eb readScalar freq ι TB hI hSelf hClosed hSym hIota hFreq hFinite hPhysical hModal
      γ hδ hδγ hGap normalRead Tt Ttt Tww Bn
      (fun e x => ⟨(hSymbols e x).1,(hSymbols e x).2.1,(hSymbols e x).2.2.1,
        (hSymbols e x).2.2.2.2.2,hB e x⟩)
  run_tac liftM (recordBoundary "B1415_APPLICATION_ON_THE_LITERAL_MODAL_INPUTS")
  obtain ⟨region',readTime',p₀',hRegionValue',hDisjoint',hOpen',hRegion',hHeight',hTimeCM',hTime',hOrigin',hDomains⟩ := hAssembly
  run_tac liftM (recordBoundary "SAME_B1415_END_REGION_WITNESSES_UNPACKED")
  obtain ⟨X,Y,hX,hY,hClosedX,hClosedY,hReads⟩ := hDomains
  run_tac liftM (recordBoundary "SAME_B1415_TWO_CLOSED_SUBMODULES_UNPACKED")
  obtain ⟨encX,encY,N0,readX,readY,hEncX,hEncY,hPhysX,hPhysY,
    hReadXlin,hReadYlin,hReadXCore,hReadYCore,hN0Core,hPointwise,hParametrix⟩ := hReads
  run_tac liftM (recordBoundary "SAME_B1415_PHYSICAL_READ_AND_REFERENCE_OPERATOR_UNPACKED")
  obtain ⟨Qref,hCompX,hCompY,hWeights⟩ := hParametrix
  obtain ⟨endWeight,bodyWeight,hEndValues,hOutside,hPartition⟩ := hWeights
  obtain ⟨n,bodyCut,Bbody,Bend,CutX,EX,CutY,EY,
    EndX,DX,EndY,DY,hSquares,hBodyDef,hEndDef,hCutX,hCutY,hQref,hQx,hQy,hSumCompX,hSumCompY⟩ :=
    hPartition
  run_tac liftM (recordBoundary "SAME_B1415_CLOSED_DOMAIN_WITNESSES_UNPACKED")
  have hRegionEq : region' = region :=
    funext fun e => (hRegionValue' e).trans (hRegionValue e).symm
  have hTimeEq : readTime' = readTime :=
    funext fun e => funext fun q => (hHeight' e q).trans (hHeight e q).symm
  have hOpenForInverse : ∀ e, IsOpen (region e) := hRegionEq ▸ hOpen'
  have hDisjointForInverse : Disjoint (region false) (region true) := hRegionEq ▸ hDisjoint'
  have hRegionForInverse : ∀ e q, q ∈ region e ↔ ∃ (z : cyl)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := hRegionEq ▸ hRegion'
  have hTimeForInverse : ∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val := hTimeEq ▸ hTime'
  run_tac liftM (recordBoundary "ONE_CLOSED_REFERENCE_OPERATOR_AND_BOTH_ACTUAL_COMPACT_DEFECTS")
  refine ⟨X,Y,hX,hY,hClosedX,hClosedY,encX,encY,N0,readX,readY,hEncX,hEncY,hPhysX,hPhysY,
    hReadXlin,hReadYlin,hReadXCore,hReadYCore,hN0Core,hPointwise,Qref,hCompX,hCompY,
    endWeight,bodyWeight,hEndValues,hOutside,n,bodyCut,Bbody,Bend,CutX,EX,CutY,EY,
    EndX,DX,EndY,DY,hSquares,hBodyDef,hEndDef,hCutX,hCutY,hQref,hQx,hQy,hSumCompX,hSumCompY,?_⟩
  intro A aRef aH hARef hAH Ac Aactual hConnection DA model
  letI : IsClosed (X : Set (Jet 2)) := hClosedX
  letI : CompleteSpace X := IsClosed.completeSpace_coe
  have hCore (a : Core 2) :
      readX (encX.symm (ofCore 2 a)) = (fun q : P => S.weight q • a.val.val q) ∧
        CovariantSobolev.SmoothTensor ad (fun q : P => S.weight q • a.val.val q) := by
    obtain ⟨he,hs⟩ := hReadXCore a
    exact ⟨he,he ▸ hs⟩
  have hRefAE (a : Core 2) :
      ∀ᵐ q ∂μ, readY (N0 (encX.symm (ofCore 2 a))) q 0 =
        delta (fun p => S.weight p • a.val.val p) q 0 :=
    Eventually.of_forall fun q => congrArg (fun v : Tensor 0 => v q 0) (hPointwise a)
  have hZFrame (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    rw [singleton_vector_is_constant]
    exact (hZUnitParallel q hq).2.2 (CovariantSobolev.tangentFrame q i)
  run_tac liftM (recordBoundary "SAME_COMPLETE_X_PHYSICAL_CORES_AND_PARALLEL_CARTAN_FOR_FULL_INVERSE")
  have hZNorm (q : P) (hq : q ∈ region false) : ‖ζ q 0‖ = 1 :=
    (hZUnitParallel q hq).1
  have hZTarget (q : P) (hq : q ∈ region false) :
      originalActualAdjointEndCoefficient S.bundle false q (ζ q 0) = target :=
    (hZUnitParallel q hq).2.1
  run_tac liftM (recordBoundary "B1431_CONSUMES_THE_SAME_ORIGINAL_CLOSED_SCALAR_PAIR")
  exact OriginalASDClosedScalarDomainsCarryTheSameWeightedFullInverse.the_same_closed_native_scalar_pair_has_the_weighted_full_inverse_and_weak_equation.{u}
    S hGeom hFlat hReg hBorel region readTime
    hOpenForInverse hDisjointForInverse hRegionForInverse hTimeForInverse hTimeMeas
    A aRef aH hARef hAH Aactual hConnection DA model
    X Y hClosedX hY encX encY readX readY hEncY hPhysX hPhysY hReadXlin hReadYlin
    hCore N0 Qref hRefAE hCompX hCompY ζ hZSmooth hZFrame hZNorm hZTarget
    hν z₀ eb freq readScalar ι TB hI hIota hPhysical hModal γ hγ hδ hδγ
    hFreqZero hFreqGap hc hNorm0 hRead0

run_cmd recordBoundary "ORIGINAL_CONTRACT_SAME_LOW_INVERSE_CONSUMED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundariesGiveTheClosedNativeWeightedScalarInverse
