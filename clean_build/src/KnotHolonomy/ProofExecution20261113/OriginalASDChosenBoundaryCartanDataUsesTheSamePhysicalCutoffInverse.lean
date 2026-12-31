import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedReferenceEndHasTheSamePhysicalFourierCutoffGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1140:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e47727ba7a25_B1140_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


set_option backward.isDefEq.respectTransparency false

private theorem same_fourier_normal_inverse
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
    (δ gamma : ℝ) (hδ : 0 < δ) (hδγ : δ < gamma)
    (hGap : ∀ e j, gamma ≤ freq e j ∨ e = false ∧ freq e j = 0) :
    let L := Lp (α := ℝ) V 2 (volume : Measure ℝ);
    let F := scalarFourierModes eb;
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
        (∀ e, ‖R e‖ ≤ C) := by
  intro L F
  obtain ⟨normalRead,B,R,hRead,hB,hInv,hR,hEnvelope⟩ :=
    normalizedScalarNormalFactors (fun _ => F) δ gamma hδ hδγ freq hGap
  have hWeak := normalFactors_modalWeakGraph (fun _ => eb) δ freq normalRead B R hRead hB
    (fun e => (hInv e).2) hEnvelope
  obtain ⟨C,hC,hEnv⟩ := hEnvelope
  let FI := (Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv eb)
  have hIso (x : L) : ‖F x‖ = ‖x‖ := FI.norm_map x
  have hBound (e : Bool) : ‖R e‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC.le
    intro f
    have hFourier : ‖F (R e f)‖ ≤ C * ‖F f‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hR e f] with q hq
      have hw : 0 < normalWeight freq e q := normalWeight_pos freq e q
      have hs : 0 < ‖normalSymbol δ freq e q‖ := by
        by_contra! hn
        exact hw.not_ge ((hEnv e q).trans (mul_nonpos_of_nonneg_of_nonpos hC.le hn))
      rw [hq,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr (hEnv e q)) (norm_nonneg _)
    rw [hIso,hIso] at hFourier
    exact hFourier
  refine ⟨normalRead,B,R,hRead,hB,hInv,hR,?_,C,hC,hEnv,hBound⟩
  intro e x y
  constructor
  · intro h
    obtain ⟨a,ha,hBy⟩ := (hWeak e x y).mp h
    have hRa : R e (B e a) = a := DFunLike.congr_fun (hInv e).1 a
    rw [← hBy,hRa]
    exact ha
  · intro h
    exact (hWeak e x y).mpr ⟨R e y,h,DFunLike.congr_fun (hInv e).2 y⟩

run_cmd recordBoundary "SAME_FOURIER_FACTORS_AND_OPERATOR_NORM"


set_option linter.unusedTactic false in
theorem the_same_chosen_boundary_and_weight_give_the_literal_physical_cutoff_inverse :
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
          S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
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
          ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
            (∀ e, IsOpen (region e)) →
            (∀ e q, q ∈ region e ↔ ∃ (z : cyl)
              (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
              1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
            (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
              readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
            (∀ e, Measurable (readTime e)) →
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
                          let timeSet : Set ℝ := Set.Ioi 1;
                          let Time := ↥timeSet;
                          let E := fun e : Bool => Complement (Kb e);
                          let Cyl := fun e => E e × Time;
                          let Color := SU2HilbertTrace.HilbertSU2;
                          let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
                          let cylVol := fun e : Bool => (baseVol e).prod timeVol;
                          let dt := (volume : Measure ℝ);
                          let dtTail := dt.restrict timeSet;
                            (∀ a : P,
                              @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
                                (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
                                  ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
                            (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
                              ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
                              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
                                f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
                              (∀ (k : ℤ) (z : Model 4),
                                z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart →
                                f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
                              (∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < f z)) →
                                let physVol := fun e : Bool => Measure.comap
                                  (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
                                let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
                                let g := S.metricData.metric;
                                let μ := S.measure;
                                let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                                let Sob := fun k : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
                                  g μ S.reference.val.val S.nativeAdjoint 0 k;
                                let Core := fun k : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
                                  g μ S.reference.val.val S.nativeAdjoint 0 k;
                                let ofCore := fun (k : ℕ) (a : Core k) => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                                  g μ S.reference.val.val S.nativeAdjoint 0 k a;
                                let Phys := fun (k : ℕ) (a : Sob k) (T : Tensor) =>
                                  ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
                                    g μ S.reference.val.val S.nativeAdjoint 0 k S.weight a T;
                                let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
                                let delta := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore S.bundle S.adjoint
                                  g S.reference.val.val S.nativeAdjoint;
                                let phiDelta := fun (T : Tensor) (p : P) =>
                                  (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
                                ∀ (X Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
                                  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
                                ∀ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0)
                                  (readX : X → Tensor) (readY : Y → Tensor),
                                  (∀ x, Phys 2 (encX x) (readX x)) →
                                  (∀ y, Phys 0 (encY y) (readY y)) →
                                  (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
                                  (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
                                let represents := fun (N0 : X →L[ℝ] Y) (a : Core 2) (b : Core 0) =>
                                  b.val.val = phiDelta a.val.val ∧
                                  N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b);
                                ∃ N0 : X →L[ℝ] Y,
                                  (∀ a : Core 2, ∃ b : Core 0, represents N0 a b) ∧
                                ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
                                  (∀ e (p : Cyl e),
                                    (((cyl e p).val : P).val : Completion.Ambient disk) =
                                      endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
                                  (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
                                  (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
                                    S.measure.restrict (region e)) ∧
                                  ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
                                    (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
                                    (∀ e (a : Input e),
                                      U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
                                    (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
                                       let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
                                       xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
                                    (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
                                      timeSet.indicator (fun t => g t)) ∧
                                    let mode := fun (e : Bool) (j : ℕ) (a : Input e) (t : ℝ) =>
                                      (eb.repr (zeroExtend (U e a) t)) j;
                                    ∃ pair : ∀ (e : Bool), ℕ → (ℝ → ℂ) → Input e →L[ℝ] ℂ,
                                      (∀ (e : Bool) (j : ℕ) (η : ℝ → ℂ), MemLp η 2 dt →
                                        ‖pair e j η‖ ≤ (eLpNorm η 2 dt).toReal ∧
                                        ∀ a : Input e, Integrable (fun t => mode e j a t * η t) dt ∧
                                          pair e j η a = ∫ t : ℝ, mode e j a t * η t ∂dt) ∧
                                      ∀ e : Bool,
                                        let κ : ℝ := if !e then -S.delta false else 0;
                                        let Test := fun ψ : ℝ → ℝ =>
                                          ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ timeSet;
                                        let asC := fun (ψ : ℝ → ℝ) (t : ℝ) => (ψ t : ℂ);
                                        let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
                                          ((freq e j : ℂ)^2 - (κ : ℂ)^2) * asC ψ t -
                                            ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
                                        ∃ W : Submodule ℝ (Input e × Input e),
                                          (W : Set (Input e × Input e)) =
                                            {a | ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                                              (∫ t : ℝ, mode e j a.2 t * asC ψ t ∂dt) =
                                                (∫ t : ℝ, mode e j a.1 t * rhs j ψ t ∂dt)} ∧
                                          IsClosed (W : Set (Input e × Input e)) ∧ CompleteSpace W ∧
                                          (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                                            MemLp (asC ψ) 2 dt ∧ MemLp (rhs j ψ) 2 dt ∧
                                            ∀ a : Input e × Input e,
                                              Integrable (fun t => mode e j a.2 t * asC ψ t) dt ∧
                                              Integrable (fun t => mode e j a.1 t * rhs j ψ t) dt) ∧
                                          (∀ (aN : ℕ → Input e × Input e) (a : Input e × Input e),
                                            Tendsto aN atTop (𝓝 a) → (∀ n, aN n ∈ W) → a ∈ W) ∧
                                          ∀ (fallback : Completion.PositiveTime), 1 < fallback.val →
                                              let idColor := AdjointModelIdentification.modelIdentification.val;
                                              let read := fun (p : P) (x : ASDAdjoint.Fiber S.bundle p) =>
                                                (idColor (originalActualAdjointEndCoefficient S.bundle e p x) : Color);
                                              ∀ x₁ x₂ : X, ∃ a : Input e × Input e,
                                                (∀ᵐ p : (region e : Set P) ∂physVol e,
                                                  a.1.fst p = read p.val (normalize (readX x₁) p.val 0) ∧
                                                  a.1.snd p = read p.val (normalize (readX x₂) p.val 0) ∧
                                                  a.2.fst p = read p.val (normalize (readY (N0 x₁)) p.val 0) ∧
                                                  a.2.snd p = read p.val (normalize (readY (N0 x₂)) p.val 0)) ∧
                                                a ∈ W ∧
                                                ∃ D : Input e,
                                                  ‖D.fst‖ ≤ ‖(encX x₁).val (1 : Fin 3)‖ ∧
                                                  ‖D.snd‖ ≤ ‖(encX x₂).val (1 : Fin 3)‖ ∧
                                                  (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                                                    (∫ t : ℝ, eb.repr ((U e D) t) j * asC ψ t ∂dtTail) =
                                                      -(∫ t : ℝ, eb.repr ((U e a.1) t) j *
                                                        ((deriv ψ t : ℝ) : ℂ) ∂dtTail)) ∧
                                                  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
                                                    (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) → tsupport χ ⊆ timeSet →
                                                    HasCompactSupport (deriv χ) →
                                                    ∃ Uχ Yχ : Lp V 2 dt,
                                                      (fun t : ℝ => Uχ t) =ᵐ[dt] timeSet.indicator
                                                        (fun t => (χ t : ℂ) • (U e a.1) t) ∧
                                                      (fun t : ℝ => Yχ t) =ᵐ[dt] timeSet.indicator
                                                        (fun t => (χ t : ℂ) • (U e a.2) t -
                                                          (2 * deriv χ t : ℝ) • (U e D) t -
                                                          (deriv (deriv χ) t + 2 * κ * deriv χ t : ℝ) • (U e a.1) t) ∧
                                                      modalCompactWeakNormal eb (freq e) κ Uχ Yχ ∧
                                                      ((fun q => scalarFourierModes eb Yχ q) =ᵐ[ScalarModeMeasure]
                                                        fun q => normalSymbol (S.delta false) freq e q * scalarFourierModes eb Uχ q) ∧
                                                      normalRead e (R e Yχ) = Uχ ∧ B e (R e Yχ) = Yχ ∧
                                                      ‖R e Yχ‖ ≤ C * ‖Yχ‖

:= by
  classical
  intro m hm lambda a b ha hab hb hLower
  obtain ⟨N,hN,hSupply⟩ :=
    OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs.the_actual_original_boundary_and_selected_weight_supply_the_same_cartan_spectral_data
      m hm lambda ha hab hb hLower
  refine ⟨N,hN,?_⟩
  intro ν hνN ell hFrequency hν z₀ K Ku C
  obtain ⟨Ain,gamma,hGamma,hAinNormal,hAinFlat,hRaw⟩ := hSupply ν hνN ell hFrequency hν z₀
  refine ⟨Ain,gamma,hGamma,hAinNormal,hAinFlat,?_⟩
  run_tac liftM (recordBoundary "SAME_B1136_PRE_RAW_CONNECTION_AND_GAP")
  intro disk S hIn hOut hNormal hFlat hGeometry hWeight hδpos hδsmall G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro cylinder off color target endMap region readTime hOpen hRegion hTime hMeasTime
  obtain ⟨ζ,hSmooth,hValue,hOff,hAction,hModes⟩ :=
    hRaw S hIn hOut hNormal hFlat hGeometry hδpos hδsmall (region false) (hOpen false) (hRegion false)
  refine ⟨ζ,hSmooth,hValue,hOff,hAction,?_⟩
  intro Kb A baseVol EndR EndH H V
  obtain ⟨eb,readScalar,freq,iota,TB,hImag,hSelf,hIota,hNonneg,hFinite,hSquareZero,hGraph,
    hDiagonal,hBasis,hZeroFreq,hBands,hCartan,hCartanScalar,hCartanMode,oldEb,oldFreq,perm,phase,
    hPhase,hOnlyZero,hVectors,hReindex,hInvariant⟩ := hModes
  refine ⟨eb,readScalar,freq,iota,TB,hImag,hSelf,hIota,hNonneg,hFinite,hSquareZero,hGraph,
    hDiagonal,hBasis,hZeroFreq,hBands,hCartan,hCartanScalar,hCartanMode,oldEb,oldFreq,perm,phase,
    hPhase,hOnlyZero,hVectors,hReindex,hInvariant,?_⟩
  intro L F δ
  have hWeakerBands (e : Bool) (j : ℕ) : gamma ≤ freq e j ∨ e = false ∧ freq e j = 0 :=
    (hBands e j).imp id (fun h => ⟨h.1,h.2.2⟩)
  obtain ⟨normalRead,B,R,hRead,hB,hInverse,hR,hWeak,Cbound,hCbound,hEnvelope,hRBound⟩ :=
    same_fourier_normal_inverse eb freq δ gamma hδpos hδsmall hWeakerBands
  refine ⟨normalRead,B,R,hRead,hB,hInverse,hR,hWeak,Cbound,hCbound,hEnvelope,hRBound,?_⟩
  run_tac liftM (recordBoundary "SAME_CARTAN_BASIS_AND_LITERAL_WEIGHT_INVERSE")
  intro timeSet Time E Cyl Color timeVol cylVol dt dtTail hFrame hLift
    physVol Input g μ Tensor Sob Core ofCore Phys normalize delta phiDelta
    X Y xNorm xSpace yNorm yInner yComplete encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    represents
  obtain ⟨N0,hCore,cyl,hCyl,hReadTime,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,hEnds⟩ :=
    OriginalASDCompletedReferenceEndHasTheSamePhysicalFourierCutoffGraph.the_same_original_completed_reference_graph_has_the_exact_cutoff_fourier_graph
      S hGeometry hFlat hWeight hFrame hLift region readTime hOpen hRegion hTime hMeasTime
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY V readScalar hImag eb freq
  refine ⟨N0,hCore,cyl,hCyl,hReadTime,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,?_⟩
  run_tac liftM (recordBoundary "SAME_COMPLETED_N0_AND_PHYSICAL_CYLINDER")
  intro e κ Test asC rhs
  obtain ⟨W,hW,hClosed,hComplete,hTests,hLimit,hCutoff⟩ := hEnds e
  refine ⟨W,hW,hClosed,hComplete,hTests,hLimit,?_⟩
  intro fallback hFallback idColor read x₁ x₂
  obtain ⟨a,hPhysical,ha,D,hD₁,hD₂,hJet,hCutoffs⟩ :=
    hCutoff hν (z₀ e) fallback hFallback (hSelf e) (iota e) (hIota e) (TB e)
      (hGraph e) (hBasis e) x₁ x₂
  refine ⟨a,hPhysical,ha,D,hD₁,hD₂,hJet,?_⟩
  intro χ hχsmooth hχbounds hχoutside hχderiv
  obtain ⟨Uχ,Yχ,hUχ,hYχ,hModalχ,hFourierχ⟩ :=
    hCutoffs χ hχsmooth hχbounds hχoutside hχderiv
  have hShift : κ = normalShift δ e := by cases e <;> rfl
  have hReconstruct : normalRead e (R e Yχ) = Uχ :=
    (hWeak e Uχ Yχ).mp (hShift ▸ hModalχ)
  have hRight : B e (R e Yχ) = Yχ := DFunLike.congr_fun (hInverse e).2 Yχ
  have hNorm : ‖R e Yχ‖ ≤ Cbound * ‖Yχ‖ :=
    ((R e).le_opNorm Yχ).trans (mul_le_mul_of_nonneg_right (hRBound e) (norm_nonneg _))
  exact ⟨Uχ,Yχ,hUχ,hYχ,hModalχ,hFourierχ,hReconstruct,hRight,hNorm⟩

run_cmd recordBoundary "SAME_CUTOFF_RECONSTRUCTION_AND_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse
