import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1352:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1352_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_2f4ceaf01762_B1352_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


open scoped FourierTransform

private theorem closed_symmetric_graph {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hDense : Dense (T.domain : Set E))
    (hSelf : T.adjoint = T) :
    IsClosed (T.graph : Set (E × E)) ∧
      ∀ (x a y z : E), (x,a) ∈ T.graph → (y,z) ∈ T.graph →
        inner ℝ a y = inner ℝ x z := by
  have hClosed : T.adjoint.IsClosed := LinearPMap.adjoint_isClosed hDense
  have hSymm : T.adjoint.IsFormalAdjoint T := LinearPMap.adjoint_isFormalAdjoint hDense
  rw [hSelf] at hClosed hSymm
  refine ⟨hClosed, ?_⟩
  intro x a y z hx hy
  obtain ⟨x', rfl, rfl⟩ := (LinearPMap.mem_graph_iff T).mp hx
  obtain ⟨y', rfl, rfl⟩ := (LinearPMap.mem_graph_iff T).mp hy
  exact hSymm x' y'

private theorem read_is_reciprocal_contraction {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (T : Lp (α := ℝ) V 2 volume →L[ℂ] Lp (α := ℝ) V 2 volume)
    (h : ∀ f : Lp (α := ℝ) V 2 volume,
      (fun a => scalarFourierModes eb f a) =ᵐ[ScalarModeMeasure]
        fun a => (normalWeight freq e a : ℂ) * scalarFourierModes eb (T f) a) :
    ‖T‖ ≤ 1 ∧ ∀ f : Lp (α := ℝ) V 2 volume,
      (fun a => scalarFourierModes eb (T f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalWeight freq e a : ℂ)⁻¹ * scalarFourierModes eb f a := by
  let F := scalarFourierModes eb
  have hRead (f : Lp (α := ℝ) V 2 volume) :
      (fun a => F (T f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalWeight freq e a : ℂ)⁻¹ * F f a := by
    filter_upwards [h f] with a ha
    change F f a = (normalWeight freq e a : ℂ) * F (T f) a at ha
    have hne : (normalWeight freq e a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (normalWeight_pos freq e a).ne'
    rw [ha, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hNorm (f : Lp (α := ℝ) V 2 volume) : ‖F f‖ = ‖f‖ :=
    ((Lp.fourierTransformₗᵢ ℝ V).trans (jointModeEquiv eb)).norm_map f
  refine ⟨ContinuousLinearMap.opNorm_le_bound T zero_le_one ?_, hRead⟩
  intro f
  have hLe : ‖F (T f)‖ ≤ ‖F f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hRead f] with a ha
    change F (T f) a = (normalWeight freq e a : ℂ)⁻¹ * F f a at ha
    have hq : ‖(normalWeight freq e a : ℂ)⁻¹‖ ≤ 1 := by
      simpa only [one_div] using normalWeight_reciprocal_bound freq e a
    calc
      ‖F (T f) a‖ = ‖(normalWeight freq e a : ℂ)⁻¹‖ * ‖F f a‖ := by
        rw [ha, norm_mul]
      _ ≤ 1 * ‖F f a‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ‖F f a‖ := one_mul _
  simpa only [hNorm, one_mul] using hLe

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_cartan_normalized_original_boundary_modes_supply_their_same_weighted_native_jets :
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
                            ∀ e,
                              let κ := normalShift δ e;
                              B e = Tww e - Ttt e - ((2 * κ : ℝ) : ℂ) • Tt e -
                                ((κ ^ 2 : ℝ) : ℂ) • normalRead e := by
  classical
  intro m hm lambda a b ha hab hb hLower
  obtain ⟨N, hN, hSupply⟩ :=
    OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse.the_same_chosen_boundary_and_weight_give_the_literal_physical_cutoff_inverse.{u, 0}
      m hm lambda ha hab hb hLower
  refine ⟨N, hN, ?_⟩
  intro ν hνN ell hFrequency hν z₀ K Ku C
  obtain ⟨Ain, gamma, hGamma, hNormalIn, hFlatIn, hRaw⟩ :=
    hSupply ν hνN ell hFrequency hν z₀
  refine ⟨Ain, gamma, hGamma, hNormalIn, hFlatIn, ?_⟩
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
  obtain ⟨ζ, hSmooth, hValue, hOff, hAction, hModes⟩ :=
    hRaw S hIn hOut hNormal hFlat hGeometry hWeight hδpos hδsmall
      region readTime hOpen hRegion hTime hMeasTime
  refine ⟨ζ, hSmooth, hValue, hOff, hAction, ?_⟩
  intro Kb A baseVol EndR EndH H V
  obtain ⟨eb, readScalar, freq, iota, TB, hImag, hSelf, hIota, hNonneg, hFinite, hSquareZero,
    hPhysical, hDiagonal, hBasis, hZeroFreq, hBands, hc, hCartanScalar, hCartanMode,
    oldEb, oldFreq, perm, phase, hPhase, hOnlyZero, hVectors, hReindex, hInvariant, hFactors⟩ :=
    hModes
  have hGraph (e : Bool) : IsClosed ((H e).graph : Set (EndH e × EndH e)) ∧
      ∀ (x a y z : EndH e), (x,a) ∈ (H e).graph → (y,z) ∈ (H e).graph →
        inner ℝ a y = inner ℝ x z := by
    have hDense : Dense ((H e).domain : Set (EndH e)) :=
      minimalHessian_dense_domain (Kb e) hν (z₀ e) (A e).val
        (A e).property.1 (A e).property.2
    exact closed_symmetric_graph (H e) hDense (hSelf e)
  refine ⟨eb, readScalar, freq, iota, TB, hImag, hSelf, fun e => (hGraph e).1,
    fun e => (hGraph e).2, hIota, hNonneg, hFinite, hSquareZero, hPhysical, hDiagonal,
    hBasis, hZeroFreq, hBands, hc, hCartanScalar, hCartanMode, oldEb, oldFreq, perm, phase,
    hPhase, hOnlyZero, hVectors, hReindex, hInvariant, ?_⟩
  run_tac liftM (recordBoundary "SAME_NORMALIZED_INCOMING_WITNESSES")
  intro L F δ
  obtain ⟨normalRead, B, R, hRead, hB, hInverse, hR, hWeak, Cbound, hCbound,
    hEnvelope, hRBound, _⟩ := hFactors
  have hReciprocal (e : Bool) :=
    read_is_reciprocal_contraction eb freq e (normalRead e) (hRead e)
  have hFive (e : Bool) :=
    OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets.the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets
      V eb freq e (TB e) (hDiagonal e) (hNonneg e) (normalRead e) (hReciprocal e).2
  choose Tt Ttt Tw Ttw Tww hJets using hFive
  run_tac liftM (recordBoundary "SAME_WEIGHT_AND_TIED_GRAPH_JETS")
  refine ⟨normalRead, B, R, hRead, hB, hInverse, hR, hWeak, Cbound, hCbound, hEnvelope,
    hRBound, Tt, Ttt, Tw, Ttw, Tww, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨ht, htt, hw, htw, hww, _⟩ := hJets e
    exact ⟨(hReciprocal e).1, ht, htt, hw, htw, hww⟩
  · intro e f q τ ang
    obtain ⟨_, _, _, _, _, ht, htt, hw, htw, hww, _⟩ := hJets e
    exact ⟨(hReciprocal e).2 f, ht f, htt f, hw f, htw f, hww f⟩
  · intro e f
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hSquare, _, _⟩ := hJets e
    filter_upwards [hSquare f] with t ht
    exact (hPhysical e (normalRead e f t) (Tww e f t)).mp ht.1
  · intro e κ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFormula⟩ := hJets e
    exact hFormula δ (B e) (hB e)

run_cmd recordBoundary "SAME_NORMALIZED_CARTAN_ALL_JETS"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet
