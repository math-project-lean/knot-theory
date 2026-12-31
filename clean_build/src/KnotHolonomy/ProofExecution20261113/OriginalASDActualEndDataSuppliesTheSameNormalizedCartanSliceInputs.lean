import KnotHolonomy.ProofExecution20261113.OriginalASDTrueCAndIncomingAngularModesSupplyTheirWeightedNormalInverses
import KnotHolonomy.ProofExecution20261113.OriginalASDRoundIncomingScalarKernelIsExactlyItsPhysicalCartanLine
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAngularModesNormalizeTheUniquePhysicalCartanZero
import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHessianGapBoundsTheSameScalarFrequencies
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1136:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d71f38bb2445_B1136_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

private theorem same_minimal_hessian_of_form_eq (K : Representative)
    {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
    (ha : ∀ p v, A p v ∈ su2) (ha' : ∀ p v, A' p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
    (h : A = A') :
    minimalHessian K hnu z₀ A ha hreg = minimalHessian K hnu z₀ A' ha' hreg' := by
  subst A'
  rfl

private def kernelOrthogonalGap {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (T : L →ₗ.[ℝ] L) (gap : ℝ) : Prop :=
  ∀ x : T.domain, (∀ z : T.domain, T z = 0 → inner ℝ (x : L) (z : L) = 0) →
    gap * ‖(x : L)‖ ≤ ‖T x‖

private theorem same_two_colors_zero_graph
    {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (L × L)) (T : V →ₗ.[ℂ] V)
    (squared : L → L → Prop) (f : L)
    (hGraph : ∀ x y, (x,y) ∈ T.graph ↔
      squared (read x).fst (read y).fst ∧ squared (read x).snd (read y).snd)
    (hZero : ∀ x, squared x 0 ↔ ∃ c : ℝ, x = c • f) (x : V) :
    (x,0) ∈ T.graph ↔ ∃ a b : ℝ, (read x).fst = a • f ∧ (read x).snd = b • f := by
  simp only [hGraph, map_zero, WithLp.zero_fst, WithLp.zero_snd, hZero]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a,b,ha,hb⟩
  · rintro ⟨a,b,ha,hb⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

run_cmd recordBoundary "EXACT_HESSIAN_TRANSPORT_AND_TWO_COLOR_ZERO"


set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_actual_original_boundary_and_selected_weight_supply_the_same_cartan_spectral_data :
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
          S.GeometryConditions → 0 < S.delta false → S.delta false < gamma →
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
          let cyl := UnitS3 × Completion.PositiveTime;
          let off := fun z : cyl => ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk);
          let EndK := ASDGeometry.endKnot (K := K) false;
          let color := FixedCone.referenceColor;
          let target := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification.val.symm color;
          ∀ region : Set P, IsOpen region →
            (∀ q, q ∈ region ↔ ∃ (z : cyl) (hz : off z),
              1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = q) →
            ∃ ζ : ASDAdjoint.CovariantTensor S.bundle 0,
              ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
                (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) region ∧
              (∀ q ∈ region, ‖ζ q 0‖ = 1 ∧
                KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q (ζ q 0) = target ∧
                ∀ v : TangentSpace (𝓡 4) q,
                  CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ζ
                    1 q (fun _ => v) = 0) ∧
              (∀ q ∉ region, ζ q 0 = 0) ∧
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
                      ∀ (delta : ℝ) (e : Bool) (x y : Lp (α := ℝ) V 2 (volume : Measure ℝ)),
                        modalCompactWeakNormal eb (freq e) (normalShift delta e) x y ↔
                        modalCompactWeakNormal oldEb (oldFreq e) (normalShift delta e) x y

:= by
  classical
  intro m hm lambda a b ha hab hb hLower
  obtain ⟨N₀,hN₀,hSupply⟩ :=
    OriginalASDTrueCAndIncomingAngularModesSupplyTheirWeightedNormalInverses.the_same_physical_angular_modes_supply_the_true_weighted_normal_inverses
      m hm lambda ha hab hb hLower
  let threshold := max (1 / (b - a)) (1 / boundaryGap a b)
  obtain ⟨M,hM⟩ := exists_nat_gt threshold
  let N := max N₀ M
  have hN₀N : N₀ ≤ N := le_max_left _ _
  have hMN : M ≤ N := le_max_right _ _
  refine ⟨N,hN₀.trans_le hN₀N,?_⟩
  intro ν hνN ell hFrequency hν z₀ K Ku C
  have hMν : (M : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hMN.trans hνN
  have hLarge : threshold < (ν : ℝ) := hM.trans_le hMν
  have hInterval : lambda.val ∈ Icc a b := lambda.property
  obtain ⟨Ain,_,hAinValue,hAinFlat,hAinNormal,_,_,_,_,_,_,_,hCartan,
    etaR,hEtaR,hGapR,_⟩ :=
    OriginalASDRoundIncomingScalarKernelIsExactlyItsPhysicalCartanLine.the_original_round_incoming_scalar_kernel_is_its_exact_cartan_line
      K ν hν ell (z₀ false) a b lambda.val ha hab hb hInterval hLarge hFrequency
  obtain ⟨etaC,hEtaC,hGapC⟩ :=
    OriginalASDEndHessianCylinderParametrix.end_positive_gap m hm ν hν hLarge (z₀ true) lambda true
  let TR := minimalHessian Ku hν (z₀ false) Ain.val Ain.property.1 Ain.property.2
  let TC := minimalHessian K hν (z₀ true) C.form C.mem_su2 C.smooth
  have hKernelC (x : FixedCone.H K (ν : ℝ)) : (x,0) ∈ TC.graph → x = 0 := by
    have hC :=
      OriginalASDEndHessianCylinderParametrix.original_rc_normalized_native_hessian_has_its_maximal_domain_and_kernel
        m hm ν hν hLarge (z₀ true) lambda hLower
    exact (hC.2.2.2.1 x).mp
  let eta (e : Bool) := if e then etaC else etaR
  let gamma := min etaR etaC
  have hGamma : 0 < gamma := lt_min hEtaR hEtaC
  refine ⟨Ain,gamma,hGamma,hAinNormal,hAinFlat,?_⟩
  run_tac liftM (recordBoundary "SAME_ACTUAL_INCOMING_OUTGOING_GAPS_BEFORE_RAW")
  intro disk S hIn hOut hNormal hFlat hGeometry _hWeightPos _hWeight G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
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
  intro cyl off EndK color target region hOpen hRegion
  have hDiag (p : Complement Ku) (v : TangentSpace (𝓡 3) p) :
      ∃ c : ℝ, (S.boundary false).val p v = c • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    rw [hIn]
    exact ⟨_,hAinValue p v⟩
  obtain ⟨ζ,hSmooth,hValue,hOff,hAction⟩ :=
    OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection.the_actual_incoming_framing_supplies_its_unit_parallel_cartan
      S hGeometry hDiag region hOpen hRegion
  refine ⟨ζ,hSmooth,hValue,hOff,hAction,?_⟩
  intro Kb A baseVol EndR EndH H V
  obtain ⟨oldEb,readScalar,oldFreq,iota,TB,hRepr,hImag,hSelf,hIota,hNonneg,hFinite,hSquareZero,
    hGraph,hCoordinate,hOldMode,_⟩ :=
    hSupply ν (hN₀N.trans hνN) ell hFrequency S hOut hNormal hFlat hν z₀
  run_tac liftM (recordBoundary "SAME_PHYSICAL_SECTION_AND_ANGULAR_GRAPH")
  have hHFalse : H false = TR :=
    congrArg (fun X : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection Ku =>
      minimalHessian Ku hν (z₀ false) X.val X.property.1 X.property.2) hIn
  have hHTrue : H true = TC :=
    same_minimal_hessian_of_form_eq K hν (z₀ true) (A true).val C.form
      (A true).property.1 C.mem_su2 (A true).property.2 C.smooth hOut
  have hPosEta (e : Bool) : 0 < eta e := by
    cases e
    · exact hEtaR
    · exact hEtaC
  have hGap (e : Bool) : kernelOrthogonalGap (H e) (eta e) := by
    cases e
    · rw [hHFalse]
      exact hGapR
    · rw [hHTrue]
      exact hGapC
  have hOutGraph (x : EndH true) : (x,0) ∈ (H true).graph → x = 0 := by
    rw [hHTrue]
    exact hKernelC x
  have hBands :=
    (OriginalASDPhysicalHessianGapBoundsTheSameScalarFrequencies.the_same_actual_hessian_gaps_control_the_actual_scalar_angular_frequencies
      V (fun e => ↥(EndR e)) (fun e => ↥(EndH e)) H iota readScalar TB oldEb oldFreq eta hSelf hPosEta hGap hOutGraph
      hGraph hOldMode hNonneg).2.2
  have hGapModes (e : Bool) (j : ℕ) : gamma ≤ oldFreq e j ∨
      e = false ∧ oldFreq e j = 0 := hBands e j
  obtain ⟨fCartan,hCartanAE,hCartanNe,hCartanIota⟩ := hCartan
  obtain ⟨_,hKernelR⟩ := hCartanIota (iota false) (hIota false)
  let squared (e : Bool) (x y : EndR e) :=
    ∃ k : EndH e, (iota e x,k) ∈ (H e).graph ∧ (k,iota e y) ∈ (H e).graph
  have hScalarZero (x : EndR false) : squared false x 0 ↔ ∃ c : ℝ, x = c • fCartan := by
    have hk : (iota false x,0) ∈ (H false).graph ↔ ∃ c : ℝ, x = c • fCartan := by
      rw [hHFalse]
      exact hKernelR x
    exact (hSquareZero false x).trans hk
  have hOldDiagonal (e : Bool) (x y : V) : (x,y) ∈ (TB e).graph ↔
      ∀ j, oldEb.repr y j = ((oldFreq e j : ℂ)^2) * oldEb.repr x j := by
    simpa only [hRepr] using hCoordinate e x y
  have hBothZero := same_two_colors_zero_graph (readScalar false) (TB false)
    (squared false) fCartan (hGraph false) hScalarZero
  obtain ⟨perm,phase,eb,hPhase,hOnlyZero,hBasis,_hRephased,hFreqZero,hNewBands,
    hNormalized,hNewDiagonal,hNewMode,hWeakInvariant⟩ :=
    OriginalASDSameAngularModesNormalizeTheUniquePhysicalCartanZero.the_same_two_color_graph_has_its_unique_normalized_cartan_zero_mode
      V (fun e => ↥(EndR e)) readScalar hImag oldEb TB oldFreq gamma hGamma hGapModes hOldDiagonal
      fCartan hCartanNe hBothZero
  let freq (e : Bool) (j : ℕ) := oldFreq e (perm j)
  have hFreqNonneg (e : Bool) (j : ℕ) : 0 ≤ freq e j := hNonneg e (perm j)
  have hFreqFinite (e : Bool) (cap : ℝ) : Set.Finite {j : ℕ | freq e j ≤ cap} :=
    (hFinite e cap).preimage_embedding perm.toEmbedding
  run_tac liftM (recordBoundary "SAME_CANONICAL_CARTAN_ZERO_AND_REINDEXED_GRAPH")
  refine ⟨eb,readScalar,freq,iota,TB,hImag,hSelf,hIota,hFreqNonneg,hFreqFinite,hSquareZero,hGraph,
    hNewDiagonal,hNewMode,hFreqZero,hNewBands,?_⟩
  let : IsFiniteMeasure (baseVol false) := patchedConeMeasure_isFinite Ku hν
  have hc : MemLp (fun _ : Complement (Kb false) => FixedCone.referenceColor) 2 (baseVol false) :=
    memLp_const _
  let f : EndR false := hc.toLp _
  have hf : f = fCartan := Lp.ext (hc.coeFn_toLp.trans hCartanAE.symm)
  have hfPos : 0 < ‖f‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (fun hz => hCartanNe (hf.symm.trans hz)))
  have hfNormalized : readScalar false (eb 0) = WithLp.toLp 2 (‖f‖⁻¹ • f,0) := by
    rw [hf]
    exact hNormalized
  exact ⟨hc,hfPos,hfNormalized,oldEb,oldFreq,perm,phase,hPhase,hOnlyZero,hBasis,
    fun _ _ => rfl,hWeakInvariant⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs
