import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarPerturbationActsOnTheCartanColumn

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1014:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_231e5101a111_B1014_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1014" then
    IO.FS.withFile "B1014_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open OriginalASDScalarLaplacianPerturbationInActualCFCJets
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

private abbrev Jet (r p k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p k

private def oneFormProductLower (r : ℕ) (d : Fin 4 → ℝ) :
    Jet r 1 0 →L[ℝ] Jet r 1 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun idx =>
        d (idx.1 (0 : Fin 2)) * x (![idx.1 (1 : Fin 2)],idx.2))
      map_add' := by
        intro x y
        apply PiLp.ext
        intro idx
        simp only [PiLp.add_apply, mul_add]
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro idx
        change d (idx.1 (0 : Fin 2)) * (c * x (![idx.1 (1 : Fin 2)],idx.2)) =
          c * (d (idx.1 (0 : Fin 2)) * x (![idx.1 (1 : Fin 2)],idx.2))
        ring }

private def oneFormProductLowerFamily (r : ℕ) :
    (Fin 4 → ℝ) →L[ℝ] Jet r 1 0 →L[ℝ] Jet r 1 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := oneFormProductLower r
      map_add' := by
        intro b c
        apply ContinuousLinearMap.ext
        intro x
        apply PiLp.ext
        intro idx
        change (b (idx.1 (0 : Fin 2)) + c (idx.1 (0 : Fin 2))) * x (![idx.1 (1 : Fin 2)],idx.2) =
          b (idx.1 (0 : Fin 2)) * x (![idx.1 (1 : Fin 2)],idx.2) +
            c (idx.1 (0 : Fin 2)) * x (![idx.1 (1 : Fin 2)],idx.2)
        ring
      map_smul' := by
        intro c b
        apply ContinuousLinearMap.ext
        intro x
        apply PiLp.ext
        intro idx
        change (c * b (idx.1 (0 : Fin 2))) * x (![idx.1 (1 : Fin 2)],idx.2) =
          c * (b (idx.1 (0 : Fin 2)) * x (![idx.1 (1 : Fin 2)],idx.2))
        ring }

private theorem boundedField_memLp
    {P : Type} [MeasurableSpace P] {μ : Measure P} {p : ℝ≥0∞}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : P → E →L[ℝ] F) (hB : AEStronglyMeasurable B μ)
    (C : ℝ) (hBound : ∀ q, ‖B q‖ ≤ C)
    (f : P → E) (hf : MemLp f p μ) :
    MemLp (fun q => B q (f q)) p μ := by
  have hm : AEStronglyMeasurable (fun q => B q (f q)) μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
      hB hf.aestronglyMeasurable
  apply hf.of_le_mul (c := C) hm
  exact Eventually.of_forall fun q => ((B q).le_opNorm (f q)).trans
    (mul_le_mul_of_nonneg_right (hBound q) (norm_nonneg _))

set_option linter.style.haveILetI false in
private theorem nativeOneFormJetProduct
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (q : ASDGeometry.Complement G) (v w : TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (fun p => φ p • T p) 1 q ![v,w] =
      φ q • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q ![v,w] +
        mvfderiv (𝓡 4) φ q v • T q (fun _ => w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D φ hφ T hT q v w
  let V := fun p => φ p • T p
  have hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V :=
    original_smooth_scalar_mul_tensor E J φ hφ 1 T hT
  obtain ⟨X, hX, hXq⟩ := original_global_smooth_vector_field_with_value q v
  obtain ⟨Y, hY, hYq⟩ := original_global_smooth_vector_field_with_value q w
  let fields : Fin 2 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := ![X,Y]
  have hfields (i : Fin 2) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,fields i p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) Set.univ := by
    fin_cases i
    · exact hX.contMDiffOn
    · exact hY.contMDiffOn
  have hPos (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,fields i p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    ((hfields i).contMDiffAt (by simp)).mdifferentiableAt (by simp)
  have hv (a : ASDAdjoint.CovariantTensor E 1)
      (ha : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a) :
      CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val a 1 fields q =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] := by
    have he := AdjointHigherCovariantJets.iteratedCovariantJet_eq_smoothJetTensor_on E J g A D
      a ha 1 Set.univ isOpen_univ fields hfields q (Set.mem_univ q)
    have hargs : (fun i : Fin 2 => fields i q) = ![X q,Y q] := by
      funext i
      fin_cases i <;> rfl
    change CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val a 1 fields q =
      AdjointHigherCovariantJets.smoothJetTensor E J g A D a ha 1 q (fun i : Fin 2 => fields i q) at he
    rw [hargs, congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D a ha 1 q) _] at he
    exact he
  have hprod := actual_covariant_tensor_step_weight_leibniz E J g A D φ hφ 1 T hT q fields hPos
  have hTail : (fun i : Fin 1 => fields i.succ q) = fun _ => Y q := by
    funext i
    fin_cases i
    rfl
  change CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val V 1 fields q =
    φ q • CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T 1 fields q +
      mvfderiv (𝓡 4) φ q (X q) • T q (fun i : Fin 1 => fields i.succ q) at hprod
  rw [hv V hV,hv T hT,hTail,hXq,hYq] at hprod
  exact hprod

run_cmd recordBoundary "ORIGINAL_NATIVE_ONEFORM_FIRST_JET_PRODUCT"
private theorem mixedBilinear_memLp
    {P : Type} [MeasurableSpace P] {μ : Measure P}
    {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) (a : P → E) (f : P → F)
    (ha : MemLp a ∞ μ) (hf : MemLp f 2 μ) :
    MemLp (fun q => B (a q) (f q)) 2 μ := by
  obtain ⟨R, hR⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ B a ha
  have hEq : (fun q => R (hf.toLp f) q) =ᵐ[μ] fun q => B (a q) (f q) := by
    refine (hR (hf.toLp f)).trans ?_
    filter_upwards [hf.coeFn_toLp] with q hq
    exact congrArg (fun x => B (a q) x) hq
  exact (memLp_congr_ae hEq).mp (Lp.memLp (R (hf.toLp f)))

private theorem transferScalarToFirst
    {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) (c : ℝ) (a : E) (f : F) :
    B a (c • f) = B (c • a) f := by
  rw [(B a).map_smul, B.map_smul, ContinuousLinearMap.smul_apply]

run_cmd recordBoundary "MIXED_LINFTY_L2_PRODUCTS_AND_EXACT_BILINEAR_SCALAR_TRANSFER"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_relative_scalar_laplacian_maps_bounded_reference_jets_into_the_weighted_target :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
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
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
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
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z))
    →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  ∀ (region : Bool → Set P),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
      let g := S.metricData.metric;
      let b := ASDDomains.coefficientBasis;
      let μ := S.measure;
      let φ := S.weight;
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint g Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint g Ac DA;
      ∀ (T : Tensor 0), CovariantSobolev.SmoothTensor Adj T →
        MemLp (CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T 0) ∞ μ →
        MemLp (CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T 1) ∞ μ →
        MemLp (CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹)
          (ΔA T - Δref T)) 2 μ := by
  intro K disk ν omega S hS _hFlat hW P
  let G := S.completion
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro Adj AdjV _Tan _AdjMap _TanMap _preferredAdj _fixedAdj _preferredTan _fixedTan hFrames hLift
  intro W Tensor Phys region hOpen hRegion A aRef aH _hAReal hAWeighted Aref Dref Ac
  intro _Aactual _hAc DA model g b μ φ Δref ΔA T hT hT0 hT1
  let E := S.bundle
  let J := S.adjoint
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let Jt (p k : ℕ) (T : Tensor p) : P → Jet r p k :=
    CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T k
  let normalize (p : ℕ) (T : Tensor p) : Tensor p := fun q => (φ q)⁻¹ • T q
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) := hφ.inv₀ hNe
  have hRecover (p : ℕ) (T : Tensor p) : (fun q => φ q • normalize p T q) = T := by
    funext q
    change φ q • ((φ q)⁻¹ • T q) = T q
    rw [smul_smul, mul_inv_cancel₀ (hNe q), one_smul]
  have hNormalizeSmooth (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor Adj T) :
      CovariantSobolev.SmoothTensor Adj (normalize p T) :=
    original_smooth_scalar_mul_tensor E J _ hφInv p T hT
  let dφ (q : P) (i : Fin 4) := mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)
  let dlog (q : P) (i : Fin 4) := (φ q)⁻¹ * dφ q i

  obtain ⟨B, _, _, hdlog, _, _, hdlogBound, _⟩ :=
    same_original_raw_supplies_actual_normalized_weight_coefficients S hS hW
      (fun q => (hFrames q).2.2.2) hLift region hOpen hRegion
  run_tac liftM (recordBoundary "SAME_ORIGINAL_POSITIVE_WEIGHT_AND_BOUNDED_LOG_DERIVATIVE")
  have hSmoothA : CovariantSobolev.SmoothTensor Adj aRef :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref aRef DA
  let aNorm := normalize 1 aRef
  have hSmoothANorm := hNormalizeSmooth 1 aRef hSmoothA
  let a0 := Jt 1 0 aRef
  let a1 := Jt 1 1 aRef
  let aN0 := Jt 1 0 aNorm
  let aN1 := Jt 1 1 aNorm
  have hA0Bound : MemLp a0 ∞ μ := by
    let readA (q : P) : Jet r 1 0 :=
      CFCMetricReadout.originalTensorReadout (V := AdjV) Adj g q b (aRef q)
    have h : MemLp readA ∞ μ :=
      same_original_raw_actual_aRef_has_original_CFC_Linfty S hS hW aRef aH hAWeighted
    have he : a0 = readA := by
      funext q
      apply PiLp.ext
      intro idx
      simp only [a0, Jt, readA, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self, PiLp.toLp_apply, one_mul] <;> rfl
    exact he.symm ▸ h

  have hA0N : MemLp aN0 2 μ :=
    (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 1 S.order
      φ hφ hPos aH aRef hSmoothA hAWeighted ⟨0, by have := hS.order_admissible; omega⟩).2
  have hA1N : MemLp aN1 2 μ :=
    (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 1 S.order
      φ hφ hPos aH aRef hSmoothA hAWeighted ⟨1, by have := hS.order_admissible; omega⟩).2
  have hJetProduct (q : P) : a1 q =
      φ q • aN1 q + oneFormProductLowerFamily r (dφ q) (aN0 q) := by
    apply PiLp.ext
    intro idx
    let v := CovariantSobolev.metricFrame g q (idx.1 (0 : Fin 2))
    let w := CovariantSobolev.metricFrame g q (idx.1 (1 : Fin 2))
    have hargs : (fun j : Fin 2 => CovariantSobolev.metricFrame g q (idx.1 j)) = ![v,w] := by
      funext j
      fin_cases j <;> rfl
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    have hj := nativeOneFormJetProduct E J g Aref Dref φ hφ aNorm hSmoothANorm q v w
    have hEqT : (fun q => φ q • aNorm q) = aRef := hRecover 1 aRef
    rw [hEqT] at hj
    have hq := congrArg (fun a : AdjV q => R a idx.2) hj
    simp only [R.map_add, R.map_smul, PiLp.add_apply, PiLp.smul_apply] at hq
    have hLo : aN0 q (![idx.1 (1 : Fin 2)],idx.2) = R (aNorm q (fun _ => w)) idx.2 := by
      have hu : (fun j : Fin 1 => CovariantSobolev.metricFrame g q (![idx.1 (1 : Fin 2)] j)) =
          fun _ => w := by
        funext j
        fin_cases j
        rfl
      simp only [aN0, Jt, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul,
        CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self, hu]
      rfl
    have hRd (t : Tensor 1) : Jt 1 1 t q idx =
        R (CovariantSobolev.jetAt Adj g Dref.val t 1 q ![v,w]) idx.2 := by
      change 1 * (R (CovariantSobolev.jetAt Adj g Dref.val t 1 q
        (fun j : Fin 2 => CovariantSobolev.metricFrame g q (idx.1 j)))) idx.2 = _
      rw [one_mul, hargs]
    change Jt 1 1 aRef q idx =
      φ q * Jt 1 1 aNorm q idx + dφ q (idx.1 (0 : Fin 2)) * aN0 q (![idx.1 (1 : Fin 2)],idx.2)
    rw [hRd, hRd, hLo]
    exact hq
  have hA0Value (q : P) : aN0 q = (φ q)⁻¹ • a0 q :=
    original_zero_jet_variable_scalar_mul E J g Aref Dref (fun p => (φ p)⁻¹) 1 aRef q
  let lower := oneFormProductLowerFamily r
  let a1Weighted (q : P) := (φ q)⁻¹ • a1 q
  have hA1Value (q : P) : a1Weighted q = aN1 q + lower (dlog q) (aN0 q) := by
    have hd : dlog q = (φ q)⁻¹ • dφ q := rfl
    have hLower : (φ q)⁻¹ • oneFormProductLowerFamily r (dφ q) (aN0 q) =
      lower (dlog q) (aN0 q) := by
      rw [hd, map_smul, ContinuousLinearMap.smul_apply]
    change (φ q)⁻¹ • a1 q = _
    rw [hJetProduct, smul_add, smul_smul, inv_mul_cancel₀ (hNe q), one_smul, hLower]
  have hA1Weighted : MemLp a1Weighted 2 μ := by
    have hLow : MemLp (fun q => lower (dlog q) (aN0 q)) 2 μ :=
      boundedField_memLp (fun q => lower (dlog q))
        (lower.continuous.comp_aestronglyMeasurable hdlog.aestronglyMeasurable)
        (‖lower‖ * B)
        (fun q => (lower.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdlogBound q) (norm_nonneg _)))
        aN0 hA0N
    exact (memLp_congr_ae (Eventually.of_forall hA1Value)).mpr (hA1N.add hLow)
  run_tac liftM (recordBoundary "SAME_NORMALIZED_CONNECTION_ZERO_AND_FIRST_JETS_IN_L2")
  obtain ⟨Kmix, Kdiv, _, _, hPerturbation⟩ :=
    same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value S
  let t0 := Jt 0 0 T
  let t1 := Jt 0 1 T
  let TN := normalize 0 T
  let tPhysical : Tensor 0 := fun q => φ q • TN q
  have hTRecover : tPhysical = T := hRecover 0 T
  have hTNorm (q : P) : Jt 0 0 TN q = (φ q)⁻¹ • t0 q :=
    original_zero_jet_variable_scalar_mul E J g Aref Dref (fun p => (φ p)⁻¹) 0 T q
  let gradNative := CovariantSobolev.weightedJet Adj g Dref.val b (fun q => (φ q)⁻¹) tPhysical 1
  have hTGrad (q : P) : gradNative q = (φ q)⁻¹ • t1 q := by
    change CovariantSobolev.weightedJet Adj g Dref.val b (fun q => (φ q)⁻¹) tPhysical 1 q = _
    rw [hTRecover]
    apply PiLp.ext
    intro idx
    simp only [t1, Jt, CovariantSobolev.weightedJet, PiLp.toLp_apply, PiLp.smul_apply, one_mul]
    rfl
  let C₁ := originalCFCOneFormCommutatorBilinear r b
  let weightedOut (U : Tensor 0) := CovariantWeakSobolev.weightedTensor Adj g b (fun q => (φ q)⁻¹)
    (ΔA U - Δref U)
  have hFormula := hPerturbation model aRef DA TN (hNormalizeSmooth 0 T hT) φ hφ hNe
  have hOut (q : P) : weightedOut T q =
      Kdiv (a1Weighted q) (t0 q) + (2 : ℝ) • Kmix (aN0 q) (t1 q) +
        Kmix (a0 q) (C₁ (aN0 q) (t0 q)) := by
    have h := (hFormula q).2
    change weightedOut tPhysical q =
      Kdiv (a1 q) (Jt 0 0 TN q) + (2 : ℝ) • Kmix (a0 q) (gradNative q) +
        Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 TN q)) at h
    rw [hTNorm q, hTGrad q,
      transferScalarToFirst Kdiv ((φ q)⁻¹) (a1 q) (t0 q),
      transferScalarToFirst Kmix ((φ q)⁻¹) (a0 q) (t1 q),
      transferScalarToFirst C₁ ((φ q)⁻¹) (a0 q) (t0 q), ← hA0Value q] at h
    exact (congrArg (fun U => weightedOut U q) hTRecover).symm.trans h
  run_tac liftM (recordBoundary "B1000_LITERAL_THREE_TERMS_WITH_WEIGHT_ON_ACTUAL_A_JETS")
  have hDiv : MemLp (fun q => Kdiv (a1Weighted q) (t0 q)) 2 μ :=
    mixedBilinear_memLp Kdiv.flip t0 a1Weighted hT0 hA1Weighted
  have hMix : MemLp (fun q => Kmix (aN0 q) (t1 q)) 2 μ :=
    mixedBilinear_memLp Kmix.flip t1 aN0 hT1 hA0N
  have hInner : MemLp (fun q => C₁ (aN0 q) (t0 q)) 2 μ :=
    mixedBilinear_memLp C₁.flip t0 aN0 hT0 hA0N
  have hQuad : MemLp (fun q => Kmix (a0 q) (C₁ (aN0 q) (t0 q))) 2 μ :=
    mixedBilinear_memLp Kmix a0 _ hA0Bound hInner
  exact (memLp_congr_ae (Eventually.of_forall hOut)).mpr
    ((hDiv.add (hMix.const_smul (2 : ℝ))).add hQuad)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarPerturbationActsOnTheCartanColumn
