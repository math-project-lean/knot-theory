import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1006:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7eca5bca5b66_B1006_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1006" then
    IO.FS.withFile "B1006_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open OriginalASDScalarLaplacianPerturbationInActualCFCJets
open OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

local instance fourLpNormedFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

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

private theorem weight_memLp
    {P : Type} [MeasurableSpace P] {μ : Measure P} {p : ℝ≥0∞}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : P → ℝ) (hφ : AEStronglyMeasurable φ μ) (hle : ∀ q, ‖φ q‖ ≤ 1)
    (f : P → V) (hf : MemLp f p μ) :
    MemLp (fun q => φ q • f q) p μ := by
  apply hf.of_le_mul (c := 1) (hφ.smul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun q => by
    change ‖φ q • f q‖ ≤ 1 * ‖f q‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hle q) (norm_nonneg _)

run_cmd recordBoundary "ACTUAL_BOUNDED_FIRST_JET_SCALAR_PRODUCT_MAPS"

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

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_DA_is_the_actual_low_weighted_scalar_operator :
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
    ∀ (X Y : Type v)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      ∃ (L₀ Lref Pert : X →L[ℝ] Y),
        L₀ = Lref + Pert ∧
        ∀ x, CovariantSobolev.SmoothTensor Adj (readX x) →
          ∀ᵐ q ∂S.measure,
            readY (Lref x) q 0 = Δref (readX x) q 0 ∧
            readY (Pert x) q 0 = ΔA (readX x) q 0 - Δref (readX x) q 0 ∧
            readY (L₀ x) q 0 = ΔA (readX x) q 0 := by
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
  intro _Aactual _hAc DA model X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY Δref ΔA
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let φ := S.weight
  let r := ASDDomains.coefficientDimension
  let b := ASDDomains.coefficientBasis
  let Jt (p k : ℕ) (T : Tensor p) : P → Jet r p k :=
    CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T k
  let normalize (p : ℕ) (T : Tensor p) : Tensor p := fun q => (φ q)⁻¹ • T q
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hNe (q : P) : φ q ≠ 0 := (hPos q).ne'
  have hφBound (q : P) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (hPos q)]
    exact (hW.1.2.1 q).2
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
  let zeroth (q : P) := (φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q
  obtain ⟨B, hB, hdφ, hdlog, hzeroth, hdφBound, hdlogBound, hzerothBound⟩ :=
    same_original_raw_supplies_actual_normalized_weight_coefficients S hS hW
      (fun q => (hFrames q).2.2.2) hLift region hOpen hRegion
  run_tac liftM (recordBoundary "SAME_PHYSICAL_WEIGHT_AND_BOUNDED_NORMALIZED_COEFFICIENTS")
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
  have hA0N : MemLp aN0 4 μ := by
    have ho : 0+1 ≤ S.order := by have := hS.order_admissible; omega
    have hLp := same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 0 S.order ho aH
    exact (memLp_congr_ae
      (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 1 S.order
        φ hφ hPos aH aRef hSmoothA hAWeighted ⟨0, by omega⟩).1).mp hLp
  have hA1N : MemLp aN1 4 μ := by
    have ho : 1+1 ≤ S.order := by have := hS.order_admissible; omega
    have hLp := same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS 1 1 S.order ho aH
    exact (memLp_congr_ae
      (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 1 S.order
        φ hφ hPos aH aRef hSmoothA hAWeighted ⟨1, by omega⟩).1).mp hLp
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
  have hA1Bound : MemLp a1 4 μ := by
    let D := oneFormProductLowerFamily r
    have hMul : MemLp (fun q => D (dφ q) (aN0 q)) 4 μ :=
      boundedField_memLp (fun q => D (dφ q))
        (D.continuous.comp_aestronglyMeasurable hdφ.aestronglyMeasurable)
        (‖D‖ * B)
        (fun q => (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdφBound q) (norm_nonneg _)))
        aN0 hA0N
    have hMain : MemLp (fun q => φ q • aN1 q) 4 μ :=
      weight_memLp φ hφ.continuous.measurable.aestronglyMeasurable hφBound aN1 hA1N
    exact (memLp_congr_ae (Eventually.of_forall hJetProduct)).mpr (hMain.add hMul)
  let a1Lp := hA1Bound.toLp a1
  run_tac liftM (recordBoundary "SAME_PHYSICAL_AREF_LINFTY_AND_PHYSICAL_FIRST_JET_L4")
  obtain ⟨Kmix, Kdiv, _, _, hPerturbation⟩ :=
    same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value S
  obtain ⟨F, _, hF, _, _⟩ := original_carrier_full_jet_clm E J S.atlas g μ Aref Dref hS.volume
    0 2 φ hNe X encX readX hPhysX hLinearX
  let Z0 : X →L[ℝ] Lp (Jet r 0 0) 2 μ := originalJetComponent μ F (0 : Fin 3)
  let Z1 : X →L[ℝ] Lp (Jet r 0 1) 2 μ := originalJetComponent μ F (1 : Fin 3)
  let Z2 : X →L[ℝ] Lp (Jet r 0 2) 2 μ := originalJetComponent μ F (2 : Fin 3)
  obtain ⟨Z04, hZ04⟩ := same_original_raw_carrier_has_actual_higher_jet_L4_clm S hS hW
    0 0 2 (by omega) X encX readX hPhysX hLinearX
  have hJet (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T)
      (hXT : Phys 0 2 φ (encX x) T) (j : Fin 3) :
      (fun q : P => originalJetComponent μ F j x q) =ᵐ[μ] Jt 0 j.val (normalize 0 T) := by
    have hj := (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 0 2
      φ hφ hPos (encX x) T hT hXT j).1
    rw [originalJetComponent_value, hF]
    exact hj
  have hJ04 (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T)
      (hXT : Phys 0 2 φ (encX x) T) :
      (fun q : P => Z04 x q) =ᵐ[μ] Jt 0 0 (normalize 0 T) :=
    (hZ04 x).trans
      (same_smooth_normalized_physical_value_has_all_its_actual_closure_jets S hS 0 2
        φ hφ hPos (encX x) T hT hXT (0 : Fin 3)).1
  obtain ⟨GradLow, _, hGradLow⟩ := actual_bounded_first_jet_lower_L2_operator μ r dlog hdlog B hB.le hdlogBound
  obtain ⟨RefFirst, _, hRefFirst⟩ :=
    actual_bounded_first_jet_metric_contraction_L2_operator μ r dlog hdlog B hB.le hdlogBound
  obtain ⟨RefZero, _, hRefZero⟩ := bounded_real_scalar_L2_multiplier μ (F := Jet r 0 0)
    zeroth hzeroth (4*B) (mul_nonneg (by norm_num) hB.le) hzerothBound
  let trace := scalarSecondJetTrace r
  let ref2 := (trace.compLpL 2 μ).comp Z2
  let ref1 := RefFirst.comp Z1
  let ref0 := RefZero.comp Z0
  let Nref := ref2 + ref1 + ref0
  obtain ⟨Mix, hMix⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    μ Kmix a0 hA0Bound
  let C₁ := originalCFCOneFormCommutatorBilinear r b
  obtain ⟨QuadInner, hQuadInner⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    μ C₁ a0 hA0Bound
  let Grad := Z1 + GradLow.comp Z0
  let Div := originalL4L4BilinearToL2 μ Kdiv a1Lp
  let pertD := Div.comp Z04
  let pertM := Mix.comp Grad
  let pertQ := Mix.comp (QuadInner.comp Z0)
  let Npert := pertD + (2 : ℝ) • pertM + pertQ
  run_tac liftM (recordBoundary "ACTUAL_BOUNDED_REFERENCE_AND_THREE_PERTURBATION_COMPONENT_MAPS")
  let qnorm (T : Tensor 0) := Jt 0 0 (normalize 0 T)
  let Difference (T : Tensor 0) : Tensor 0 := ΔA T - Δref T
  have hRefRead (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T)
      (hXT : Phys 0 2 φ (encX x) T) :
      (fun q : P => Nref x q) =ᵐ[μ] qnorm (Δref T) := by
    filter_upwards [trace.coeFn_compLpL (Z2 x), hRefFirst (Z1 x), hRefZero (Z0 x),
      hJet x T hT hXT (0 : Fin 3), hJet x T hT hXT (1 : Fin 3), hJet x T hT hXT (2 : Fin 3),
      Lp.coeFn_add (ref2 x) (ref1 x), Lp.coeFn_add (ref2 x + ref1 x) (ref0 x)]
      with q h2 h1 h0 hz0 hz1 hz2 hsum1 hsum2
    change (ref2 x + ref1 x + ref0 x) q = qnorm (Δref T) q
    change (ref2 x + ref1 x + ref0 x) q = (ref2 x + ref1 x) q + ref0 x q at hsum2
    change (ref2 x + ref1 x) q = ref2 x q + ref1 x q at hsum1
    rw [hsum2, hsum1]
    change (trace.compLpL 2 μ (Z2 x)) q + RefFirst (Z1 x) q + RefZero (Z0 x) q = _
    change Z0 x q = Jt 0 0 (normalize 0 T) q at hz0
    change Z1 x q = Jt 0 1 (normalize 0 T) q at hz1
    change Z2 x q = Jt 0 2 (normalize 0 T) q at hz2
    rw [h2, h1, h0, hz2, hz1, hz0]
    have h := original_weight_conjugated_delta_coefficient_identity E J g Aref Dref φ hφ hNe
      (normalize 0 T) (hNormalizeSmooth 0 T hT) q
    rw [hRecover 0 T] at h
    exact h.symm
  have hZeroValue (w : P → ℝ) (T : Tensor 0) (q : P) :
      CovariantWeakSobolev.weightedTensor Adj g b w T q =
        WithLp.toLp 2 (fun idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0 =>
          w q * (CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b (T q 0)) idx.2) := by
    apply PiLp.ext
    intro idx
    have h := show (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) from Subsingleton.elim _ _
    change w q * CovariantSobolev.metricFiberCoefficient Adj b q
      (T q (fun j : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
    rw [h]
    rfl
  have hNormValue (T : Tensor 0) (q : P) :
      qnorm T q = CovariantWeakSobolev.weightedTensor Adj g b (fun p => (φ p)⁻¹) T q := by
    have h := congrFun (original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref (normalize 0 T)) q
    change qnorm T q = _ at h
    rw [h, hZeroValue, hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change 1 * (R ((φ q)⁻¹ • T q 0)) idx.2 = (φ q)⁻¹ * (R (T q 0)) idx.2
    rw [one_mul, R.map_smul]
    rfl
  have hPertRead (x : X) (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T)
      (hXT : Phys 0 2 φ (encX x) T) :
      (fun q : P => Npert x q) =ᵐ[μ] qnorm (Difference T) := by
    let U := normalize 0 T
    let gradNative := CovariantSobolev.weightedJet Adj g Dref.val b (fun q => (φ q)⁻¹)
      (fun q => φ q • U q) 1
    have hBox := hPerturbation model aRef DA U (hNormalizeSmooth 0 T hT) φ hφ hNe
    have hGradNative (q : P) : Jt 0 1 U q + scalarFirstJetProductLower r (dlog q) (Jt 0 0 U q) =
        gradNative q := by
      have hg := (hBox q).1
      change gradNative q = _ at hg
      rw [hg]
      apply PiLp.ext
      intro idx
      have hz : (Fin.elim0 : Fin 0 → Fin 4) = 0 := Subsingleton.elim _ _
      change Jt 0 1 U q idx + dlog q (idx.1 (0 : Fin 1)) * Jt 0 0 U q (Fin.elim0,idx.2) = _
      rw [hz]
    have hGrad (x : X) :
        (fun q : P => Grad x q) =ᵐ[μ] (fun q => Z1 x q + scalarFirstJetProductLower r (dlog q) (Z0 x q)) := by
      filter_upwards [Lp.coeFn_add (Z1 x) (GradLow (Z0 x)), hGradLow (Z0 x)] with q hs hlow
      change (Z1 x + GradLow (Z0 x)) q = _
      change (Z1 x + GradLow (Z0 x)) q = Z1 x q + GradLow (Z0 x) q at hs
      rw [hs, hlow]
    filter_upwards [hJet x T hT hXT (0 : Fin 3), hJet x T hT hXT (1 : Fin 3), hJ04 x T hT hXT,
      originalL4L4BilinearToL2_has_actual_ae_value μ Kdiv a1Lp (Z04 x), hA1Bound.coeFn_toLp,
      hMix (Grad x), hMix (QuadInner (Z0 x)), hQuadInner (Z0 x), hGrad x,
      Lp.coeFn_smul (2 : ℝ) (pertM x), Lp.coeFn_add (pertD x) ((2 : ℝ) • pertM x),
      Lp.coeFn_add (pertD x + (2 : ℝ) • pertM x) (pertQ x)]
      with q hz0 hz1 hz04 hd ha1 hm hq hi hg hsm hs1 hs2
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q = _
    change (pertD x + (2 : ℝ) • pertM x + pertQ x) q =
      (pertD x + (2 : ℝ) • pertM x) q + pertQ x q at hs2
    change (pertD x + (2 : ℝ) • pertM x) q = pertD x q + ((2 : ℝ) • pertM x) q at hs1
    change ((2 : ℝ) • pertM x) q = (2 : ℝ) • pertM x q at hsm
    change Z0 x q = Jt 0 0 U q at hz0
    change Z1 x q = Jt 0 1 U q at hz1
    change pertD x q = Kdiv (a1Lp q) (Z04 x q) at hd
    change pertM x q = Kmix (a0 q) (Grad x q) at hm
    change pertQ x q = Kmix (a0 q) (QuadInner (Z0 x) q) at hq
    rw [hs2, hs1, hsm, hd, ha1, hz04, hm, hq, hg, hi, hz0, hz1, hGradNative, hNormValue]
    have he := (hBox q).2
    change CovariantWeakSobolev.weightedTensor Adj g b (fun p => (φ p)⁻¹)
      (Difference (fun q => φ q • U q)) q =
      Kdiv (a1 q) (Jt 0 0 U q) + (2 : ℝ) • Kmix (a0 q) (gradNative q) +
        Kmix (a0 q) (C₁ (a0 q) (Jt 0 0 U q)) at he
    exact he.symm.trans (congrArg (fun U₀ =>
      CovariantWeakSobolev.weightedTensor Adj g b (fun p => (φ p)⁻¹) (Difference U₀) q)
      (hRecover 0 T))
  run_tac liftM (recordBoundary "EXACT_NORMALIZED_PHYSICAL_DELTA_VALUES_ON_ALL_SMOOTH_REALIZATIONS")
  let read0 (T : Tensor 0) : P → Jet r 0 0 :=
    CovariantWeakSobolev.weightedTensor Adj g b (fun _ : P => 1) T
  run_tac liftM (recordBoundary "LITERAL_ORDER_ZERO_COEFFICIENT_READOUT_BOUND")
  have hScalarMult (d : P → ℝ) (T : Tensor 0) (q : P) :
      read0 (fun p => d p • T p) q = d q • read0 T q := by
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ : P => 1) (fun p => d p • T p) q =
      d q • CovariantWeakSobolev.weightedTensor Adj g b (fun _ : P => 1) T q
    rw [hZeroValue, hZeroValue]
    apply PiLp.ext
    intro idx
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    change 1 * (R (d q • T q 0)) idx.2 = d q * (1 * (R (T q 0)) idx.2)
    simp only [one_mul, R.map_smul, PiLp.smul_apply]
    rfl
  have hUnscale (T : Tensor 0) (q : P) : φ q • qnorm T q = read0 T q := by
    have he := congrFun (original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref (normalize 0 T)) q
    change qnorm T q = read0 (normalize 0 T) q at he
    rw [he, ← hScalarMult, hRecover 0 T]
  have hJetRead0 (T : Tensor 0) : Jt 0 0 T = read0 T :=
    original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref T
  have hFiberEq {T U : Tensor 0} (q : P) (h : read0 T q = read0 U q) : T q 0 = U q 0 := by
    let R := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj q b
    apply R.injective
    apply PiLp.ext
    intro j
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ : P => 1) T q =
      CovariantWeakSobolev.weightedTensor Adj g b (fun _ : P => 1) U q at h
    rw [hZeroValue, hZeroValue] at h
    have he := congrArg (fun x : Jet r 0 0 => x (0,j)) h
    change 1 * (R (T q 0)) j = 1 * (R (U q 0)) j at he
    simpa only [one_mul] using he
  run_tac liftM (recordBoundary "UNSCALED_PHYSICAL_FIBER_READOUT_IDENTIFIES_VALUES")
  let InCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let core (c : InCore) := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)
  let corePhys (c : InCore) : Tensor 0 := fun q => φ q • c.val.val q
  have hCoreSmooth (c : InCore) : CovariantSobolev.SmoothTensor Adj (corePhys c) :=
    original_smooth_scalar_mul_tensor E J φ hφ 0 c.val.val c.val.property.1
  have hCoreReal (c : InCore) : Phys 0 2 φ (encX (core c)) (corePhys c) := by
    have he : encX (core c) = ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c :=
      encX.apply_symm_apply _
    change read0 (corePhys c) =ᵐ[μ] (fun q => φ q •
      (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 2 (encX (core c))) q)
    rw [he]
    filter_upwards [(c.val.property.2 (0 : Fin 3)).coeFn_toLp] with q hq
    change ((ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 2
      (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 c)) q) = Jt 0 0 c.val.val q at hq
    change read0 (fun p => φ p • c.val.val p) q = _
    rw [hScalarMult, hq, hJetRead0]
  run_tac liftM (recordBoundary "PHYSICAL_SMOOTH_CORE_HAS_ACTUAL_SOURCE_REALIZATION")
  have hDense : DenseRange core := original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  obtain ⟨Z, left, _, _, hZClosed, hZ, hLeft, _, _⟩ :=
    original_zero_order_carrier_has_coefficient_dual E J S.atlas g μ Aref Dref hS.volume
      0 φ hNe Y encY readY hPhysY hLinearY
  have hSmoothRef (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T) :
      CovariantSobolev.SmoothTensor Adj (Δref T) :=
    original_scalar_native_delta_core_smooth E J g Aref Dref T hT
  have hSmoothPert (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor Adj T) :
      CovariantSobolev.SmoothTensor Adj (Difference T) := by
    have hA : CovariantSobolev.SmoothTensor Adj (ΔA T) :=
      original_scalar_native_delta_core_smooth E J g Ac DA T hT
    have hR := hSmoothRef T hT
    intro q idx
    refine ((hA q idx).sub (hR q idx)).congr ?_
    intro z hz
    let p := (extChartAt (𝓡 4) q).symm z
    let args := fun j : Fin 0 => chartFrame q z (idx j)
    let Lin := (trivializationAt Adj AdjV q).continuousLinearEquivAt ℝ p hz.2
    exact map_sub Lin (ΔA T p args) (Δref T p args)
  run_tac liftM (recordBoundary "ACTUAL_DENSE_INPUT_AND_CLOSED_ORDER_ZERO_TARGET")
  have hLiftMap (N : X →L[ℝ] Lp (Jet r 0 0) 2 μ) (D : Tensor 0 → Tensor 0)
      (hSmoothD : ∀ T, CovariantSobolev.SmoothTensor Adj T → CovariantSobolev.SmoothTensor Adj (D T))
      (hN : ∀ (x : X) (T : Tensor 0), CovariantSobolev.SmoothTensor Adj T →
        Phys 0 2 φ (encX x) T → (fun q : P => N x q) =ᵐ[μ] qnorm (D T)) :
      ∃ L : X →L[ℝ] Y, ∀ x, CovariantSobolev.SmoothTensor Adj (readX x) →
        ∀ᵐ q ∂μ, readY (L x) q 0 = D (readX x) q 0 := by
    have hRange (c : InCore) : N (core c) ∈ Set.range Z := by
      have hAE := hN (core c) (corePhys c) (hCoreSmooth c) (hCoreReal c)
      have hL : MemLp (qnorm (D (corePhys c))) 2 μ :=
        (memLp_congr_ae hAE).mp (Lp.memLp (N (core c)))
      have hNormalized : CovariantSobolev.SmoothTensor Adj (normalize 0 (D (corePhys c))) :=
        hNormalizeSmooth 0 _ (hSmoothD _ (hCoreSmooth c))
      obtain ⟨w, _, _, _, hw, _, _, _⟩ :=
        the_same_smooth_scalar_with_L2_coefficients_lies_in_the_actual_zero_jet_closure S
          (normalize 0 (D (corePhys c))) hNormalized hL
      refine ⟨encY.symm w, ?_⟩
      rw [hZ, encY.apply_symm_apply, hw]
      exact Lp.ext (hL.coeFn_toLp.trans hAE.symm)
    obtain ⟨L, _, hL⟩ := original_closed_readout_range_lift_from_dense_core
      Z left hLeft hZClosed N core hDense hRange
    refine ⟨L, ?_⟩
    intro x hx
    have hNval := hN x (readX x) hx (hPhysX x)
    have hYval : read0 (readY (L x)) =ᵐ[μ] fun q => φ q • Z (L x) q := by
      have h := hPhysY (L x)
      change read0 (readY (L x)) =ᵐ[μ] fun q => φ q •
        (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0 (encY (L x))) q at h
      rw [← hZ (L x)] at h
      exact h
    have he : Z (L x) = N x := DFunLike.congr_fun hL x
    filter_upwards [hNval, hYval] with q hq hy
    apply hFiberEq q
    change read0 (readY (L x)) q = read0 (D (readX x)) q
    change read0 (readY (L x)) q = φ q • Z (L x) q at hy
    change N x q = qnorm (D (readX x)) q at hq
    rw [hy, he, hq, hUnscale]
  obtain ⟨Lref, hLref⟩ := hLiftMap Nref Δref hSmoothRef hRefRead
  obtain ⟨Pert, hPert⟩ := hLiftMap Npert Difference hSmoothPert hPertRead
  run_tac liftM (recordBoundary "BOTH_ACTUAL_AMBIENT_MAPS_LIFTED_TO_THE_SAME_Y")
  refine ⟨Lref + Pert, Lref, Pert, rfl, ?_⟩
  intro x hx
  filter_upwards [hLref x hx, hPert x hx] with q hR hP
  refine ⟨hR, hP, ?_⟩
  have hAdd : readY (Lref x + Pert x) = readY (Lref x) + readY (Pert x) := by
    simpa only [one_smul] using hLinearY (Lref x) (Pert x) 1
  change readY (Lref x + Pert x) q 0 = ΔA (readX x) q 0
  rw [hAdd]
  change readY (Lref x) q 0 + readY (Pert x) q 0 = _
  change readY (Pert x) q 0 = ΔA (readX x) q 0 - Δref (readX x) q 0 at hP
  rw [hR, hP]
  abel

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarLaplacianIsItsActualBoundedLowOperator
