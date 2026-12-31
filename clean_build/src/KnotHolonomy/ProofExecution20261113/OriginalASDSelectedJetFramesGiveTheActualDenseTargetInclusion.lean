import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDLowTargetHasItsCompactPhysicalCoreDense
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion

universe u
open scoped MatrixOrder Matrix.Norms.L2Operator

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1045:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_FROZEN_PREDECESSORS"

local instance fourMatrixMeasurableSpace : MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin 4 → Fin 4 → ℝ))

private theorem measurable_on_countable_open_cover
    {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace F]
    (U : X → Set X) (hOpen : ∀ a, IsOpen (U a)) (hCover : ∀ a, a ∈ U a)
    (f : X → F) (hLocal : ∀ a, Measurable (fun q : U a => f q.val)) :
    Measurable f := by
  obtain ⟨C, hC, hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable U hOpen
  let : Countable C := hC.to_subtype
  intro s hs
  have hEq : f ⁻¹' s =
      ⋃ a : C, Subtype.val '' ((fun q : U a.val => f q.val) ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      have h : x ∈ ⋃ a ∈ C, U a := by
        rw [hUnion]
        exact Set.mem_iUnion.mpr ⟨x, hCover x⟩
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
      obtain ⟨haC, hxU⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨⟨a, haC⟩, ⟨⟨x, hxU⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨a, q, hq, rfl⟩ := Set.mem_iUnion.mp hx
      exact hq
  rw [hEq]
  exact MeasurableSet.iUnion fun a => (hOpen a.val).measurableSet.subtype_image (hLocal a.val hs)

private theorem fixed_tangent_expansion {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M)
    (a q : M)
    (hq : q ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).baseSet)
    (i : Fin 4) :
    let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a
    let c := (e.continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q)
    CovariantSobolev.metricFrame g q i =
      ∑ j : Fin 4, (∑ l : Fin 4, ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ l i) *
        (c (EuclideanSpace.basisFun (Fin 4) ℝ l)) j) •
        e.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  intro e c
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have h (l : Fin 4) : CovariantSobolev.tangentFrame q l =
      ∑ j : Fin 4, (c (b l)) j • e.symmL ℝ q (b j) := by
    rw [CovariantSobolev.tangentFrame,
      original_native_tangent_preferred_inverse_in_fixed_frame a q hq]
    change e.symmL ℝ q (c (b l)) = _
    have hsum : (∑ j : Fin 4, (c (b l)) j • b j) = c (b l) := b.sum_repr _
    calc
      _ = e.symmL ℝ q (∑ j : Fin 4, (c (b l)) j • b j) := congrArg _ hsum.symm
      _ = _ := by simp only [map_sum, map_smul]
  simp only [CovariantSobolev.metricFrame, h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]
  rfl

set_option linter.unusedVariables false in
theorem same_original_smooth_covariant_jet_is_measurable_in_the_actual_selected_frames :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let D := S.nativeAdjoint;
  let g := S.metricData.metric;
  let E := S.bundle;
  let μ := S.measure;
  ∀ (weight : P → ℝ), Measurable weight →
  ∀ (degree k : ℕ) (T : ASDAdjoint.CovariantTensor E degree),
    CovariantSobolev.SmoothTensor Adj T →
    Measurable
      (CovariantSobolev.weightedJet Adj g D.val ASDDomains.coefficientBasis weight T k) := by
  intro K disk ν omega S P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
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
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hTrans D g E μ weight hWeight degree k T hT
  classical
  let : BorelSpace P := ⟨rfl⟩
  let : MeasurableSpace (Model 4) := borel (Model 4)
  let : BorelSpace (Model 4) := ⟨rfl⟩
  let : MeasurableSpace Adj := borel Adj
  let : BorelSpace Adj := ⟨rfl⟩
  let : MeasurableSpace AdjMap := borel AdjMap
  let : BorelSpace AdjMap := ⟨rfl⟩
  let : MeasurableSpace TanMap := borel TanMap
  let : BorelSpace TanMap := ⟨rfl⟩
  let et (a : P) := trivializationAt (Model 4) Tan a
  let ea (a : P) := trivializationAt Adj AdjV a
  let U (a : P) := (et a).baseSet ∩ (ea a).baseSet
  have hOpen (a : P) : IsOpen (U a) := (et a).open_baseSet.inter (ea a).open_baseSet
  have hCover (a : P) : a ∈ U a :=
    ⟨mem_baseSet_trivializationAt _ _ a, mem_baseSet_trivializationAt _ _ a⟩
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let R : P → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    (CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹
  have hR : Measurable R :=
    original_real_matrix_nonsingular_inverse_measurable.comp
      (original_real_four_matrix_cfc_sqrt_measurable.comp
        (original_actual_preferred_metric_gram_measurable g (fun a => (hTrans a).2.2.2)))
  let s := CovariantSobolev.tensorRank degree k
  let Z := AdjointHigherCovariantJets.smoothJetTensor E S.adjoint g S.reference.val.val D T hT k
  have hZ : CovariantSobolev.SmoothTensor Adj Z :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E S.adjoint g S.reference.val.val D T hT k
  have hJet (q : P) (v : Fin s → Tan q) :
      CovariantSobolev.jetAt Adj g D.val T k q v = Z q v :=
    (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      E S.adjoint g S.reference.val.val D T hT k q) v).symm
  let z (I : Fin s → Fin 4) (q : P) : AdjV q :=
    Z q (fun l => CovariantSobolev.metricFrame g q (I l))
  have hPreferred (I : Fin s → Fin 4) : Measurable
      (fun q => CovariantSobolev.fiberCoordinates Adj q (z I q)) := by
    apply measurable_on_countable_open_cover U hOpen hCover
    intro a
    let c (q : U a) (i j : Fin 4) : ℝ :=
      ∑ l : Fin 4, R q.val l i * (fixedTan a q.val (b l)) j
    have hc (i j : Fin 4) : Measurable (fun q : U a => c q i j) := by
      apply Finset.measurable_sum
      intro l _
      have hEval : Measurable (fun q => (fixedTan a q (b l)) j) :=
        ((EuclideanSpace.proj j).continuous.comp
          (ContinuousLinearMap.apply ℝ (Model 4) (b l)).continuous).measurable.comp
          (hTrans a).2.2.2
      exact ((hR.eval.eval : Measurable (fun q => R q l i)).mul hEval).comp measurable_subtype_coe
    let Y (j : Fin 4) (q : P) : Tan q := (et a).symmL ℝ q (b j)
    let coeff (J : Fin s → Fin 4) (q : U a) : Adj :=
      (ea a).continuousLinearMapAt ℝ q.val (Z q.val (fun l => Y (J l) q.val))
    have hCoeff (J : Fin s → Fin 4) : Measurable (coeff J) := by
      have hSmooth := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E S.adjoint
        Z hZ (U a) (hOpen a) (fun l => Y (J l))
        (fun l => (original_fixed_tangent_model_field_smooth_on a (b (J l))).mono inter_subset_left)
      have hcont : Continuous (coeff J) := by
        have he : coeff J = fun q : U a =>
            (ea a (⟨q.val,Z q.val (fun l => Y (J l) q.val)⟩ : TotalSpace Adj AdjV)).2 := by
          funext q
          exact (ea a).continuousLinearMapAt_apply_of_mem ℝ q.property.2 _
        rw [he]
        exact ((ea a).continuousOn.comp_continuous
          (hSmooth.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property))
          (fun q => (ea a).mem_source.mpr q.property.2)).snd
      exact hcont.measurable
    let f (q : U a) : Adj :=
      ∑ J : Fin s → Fin 4, (∏ l : Fin s, c q (I l) (J l)) • coeff J q
    have hf : Measurable f := by
      apply Finset.measurable_sum
      intro J _
      exact (Finset.measurable_prod _ (fun l _ => hc (I l) (J l))).smul (hCoeff J)
    have hVal (q : U a) : (ea a).continuousLinearMapAt ℝ q.val (z I q.val) = f q := by
      have hx (l : Fin s) : CovariantSobolev.metricFrame g q.val (I l) =
          ∑ j : Fin 4, c q (I l) j • Y j q.val :=
        fixed_tangent_expansion g a q.val q.property.1 (I l)
      change (ea a).continuousLinearMapAt ℝ q.val
        (Z q.val (fun l => CovariantSobolev.metricFrame g q.val (I l))) = f q
      simp only [hx]
      have hsum :
          Z q.val (fun l => ∑ j : Fin 4, c q (I l) j • Y j q.val) =
          ∑ J : Fin s → Fin 4, Z q.val (fun l => c q (I l) (J l) • Y (J l) q.val) :=
        (Z q.val).toMultilinearMap.map_sum (fun l (j : Fin 4) => c q (I l) j • Y j q.val)
      rw [hsum, map_sum]
      apply Finset.sum_congr rfl
      intro J _
      have hs :
          Z q.val (fun l => c q (I l) (J l) • Y (J l) q.val) =
          (∏ l : Fin s, c q (I l) (J l)) • Z q.val (fun l => Y (J l) q.val) :=
        (Z q.val).toMultilinearMap.map_smul_univ
          (fun l => c q (I l) (J l)) (fun l => Y (J l) q.val)
      rw [hs, map_smul]
    have hOp : Measurable (fun q : U a => preferredAdj a q.val) :=
      (hTrans a).1.comp measurable_subtype_coe
    have hEq : (fun q : U a => CovariantSobolev.fiberCoordinates Adj q.val (z I q.val)) =
        (fun q : U a => preferredAdj a q.val (f q)) := by
      funext q
      rw [← hVal q]
      change ((trivializationAt Adj AdjV q.val).continuousLinearEquivAt ℝ q.val
        (mem_baseSet_trivializationAt _ _ q.val)) (z I q.val) = _
      rw [(trivializationAt Adj AdjV q.val).coe_continuousLinearEquivAt_eq
        (R := ℝ) (mem_baseSet_trivializationAt _ _ q.val)]
      change _ = (trivializationAt Adj AdjV q.val).continuousLinearMapAt ℝ q.val
        ((ea a).symmL ℝ q.val ((ea a).continuousLinearMapAt ℝ q.val (z I q.val)))
      rw [(ea a).symmL_continuousLinearMapAt q.property.2]
    rw [hEq]
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Adj) (F := Adj)).continuous.measurable.comp
      (hOp.prodMk hf)
  have hCFC (I : Fin s → Fin 4) : Measurable (fun q =>
      originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension ASDDomains.coefficientBasis
        (CovariantSobolev.fiberCoordinates Adj q (z I q))) :=
    (originalModelCFCCoefficientEquiv _ ASDDomains.coefficientBasis).continuous.measurable.comp
      (hPreferred I)
  unfold CovariantSobolev.weightedJet
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro ix
  have he : (fun q => CovariantSobolev.metricFiberCoefficient Adj ASDDomains.coefficientBasis q
        (CovariantSobolev.jetAt Adj g D.val T k q (fun j => CovariantSobolev.metricFrame g q (ix.1 j)))
        ix.2) =
      (fun q => originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension
        ASDDomains.coefficientBasis (CovariantSobolev.fiberCoordinates Adj q (z ix.1 q)) ix.2) := by
    funext q
    rw [hJet]
    exact congrFun (congrArg WithLp.ofLp
      (original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC
        E S.adjoint _ ASDDomains.coefficientBasis q (z ix.1 q))) ix.2
  have hMul := congrArg (fun (f : P → ℝ) q => weight q * f q) he
  have hMeasure : Measurable (fun q : P => weight q *
      originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension ASDDomains.coefficientBasis
        (CovariantSobolev.fiberCoordinates Adj q (z ix.1 q)) ix.2) :=
    hWeight.mul ((EuclideanSpace.proj ix.2).continuous.measurable.comp (hCFC ix.1))
  exact hMul.symm ▸ hMeasure

run_cmd recordBoundary "ACTUAL_SAME_SELECTED_CFC_JETS_MEASURABLE"

theorem same_original_high_target_has_dense_range_in_its_literal_low_target :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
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
  let D := S.nativeAdjoint;
  let g := S.metricData.metric;
  let E := S.bundle;
  let μ := S.measure;
  ∀ (hGeom : S.GeometryConditions),
    let m := S.order;
    let hl : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hGeom.order_admissible;
    let Y₁ := ASDLinearization.TargetSpace μ 1;
    let Ym := ASDLinearization.TargetSpace μ m;
    ∀ (TY₁ : Submodule ℝ Y₁) (TYm : Submodule ℝ Ym)
      (hTY₁ : (TY₁ : Set Y₁) =
        ASDLinearization.TargetSet E S.adjoint S.atlas g μ S.reference D 1)
      (hTYm : (TYm : Set Ym) =
        ASDLinearization.TargetSet E S.adjoint S.atlas g μ S.reference D m),
      DenseRange
        (actualOriginalTargetCarrierRestriction S 1 m hl TY₁ TYm hTY₁ hTYm) := by
  intro K disk ν omega S P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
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
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hTrans D g E μ hGeom m hl Y₁ Ym TY₁ TYm hTY₁ hTYm
  let C₀ := ASDLinearization.ScalarCore E S.adjoint S.atlas g μ S.reference D 1
  let C₂ := ASDLinearization.TwoFormCore E S.adjoint S.atlas g μ S.reference D 1
  let Kcore : Set Y₁ :=
    {y | ∃ (b₀ : C₀) (b₂ : C₂) (F : ASDClosedGraph.TwoForm E) (L : Set P),
      IsCompact L ∧ (∀ q ∉ L, b₀.val.val q = 0 ∧ b₂.val.val q = 0) ∧
      y = WithLp.toLp 2
        (ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val D 0 0 b₀,
         ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val D 2 0 b₂) ∧
      ∀ q, b₂.val.val q = (F q).toContinuousMultilinearMap ∧
        ASDGeometry.hodgeAt (F := ASDAdjoint.Fiber E q) S.completion g q (F q) = F q}
  have hCore : closure Kcore = ASDLinearization.TargetSet E S.adjoint S.atlas g μ S.reference D 1 :=
    OriginalASDLowTargetHasItsCompactPhysicalCoreDense.the_original_low_target_is_the_closure_of_its_actual_compact_core S
  let R := actualOriginalTargetCarrierRestriction S 1 m hl TY₁ TYm hTY₁ hTYm
  have hLift (p : ℕ) (b : ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ
      S.reference.val.val D p 0) (L : Set P) (hL : IsCompact L) (hZ : ∀ q ∉ L, b.val.val q = 0) :
      ∃ c : ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ S.reference.val.val D p (m - 1),
      c.val.val = b.val.val := by
    have hAE (j : Fin (m - 1 + 1)) :
        AEStronglyMeasurable
          (CovariantSobolev.weightedJet Adj g D.val ASDDomains.coefficientBasis
            (fun _ => 1) b.val.val j.val) μ :=
      (same_original_smooth_covariant_jet_is_measurable_in_the_actual_selected_frames
        S hTrans (fun _ => 1) measurable_const p j.val b.val.val b.val.property.1).aestronglyMeasurable
    exact ⟨actualOriginalCompactNativeOrbifoldCoreOfOldJetMeasurability
      S hGeom p (m - 1) b.val.val b.val.property.1 b.property L hL hZ hAE, rfl⟩
  have hJetRead (p : ℕ)
      (b : ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ S.reference.val.val D p 0)
      (c : ASDDomains.OrbifoldCore E S.adjoint S.atlas g μ S.reference.val.val D p (m - 1))
      (h : c.val.val = b.val.val) :
      actualOriginalJetRestriction S p (1 - 1) (m - 1) (Nat.sub_le_sub_right hl 1)
        (ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val D p (m - 1) c) =
      ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val D p 0 b := by
    rw [actual_original_core_restriction_jet_value S p (1 - 1) (m - 1)
      (Nat.sub_le_sub_right hl 1) c]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hRange : Kcore ⊆ (Subtype.val : TY₁ → Y₁) '' Set.range R := by
    rintro y ⟨b₀, b₂, F, L, hL, hZero, hy, hF⟩
    obtain ⟨c₀, hc₀⟩ := hLift 0 b₀ L hL (fun q hq => (hZero q hq).1)
    obtain ⟨c₂, hc₂⟩ := hLift 2 b₂ L hL (fun q hq => (hZero q hq).2)
    let z : Ym := WithLp.toLp 2
      (ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val D 0 (m - 1) c₀,
       ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val D 2 (m - 1) c₂)
    have hz : z ∈ (TYm : Set Ym) := by
      rw [hTYm]
      apply subset_closure
      refine ⟨c₀, c₂, F, rfl, ?_⟩
      intro q
      exact ⟨(congrFun hc₂ q).trans (hF q).1, (hF q).2⟩
    let x : TYm := ⟨z, hz⟩
    refine ⟨R x, ⟨x, rfl⟩, ?_⟩
    change ((R x : TY₁) : Y₁) = y
    rw [actual_original_target_carrier_restriction_jet_value S 1 m hl TY₁ TYm hTY₁ hTYm x,
      actual_original_target_jet_restriction_value S 1 m hl, hy]
    change WithLp.toLp 2
      (actualOriginalJetRestriction S 0 (1 - 1) (m - 1) _ _,
       actualOriginalJetRestriction S 2 (1 - 1) (m - 1) _ _) = _
    rw [hJetRead 0 b₀ c₀ hc₀, hJetRead 2 b₂ c₂ hc₂]
  change DenseRange R
  intro y
  apply closure_subtype.mpr
  apply closure_mono hRange
  rw [hCore, ← hTY₁]
  exact y.property

run_cmd recordBoundary "ACTUAL_COMPACT_TARGET_LIFT_AND_LITERAL_RESTRICTION"

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedJetFramesGiveTheActualDenseTargetInclusion
