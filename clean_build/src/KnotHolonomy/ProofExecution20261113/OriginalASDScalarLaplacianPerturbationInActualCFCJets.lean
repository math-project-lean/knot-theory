import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1000:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_534cbc976d09_B1000_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1000" then
    IO.FS.withFile "B1000_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev ScalarJet (r k : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) 0 k
private abbrev Coefficients (r : ℕ) := EuclideanSpace ℝ (Fin r)

private theorem coordinate_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (j : κ) :
    (∑ i, v i) j = ∑ i, v i j :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) v Finset.univ

private def scalarPacking (r : ℕ) : Coefficients r →L[ℝ] ScalarJet r 0 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun idx => v idx.2)
      map_add' := fun v w => by apply PiLp.ext; intro idx; rfl
      map_smul' := fun c v => by apply PiLp.ext; intro idx; rfl }

private def mixContraction (r : ℕ)
    (C : Coefficients r →L[ℝ] Coefficients r →L[ℝ] Coefficients r) :
    ScalarJet r 1 →L[ℝ] ScalarJet r 1 →L[ℝ] ScalarJet r 0 :=
  -(∑ i : Fin 4,
    ((ContinuousLinearMap.compL ℝ (Coefficients r) (Coefficients r) (ScalarJet r 0)
      (scalarPacking r)).comp C).bilinearComp
      (originalCFCCoefficientSlot r 1 ![i]) (originalCFCCoefficientSlot r 1 ![i]))

private theorem mixContraction_value (r : ℕ)
    (C : Coefficients r →L[ℝ] Coefficients r →L[ℝ] Coefficients r)
    (a z : ScalarJet r 1) (idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0) :
    mixContraction r C a z idx =
      -(∑ i : Fin 4, C (originalCFCCoefficientSlot r 1 ![i] a)
        (originalCFCCoefficientSlot r 1 ![i] z) idx.2) := by
  simp only [mixContraction, _root_.neg_apply, _root_.sum_apply,
    PiLp.neg_apply, coordinate_sum]
  rfl

private def divergenceContraction (r : ℕ)
    (C : Coefficients r →L[ℝ] Coefficients r →L[ℝ] Coefficients r) :
    ScalarJet r 2 →L[ℝ] ScalarJet r 0 →L[ℝ] ScalarJet r 0 :=
  ((ContinuousLinearMap.compL ℝ (Coefficients r) (Coefficients r) (ScalarJet r 0)
    (scalarPacking r)).comp C).bilinearComp
    ((originalCFCCoefficientSlot r 0 0).comp (scalarSecondJetTrace r))
    (originalCFCCoefficientSlot r 0 0)

private theorem divergenceContraction_value (r : ℕ)
    (C : Coefficients r →L[ℝ] Coefficients r →L[ℝ] Coefficients r)
    (a : ScalarJet r 2) (z : ScalarJet r 0)
    (idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0) :
    divergenceContraction r C a z idx =
      C (originalCFCCoefficientSlot r 0 0 (scalarSecondJetTrace r a))
        (originalCFCCoefficientSlot r 0 0 z) idx.2 := rfl

private theorem negativeTrace_slot (r : ℕ) (a : ScalarJet r 2) :
    originalCFCCoefficientSlot r 0 0 (scalarSecondJetTrace r a) =
      -(∑ i : Fin 4, originalCFCCoefficientSlot r 2 ![i,i] a) := by
  apply PiLp.ext
  intro j
  change scalarSecondJetTrace r a (0,j) = (-(∑ i : Fin 4,
    originalCFCCoefficientSlot r 2 ![i,i] a)) j
  simp only [scalarSecondJetTrace_value, PiLp.neg_apply, coordinate_sum]
  rfl

private theorem nestedCommutator_slot (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : ScalarJet r 1) (z : ScalarJet r 0) (i : Fin 4) :
    originalCFCCoefficientSlot r 1 ![i] (originalCFCOneFormCommutatorBilinear r b a z) =
      originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 ![i] a)
        (originalCFCCoefficientSlot r 0 0 z) := rfl

run_cmd recordBoundary "FIXED_CONTINUOUS_BILINEAR_CONTRACTIONS_AND_COMPONENT_VALUES"

set_option linter.style.haveILetI false in
private theorem actualBracket_read
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (q : ASDGeometry.Complement G) (x y : ASDAdjoint.Fiber E q),
      CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel q b (originalAdjointCommutator (E.Fiber q) x y) =
      originalModelCFCCommutator r b
        (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel q b x)
        (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel q b y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b q x y
  rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
    original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
    original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
    originalModelCFCCommutator_full_value, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  apply congrArg (originalModelCFCCoefficientEquiv r b)
  exact original_actual_fixed_native_adjoint_coordinates_preserve_commutator E J q q
    (mem_baseSet_trivializationAt _ _ q) x y

run_cmd recordBoundary "NATIVE_UNITARY_COORDINATES_READ_THE_LITERAL_CFC_BRACKET"

section OriginalMetricSlotReadout

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : M → Type u} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

private theorem weightedJet_slot_read
    (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)
    {r p : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (a : CovariantSobolev.Tensor (n := 4) (V := V) p)
    (k : ℕ) (w : M → ℝ) (q : M) (α : Fin (CovariantSobolev.tensorRank p k) → Fin 4) :
    originalCFCCoefficientSlot r (CovariantSobolev.tensorRank p k) α
      (CovariantSobolev.weightedJet F g A b w a k q) =
      w q • CFCMetricReadout.originalFiberIsometry (V := V) F q b
        (CovariantSobolev.jetAt F g A a k q (fun j => CovariantSobolev.metricFrame g q (α j))) := by
  apply PiLp.ext
  intro j
  rfl

omit [VectorBundle ℝ F V] in
private theorem zeroJet_native_value (g : SmoothMetric (n := 4) M)
    (A : CovariantDerivative (𝓡 4) F V) {p : ℕ}
    (a : CovariantSobolev.Tensor (n := 4) (V := V) p) (q : M)
    (v : Fin p → TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt F g A a 0 q v = a q v := by
  change a q (fun j => FiberBundle.extend (Model 4) (v j) q) = a q v
  exact congrArg (a q) (funext fun j => FiberBundle.extend_apply_self (Model 4) (v j))

end OriginalMetricSlotReadout

run_cmd recordBoundary "EXACT_GENERIC_WEIGHTED_SLOT_AND_ZERO_JET_READS"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_actual_weighted_scalar_perturbation_is_the_literal_three_term_CFC_value :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  let V₀ := CovariantSobolev.JetValue (n := 4) (r := r) 0 0;
  let V₁ := CovariantSobolev.JetValue (n := 4) (r := r) 0 1;
  let VA := CovariantSobolev.JetValue (n := 4) (r := r) 1 0;
  let VA₁ := CovariantSobolev.JetValue (n := 4) (r := r) 1 1;
  let slot := fun (α : Fin 1 → Fin 4) (x : VA) =>
    WithLp.toLp 2 (fun j : Fin r => x (α,j));
  let C := originalModelCFCCommutator r b;
  let C₁ := originalCFCOneFormCommutatorBilinear r b;
  ∃ (Kmix : VA →L[ℝ] V₁ →L[ℝ] V₀) (Kdiv : VA₁ →L[ℝ] V₀ →L[ℝ] V₀),
    (∀ a z (idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0),
      Kmix a z idx = -(∑ i : Fin 4, C (slot ![i] a) (slot ![i] z) idx.2)) ∧
    (∀ j z (idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0),
      Kdiv j z idx = C
        (originalCFCCoefficientSlot r 0 0 (scalarSecondJetTrace r j))
        (originalCFCCoefficientSlot r 0 0 z) idx.2) ∧
    ∀ (eModel : ASDAdjoint.ModelIdentification) (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ad T →
    ∀ (φ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, φ q ≠ 0) →
      let u := fun q : P => φ q • T q;
      let z₀ := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 0;
      let z₁ := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T 1;
      let a₀ := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a 0;
      let a₁ := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a 1;
      let zφ := CovariantSobolev.weightedJet ad g Dref.val b (fun q => (φ q)⁻¹) u 1;
      let dlog := fun q i => (φ q)⁻¹ *
        mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i);
      let L_A := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref a) DA u;
      let L_ref := scalarNativeDeltaCore E J g Aref Dref u;
      let out := CovariantWeakSobolev.weightedTensor ad g b
        (fun q => (φ q)⁻¹) (L_A - L_ref);
      ∀ q : P,
        zφ q = WithLp.toLp 2 (fun idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
          z₁ q idx + dlog q (idx.1 (0 : Fin 1)) * z₀ q (0,idx.2)) ∧
        out q = Kdiv (a₁ q) (z₀ q) + (2 : ℝ) • Kmix (a₀ q) (zφ q) +
          Kmix (a₀ q) (C₁ (a₀ q) (z₀ q)) := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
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
  letI := G.ambientT2
  intro E J g Aref Dref ad b r V₀ V₁ VA VA₁ slot C C₁
  refine ⟨mixContraction r C, divergenceContraction r C, mixContraction_value r C,
    divergenceContraction_value r C, ?_⟩
  intro eModel a DA T hT φ hφ hNonzero U z₀ z₁ a₀ a₁ zφ dlog L_A L_ref out q
  run_tac liftM (recordBoundary "SAME_ORIGINAL_POINT_AND_COEFFICIENT_WITNESSES")
  let frame : Fin 4 → TangentSpace (𝓡 4) q := CovariantSobolev.metricFrame g q
  let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q b
  let val : ASDAdjoint.Fiber E q := T q 0
  let coeff (i : Fin 4) : ASDAdjoint.Fiber E q := a q (fun _ => frame i)
  let dT (i : Fin 4) : ASDAdjoint.Fiber E q := Dref.val (fun p => T p 0) q (frame i)
  let dU (i : Fin 4) : ASDAdjoint.Fiber E q := Dref.val (fun p => U p 0) q (frame i)
  let da (i : Fin 4) : ASDAdjoint.Fiber E q :=
    CovariantSobolev.jetAt ad g Dref.val a 1 q ![frame i,frame i]
  have hValue : U q 0 = φ q • val := rfl
  run_tac liftM (recordBoundary "NATIVE_LOCAL_VALUES_DEFINED")
  have hScalar : originalCFCCoefficientSlot r 0 0 (z₀ q) = R val := by
    have h := weightedJet_slot_read ad g Dref.val b T 0 (fun _ => 1) q 0
    rw [one_smul, zeroJet_native_value] at h
    exact h.trans (congrArg (fun v => R (T q v)) (Subsingleton.elim _ _))
  run_tac liftM (recordBoundary "ORIGINAL_ZERO_SCALAR_READ")
  have hargs (i : Fin 4) : (fun j : Fin 1 => frame (![i] j)) = fun _ => frame i := by
    funext j
    fin_cases j
    rfl
  have hCoeff (i : Fin 4) : originalCFCCoefficientSlot r 1 ![i] (a₀ q) = R (coeff i) := by
    have h := weightedJet_slot_read ad g Dref.val b a 0 (fun _ => 1) q ![i]
    rw [one_smul, zeroJet_native_value] at h
    exact h.trans (congrArg (fun v => R (a q v)) (hargs i))
  run_tac liftM (recordBoundary "ORIGINAL_ZERO_CONNECTION_READ")
  have hCoeffDeriv (i : Fin 4) :
      originalCFCCoefficientSlot r 2 ![i,i] (a₁ q) = R (da i) := by
    have hargs₂ : (fun j : Fin 2 => frame (![i,i] j)) = ![frame i,frame i] := by
      funext j
      fin_cases j <;> rfl
    have h := weightedJet_slot_read ad g Dref.val b a 1 (fun _ => 1) q ![i,i]
    rw [one_smul] at h
    exact h.trans (congrArg (fun v => R (CovariantSobolev.jetAt ad g Dref.val a 1 q v)) hargs₂)
  run_tac liftM (recordBoundary "ORIGINAL_FIRST_CONNECTION_READ")
  have hFirst (i : Fin 4) : originalCFCCoefficientSlot r 1 ![i] (z₁ q) = R (dT i) := by
    have h := weightedJet_slot_read ad g Dref.val b T 1 (fun _ => 1) q ![i]
    rw [one_smul] at h
    refine h.trans (congrArg R ?_)
    exact (congrArg (CovariantSobolev.jetAt ad g Dref.val T 1 q) (hargs i)).trans
      (original_adjoint_scalar_first_native_jet_value E J g Dref.val T q (frame i))
  have hWeightedFirst (i : Fin 4) :
      originalCFCCoefficientSlot r 1 ![i] (zφ q) = (φ q)⁻¹ • R (dU i) := by
    have h := weightedJet_slot_read ad g Dref.val b U 1 (fun p => (φ p)⁻¹) q ![i]
    refine h.trans (congrArg (fun v => (φ q)⁻¹ • R v) ?_)
    exact (congrArg (CovariantSobolev.jetAt ad g Dref.val U 1 q) (hargs i)).trans
      (original_adjoint_scalar_first_native_jet_value E J g Dref.val U q (frame i))
  run_tac liftM (recordBoundary "ACTUAL_CFC_SLOTS_REDUCED_TO_SAME_NATIVE_VALUES")
  have hGradient (i : Fin 4) :
      (φ q)⁻¹ • R (dU i) = R (dT i) + dlog q i • R val := by
    let v : Fin 1 → TangentSpace (𝓡 4) q := fun _ => frame i
    have hU := actual_scalar_first_jet_is_native_derivative E J g Aref Dref U q v
    have hTfirst := actual_scalar_first_jet_is_native_derivative E J g Aref Dref T q v
    have hProd : dU i = φ q • dT i + mvfderiv (𝓡 4) φ q (frame i) • val := calc
      dU i = CovariantSobolev.jetAt ad g Dref.val U 1 q v := hU.symm
      _ = φ q • CovariantSobolev.jetAt ad g Dref.val T 1 q v +
          mvfderiv (𝓡 4) φ q (frame i) • val :=
        actual_scalar_first_jet_weight_leibniz E J g Aref Dref φ hφ T hT q v
      _ = _ := congrArg (fun x => φ q • x + mvfderiv (𝓡 4) φ q (frame i) • val) hTfirst
    change _ = R (dT i) + ((φ q)⁻¹ * mvfderiv (𝓡 4) φ q (frame i)) • R val
    simp only [hProd, R.map_add, R.map_smul, smul_add, smul_smul,
      inv_mul_cancel₀ (hNonzero q), one_smul]
  refine ⟨?_, ?_⟩
  · apply PiLp.ext
    intro idx
    have hidx : idx.1 = ![idx.1 (0 : Fin 1)] := by
      funext j
      fin_cases j
      rfl
    have hcoord := congrArg (fun v : Coefficients r => v idx.2)
      ((hWeightedFirst (idx.1 (0 : Fin 1))).trans ((hGradient (idx.1 (0 : Fin 1))).trans
        (congrArg₂ (fun x y : Coefficients r => x + dlog q (idx.1 (0 : Fin 1)) • y)
          (hFirst (idx.1 (0 : Fin 1))).symm hScalar.symm)))
    change zφ q (![idx.1 (0 : Fin 1)],idx.2) =
      z₁ q (![idx.1 (0 : Fin 1)],idx.2) + dlog q (idx.1 (0 : Fin 1)) * z₀ q (0,idx.2) at hcoord
    rw [← hidx] at hcoord
    exact hcoord
  run_tac liftM (recordBoundary "ORIGINAL_PHI_WEIGHT_FIRST_PRODUCT_NORMALIZED")
  have hSmoothU : CovariantSobolev.SmoothTensor ad U :=
    original_smooth_scalar_mul_tensor E J φ hφ 0 T hT
  let diagonalA (i : Fin 4) : ASDAdjoint.Fiber E q :=
    CovariantSobolev.jetAt ad g DA.val U 2 q ![frame i,frame i]
  let diagonalRef (i : Fin 4) : ASDAdjoint.Fiber E q :=
    CovariantSobolev.jetAt ad g Dref.val U 2 q ![frame i,frame i]
  have hTraceA : L_A q 0 = -(∑ i : Fin 4, diagonalA i) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g DA.val U 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg
      (original_scalar_second_jet_trace E J g (ASDAdjoint.addToConnection E Aref a) DA U hSmoothU q).symm
  have hTraceRef : L_ref q 0 = -(∑ i : Fin 4, diagonalRef i) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val U 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g Aref Dref U hSmoothU q).symm
  let bracket := originalAdjointCommutator (E.Fiber q)
  have hBracket (x y : ASDAdjoint.Fiber E q) : R (bracket x y) = C (R x) (R y) :=
    actualBracket_read E J r b q x y
  have hDiagonal (i : Fin 4) : diagonalA i - diagonalRef i =
      bracket (da i) (U q 0) + bracket (coeff i) (dU i) + bracket (coeff i) (dU i) +
        bracket (coeff i) (bracket (coeff i) (U q 0)) := by
    obtain ⟨X, hX, hXq⟩ := original_global_smooth_vector_field_with_value q (frame i)
    have hDiff := original_actual_scalar_second_native_jet_difference_full_covariant_Leibniz
      E J eModel g Aref Dref a DA U hSmoothU X X hX hX q
    let ha := original_actual_adjoint_connection_difference_oneform_is_native_smooth E J eModel Aref Dref a DA
    have hda := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      E J g Aref Dref a ha 1 q) ![X q,X q]
    rw [hda, hXq] at hDiff
    exact hDiff
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_SECOND_JET_PRODUCT_ON_IDENTICAL_DIAGONALS")
  let aRead (i : Fin 4) := originalCFCCoefficientSlot r 1 ![i] (a₀ q)
  let derivRead (i : Fin 4) := originalCFCCoefficientSlot r 2 ![i,i] (a₁ q)
  let zRead := originalCFCCoefficientSlot r 0 0 (z₀ q)
  let gradRead (i : Fin 4) := originalCFCCoefficientSlot r 1 ![i] (zφ q)
  have hNormalize (x : Coefficients r) :
      (φ q)⁻¹ • (φ q • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ (hNonzero q), one_smul]
  have hReadDiagonal (i : Fin 4) :
      (φ q)⁻¹ • R (diagonalA i - diagonalRef i) =
        C (derivRead i) zRead + C (aRead i) (gradRead i) + C (aRead i) (gradRead i) +
          C (aRead i) (C (aRead i) zRead) := by
    change _ = C (originalCFCCoefficientSlot r 2 ![i,i] (a₁ q))
      (originalCFCCoefficientSlot r 0 0 (z₀ q)) + C (originalCFCCoefficientSlot r 1 ![i] (a₀ q))
        (originalCFCCoefficientSlot r 1 ![i] (zφ q)) + C (originalCFCCoefficientSlot r 1 ![i] (a₀ q))
        (originalCFCCoefficientSlot r 1 ![i] (zφ q)) + C (originalCFCCoefficientSlot r 1 ![i] (a₀ q))
        (C (originalCFCCoefficientSlot r 1 ![i] (a₀ q)) (originalCFCCoefficientSlot r 0 0 (z₀ q)))
    rw [hCoeffDeriv, hScalar, hCoeff, hWeightedFirst, hDiagonal]
    simp only [R.map_add, hBracket, hValue, R.map_smul, map_smul, smul_add, hNormalize]
  run_tac liftM (recordBoundary "SAME_CFC_DIAGONAL_WITH_TWO_MIXED_TERMS")
  have hOut (idx : CovariantSobolev.JetIndex (n := 4) (r := r) 0 0) :
      out q idx = (-(∑ i : Fin 4, (φ q)⁻¹ • R (diagonalA i - diagonalRef i))) idx.2 := by
    have hArgs : (fun i : Fin 0 => frame (idx.1 i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) q) := Subsingleton.elim _ _
    change ((φ q)⁻¹ • R ((L_A-L_ref) q (fun i : Fin 0 => frame (idx.1 i)))) idx.2 = _
    rw [hArgs]
    have hDiff : (L_A-L_ref) q 0 = L_A q 0 - L_ref q 0 := rfl
    rw [hDiff, hTraceA, hTraceRef]
    have hSum : -(∑ i : Fin 4, diagonalA i) - -(∑ i : Fin 4, diagonalRef i) =
        -(∑ i : Fin 4, (diagonalA i - diagonalRef i)) := by
      rw [Finset.sum_sub_distrib, neg_sub]
      abel
    rw [hSum, R.map_neg, smul_neg, map_sum R, Finset.smul_sum]
  have hDiv :
      C (originalCFCCoefficientSlot r 0 0 (scalarSecondJetTrace r (a₁ q))) zRead =
        -(∑ i : Fin 4, C (derivRead i) zRead) := by
    rw [negativeTrace_slot, map_neg, _root_.neg_apply, map_sum,
      _root_.sum_apply]
  apply PiLp.ext
  intro idx
  change out q idx = divergenceContraction r C (a₁ q) (z₀ q) idx +
    (2 : ℝ) * mixContraction r C (a₀ q) (zφ q) idx +
      mixContraction r C (a₀ q) (C₁ (a₀ q) (z₀ q)) idx
  rw [hOut, divergenceContraction_value, mixContraction_value, mixContraction_value]
  change _ = C (originalCFCCoefficientSlot r 0 0 (scalarSecondJetTrace r (a₁ q))) zRead idx.2 +
    (2 : ℝ) * (-(∑ i : Fin 4, C (aRead i) (gradRead i) idx.2)) +
      -(∑ i : Fin 4, C (aRead i)
        (originalCFCCoefficientSlot r 1 ![i] (originalCFCOneFormCommutatorBilinear r b (a₀ q) (z₀ q)))
        idx.2)
  simp only [hReadDiagonal, hDiv, nestedCommutator_slot, PiLp.neg_apply, coordinate_sum,
    PiLp.add_apply, Finset.sum_add_distrib]
  ring

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
