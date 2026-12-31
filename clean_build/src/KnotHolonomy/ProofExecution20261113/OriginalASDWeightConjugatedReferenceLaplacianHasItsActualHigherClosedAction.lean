import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianExtendsToEveryCompletedScalarDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open private scalar_jets_pullback scalar_jet_step from KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1495:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_101cf806822a_B1495_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open KnotHolonomy.Dots.Development.GaugeGeometry
open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  pack splits leftDirections rightDirections parts list_splits list_get_eval
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private nestedJetAt_same rank_add
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets

private abbrev Rank := CovariantSobolev.tensorRank

private theorem scalar_rank (j : ℕ) : Rank 0 j = j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun n : ℕ => n+1) ih

private theorem binary_rank (j : ℕ) : Rank 2 j = Rank 0 j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun n : ℕ => n+1) ih

private def orderedSlots {V : Type*} {j : ℕ} (d : Fin j → V) : Fin (Rank 0 j) → V :=
  fun i => d (Fin.cast (scalar_rank j) i)

private def orderedDirections {V : Type*} {j : ℕ} (d : Fin (Rank 0 j) → V) : Fin j → V :=
  fun i => d (Fin.cast (scalar_rank j).symm i)

private theorem orderedSlots_directions {V : Type*} {j : ℕ} (d : Fin (Rank 0 j) → V) :
    orderedSlots (orderedDirections d) = d := by
  funext i
  simp [orderedSlots, orderedDirections]

private theorem orderedSlots_pack {V : Type*} {j : ℕ} (d : Fin j → V) (v : Fin 0 → V) :
    pack 0 j d v = orderedSlots d := by
  funext i
  unfold pack orderedSlots
  have h : Fin.cast (scalar_rank j) i =
      Fin.castAdd 0 (Fin.cast (scalar_rank j) i) := Fin.ext rfl
  rw [h, Fin.append_left]
  exact congrArg d (Fin.ext rfl)

private theorem split_right_le {j : ℕ} (s : OrderedSplit j) : OrderedSplit.right s ≤ j := by
  have h := Fintype.card_congr (OrderedSplit.order s)
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

private theorem traceOrderedSlots {V : Type*} {j : ℕ} (d : Fin j → V) (c : V)
    (h : Rank 2 j = Rank 0 j+2) (h' : Rank 0 (j+2) = Rank 2 j) :
    (fun l => Fin.append (orderedSlots d) (fun _ : Fin 2 => c) (Fin.cast h (Fin.cast h' l))) =
      orderedSlots (Fin.append d (fun _ : Fin 2 => c)) := by
  funext l
  unfold orderedSlots
  let t := Fin.cast (scalar_rank (j+2)) l
  change Fin.append _ _ (Fin.cast h (Fin.cast h' l)) = Fin.append d _ t
  refine Fin.addCases (m := j) (n := 2) (motive := fun u => t = u →
    Fin.append _ _ (Fin.cast h (Fin.cast h' l)) = Fin.append d _ u)
    (fun i hi => ?_) (fun i hi => ?_) t rfl
  · have he : Fin.cast h (Fin.cast h' l) =
        Fin.castAdd 2 (Fin.cast (scalar_rank j).symm i) := by
      apply Fin.ext
      have hv := congrArg Fin.val hi
      simpa only [t, Fin.val_cast, Fin.val_castAdd] using hv
    rw [he, Fin.append_left, Fin.append_left]
    simp
  · have he : Fin.cast h (Fin.cast h' l) = Fin.natAdd (Rank 0 j) i := by
      apply Fin.ext
      have he' := congrArg Fin.val hi
      simpa only [t, Fin.val_cast, Fin.val_natAdd, scalar_rank] using he'
    rw [he, Fin.append_right, Fin.append_right]

private theorem jet_order_cast {V W : Type*} (J : ∀ j, (Fin (Rank 0 j) → V) → W)
    {j k : ℕ} (h : j = k) (v : Fin (Rank 0 j) → V) :
    J j v = J k (fun l => v (Fin.cast (congrArg (Rank 0) h.symm) l)) := by
  cases h
  rfl

private theorem lp_list_sum_read {P F A : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] {μ : Measure P} (xs : List A) (M : A → Lp F 2 μ)
    (f : A → P → F) (h : ∀ a ∈ xs, (M a : P → F) =ᵐ[μ] f a) :
    ((xs.map M).sum : P → F) =ᵐ[μ] (fun q => (xs.map (fun a => f a q)).sum) := by
  induction xs with
  | nil => exact Lp.coeFn_zero F 2 μ
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (M a) (xs.map M).sum,
      h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))] with q h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· + ·) h₂ h₃)

private def addJetSlots {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype α] [DecidableEq α] {F : α → Type*}
    [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
    (M : ∀ a, V →L[ℝ] F a) : V →L[ℝ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℝ F).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi M)

private theorem addJetSlots_apply {V α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype α] [DecidableEq α] {F : α → Type*}
    [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
    (M : ∀ a, V →L[ℝ] F a) (x : V) (a : α) :
    (addJetSlots M x).ofLp a = M a x := rfl

private def insertCoord {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ℝ →L[ℝ] EuclideanSpace ℝ α :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 a 1)

private theorem insertCoord_apply {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (x : ℝ) : insertCoord a x b = if a = b then x else 0 := by
  by_cases h : a = b
  · subst b
    change (x • PiLp.single (β := fun _ : α => ℝ) 2 a 1) a = _
    simp
  · change (x • PiLp.single (β := fun _ : α => ℝ) 2 a 1) b = _
    simp [h, Ne.symm h]

private theorem clm_list_sum_apply {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Type} (l : List A)
    (T : A → V →L[ℝ] F) (x : V) :
    (l.map T).sum x = (l.map (fun a => T a x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, add_apply, ih]
run_cmd recordBoundary "ORDERED_JET_CASTS_AND_MEASURED_STOCK_SLOTS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_weight_conjugated_reference_laplacian_extends_to_every_higher_native_domain :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let μ := S.measure;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jets := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
    let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
    let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
    let jet := fun (k : ℕ) (a : Core k) =>
      ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
    let Δ := scalarNativeDeltaCore E J g Aref Dref;
    let physical := fun (u : Tensor 0) (q : P) => S.weight q • u q;
    let conjugated := fun (u : Tensor 0) (q : P) => (S.weight q)⁻¹ • Δ (physical u) q;
    ∀ (X : (k : ℕ) → Submodule ℝ (Jets k)),
      (∀ k, (X k : Set (Jets k)) = Native k) →
      ∀ (N₀ : X 2 →L[ℝ] X 0),
        (∀ (a : Core 2) (x : X 2), x.val = jet 2 a →
          ∃ b : Core 0, b.val.val = conjugated a.val.val ∧ (N₀ x).val = jet 0 b) →
        ∃ (D : ℕ → ℝ) (N : ∀ k : ℕ, X (k+2) →L[ℝ] X k),
          (∀ k, 0 < D k ∧ ‖N k‖ ≤ D k) ∧
          (∀ (k : ℕ) (a : Core (k+2)) (x : X (k+2)), x.val = jet (k+2) a →
            ∃ b : Core k, b.val.val = conjugated a.val.val ∧ (N k x).val = jet k b) ∧
          ∀ (k : ℕ) (loDom : X (k+2) →L[ℝ] X 2) (loTarget : X k →L[ℝ] X 0),
            (∀ (x : X (k+2)) (i : Fin 3),
              (loDom x).val.ofLp i = x.val.ofLp (Fin.castLE (by omega : 3 ≤ k+2+1) i)) →
            (∀ y : X k, (loTarget y).val.ofLp 0 = y.val.ofLp 0) →
            loTarget.comp (N k) = N₀.comp loDom
:= by
  classical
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
  intro Tan TanMap hGeom hFrame reducible hWeight region hRegionOpen hRegion
  intro E J g Aref Dref μ Tensor Jets Native Core jet Δ physical conjugated X hX N₀ hLow
  let ad := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let idx (j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) 0 j
  let Z (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) 0 j
  let frame := CovariantSobolev.metricFrame g
  let w := S.weight
  let wi (q : P) := (w q)⁻¹
  let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let Jet {m : ℕ} (T : Tensor m) (j : ℕ) (q : P) :=
    CovariantSobolev.jetAt ad g Dref.val T j q
  let eval (T : Tensor 0) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T j
  let directions (q : P) {j : ℕ} (d : Fin j → Fin 4) := fun l => frame q (d l)
  let read (q : P) (c : Fin r) : ASDAdjoint.Fiber E q →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) c).comp
      (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q
        ASDDomains.coefficientBasis).toContinuousLinearMap
  have hEval (T : Tensor 0) (j : ℕ) (q : P) (d : Fin j → Fin 4) (c : Fin r) :
      eval T j q (orderedSlots d,c) = read q c (Jet T j q (orderedSlots (directions q d))) := by
    simp only [eval, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    rfl
  obtain ⟨hw, hwi, hMultipliers⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hFrame reducible hWeight region hRegionOpen hRegion
  obtain ⟨hEnd, _, hPos, hCover⟩ :=
    OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets.the_same_positive_full_axis_weight_and_reciprocal_have_exact_normalized_covariant_jets
      S hGeom reducible hWeight
  have hWorb : ASDDomains.OrbifoldScalar E S.atlas w := hEnd.2
  have hIorb : ASDDomains.OrbifoldScalar E S.atlas wi :=
    same_full_positive_lift_supplies_the_same_inverse_weight S (fun s => by
      obtain ⟨f, hF, hRead, hDeck, hPositive, _⟩ := hCover s
      exact ⟨f,hF,hRead,hDeck,hPositive⟩)
  let realJet (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a) (j : ℕ) :=
    originalRealScalarJet g a ha j
  let plus {j : ℕ} (d : Fin j → Fin 4) (q : P) :=
    wi q * realJet w hw j q (orderedSlots (directions q d))
  let minus {j : ℕ} (d : Fin j → Fin 4) (q : P) :=
    w q * realJet wi hwi j q (orderedSlots (directions q d))
  have hMeasured (j : ℕ) (d : Fin j → Fin 4) (n : ℕ) :
      ∃ (M₁ M₂ : Lp (Z n) 2 μ →L[ℝ] Lp (Z n) 2 μ),
        ∀ x : Lp (Z n) 2 μ,
          (fun q : P => M₁ x q) =ᵐ[μ] (fun q => plus d q • x q) ∧
          (fun q : P => M₂ x q) =ᵐ[μ] (fun q => minus d q • x q) := by
    obtain ⟨C, _, hC⟩ := hMultipliers j
    obtain ⟨M₁,M₂,_,_,hM⟩ := (hC (orderedSlots d)).2.2.2 0 n
    exact ⟨M₁,M₂,hM⟩
  choose Mplus Mminus hM using hMeasured
  run_tac liftM (recordBoundary "SAME_POSITIVE_LIFTS_AND_NORMALIZED_L2_MULTIPLIERS")
  have hOrdinaryProduct (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T) :
      CovariantSobolev.SmoothTensor ad (fun q => a q • T q) ∧
      ∀ (j : ℕ) (q : P) (d : Fin j → Tan q),
        Jet (fun q => a q • T q) j q (orderedSlots d) =
          ((splits j).map (fun s =>
            realJet a ha (OrderedSplit.left s) q (orderedSlots (leftDirections s d)) •
              Jet T (OrderedSplit.right s) q (orderedSlots (rightDirections s d)))).sum := by
    let a₀ := originalRealScalarTensor a
    let ha₀ := original_real_scalar_tensor_smooth a ha
    obtain ⟨B,hB,_,hProd⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 0 a₀ T ha₀ hT
    let empty (q : P) : Fin 0 → Tan q := fun i => Fin.elim0 i
    have hBval : B = fun q => a q • T q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hh := hProd q 0 (empty q) (empty q) (empty q)
      change Jet B 0 q (pack 0 0 (empty q) (Fin.append (empty q) (empty q))) =
        (CovariantSobolev.jetAt ℝ g Dr a₀ 0 q (pack 0 0 (empty q) (empty q))) •
          Jet T 0 q (pack 0 0 (empty q) (empty q)) + 0 at hh
      have hh' := hh.trans (add_zero _)
      change B q _ = (a₀ q _) • T q _ at hh'
      have hv (z : Fin 0 → Tan q) : z = v := Subsingleton.elim _ _
      change B q v = a q • T q v
      simpa only [hv, a₀, originalRealScalarTensor, ContinuousMultilinearMap.constOfIsEmpty_apply] using hh'
    refine ⟨hBval ▸ hB, ?_⟩
    intro j q d
    have hh := hProd q j d (empty q) (empty q)
    change Jet B j q (pack 0 j d (Fin.append (empty q) (empty q))) =
      ((parts (List.ofFn d)).map (fun ab =>
        CovariantSobolev.jetAt ℝ g Dr a₀ ab.1.length q (pack 0 ab.1.length ab.1.get (empty q)) •
          Jet T ab.2.length q (pack 0 ab.2.length ab.2.get (empty q)))).sum at hh
    rw [hBval, orderedSlots_pack, ← list_splits j d, List.map_map] at hh
    refine hh.trans (congrArg List.sum ?_)
    apply List.map_congr_left
    intro s _
    have hReal : ∀ n (v : Fin (Rank 0 n) → Tan q),
        realJet a ha n q v = CovariantSobolev.jetAt ℝ g Dr a₀ n q v := by
      intro n v
      exact congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr a₀ ha₀
        original_real_trivial_covariant_derivative_smooth_on n q) v
    have hL := list_get_eval (p := 0) (fun n => CovariantSobolev.jetAt ℝ g Dr a₀ n q)
      (leftDirections s d) (empty q)
    have hR := list_get_eval (p := 0) (fun n => Jet T n q)
      (rightDirections s d) (empty q)
    exact congrArg₂ ((· • ·) : ℝ → ASDAdjoint.Fiber E q → ASDAdjoint.Fiber E q)
      (hL.trans ((hReal _ _).symm.trans
        (congrArg (realJet a ha (OrderedSplit.left s) q) (orderedSlots_pack _ _))))
      (hR.trans (congrArg (Jet T (OrderedSplit.right s) q) (orderedSlots_pack _ _)))
  run_tac liftM (recordBoundary "ACTUAL_ORDERED_LEIBNIZ_FOR_BOTH_SCALAR_WEIGHTS")
  have hDeltaJet (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T)
      (j : ℕ) (q : P) (d : Fin j → Tan q) :
      Jet (Δ T) j q (orderedSlots d) =
        -(∑ i : Fin 4, Jet T (j+2) q
          (orderedSlots (Fin.append d (fun _ : Fin 2 => frame q i)))) := by
    let H := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2
    have hH : CovariantSobolev.SmoothTensor ad H :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT 2
    have hΔ : Δ T = originalScalarMetricTrace E g H :=
      original_scalar_native_delta_core_eq_metric_trace E J g Aref Dref T hT
    obtain ⟨_,_, hTrace,_⟩ :=
      OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
        S hGeom H hH
    calc
      _ = -(∑ i : Fin 4, Jet H j q (fun l =>
          Fin.append (orderedSlots d) (fun _ : Fin 2 => frame q i) (Fin.cast (binary_rank j) l))) := by
        rw [hΔ]
        exact hTrace j q (orderedSlots d)
      _ = _ := by
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro i _
        let v : Fin (Rank 2 j) → Tan q := fun l =>
          Fin.append (orderedSlots d) (fun _ : Fin 2 => frame q i) (Fin.cast (binary_rank j) l)
        have hN := nestedJetAt_same E J g Aref Dref 0 T hT 2 j q v
        let h' : Rank 0 (2+j) = Rank 2 j := (rank_add 0 2 j).symm
        change Jet H j q v = Jet T (2+j) q (fun l => v (Fin.cast h' l)) at hN
        refine hN.trans ((jet_order_cast (fun n => Jet T n q) (Nat.add_comm 2 j) _).trans ?_)
        apply congrArg (Jet T (j+2) q)
        exact traceOrderedSlots d (frame q i) (binary_rank j)
          ((congrArg (Rank 0) (Nat.add_comm 2 j).symm).trans h')
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_TRACE_IN_THE_SAME_LAST_TWO_DIRECTIONS")
  have hMulSum (a : ℝ) {A : Type} (xs : List A) (f : A → ℝ) :
      a * (xs.map f).sum = (xs.map (fun b => a * f b)).sum := by
    induction xs with
    | nil => simp
    | cons b xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
  have hNegSum {A : Type} (xs : List A) (f : A → ℝ) :
      (xs.map (fun b => -f b)).sum = -(xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons b xs ih => simp only [List.map_cons, List.sum_cons, neg_add_rev, ih, add_comm]
  have hCancel (q : P) (a b z : ℝ) :
      a * (b * z) = (w q * a) * ((wi q * b) * z) := by
    have hp : w q * wi q = 1 := mul_inv_cancel₀ (hPos q).1.ne'
    calc
      _ = (w q * wi q) * (a * (b * z)) := by rw [hp, one_mul]
      _ = _ := by ring
  let tail {j : ℕ} (d : Fin j → Fin 4) (s : OrderedSplit j) (i : Fin 4) :=
    Fin.append (rightDirections s d) (fun _ : Fin 2 => i)
  let inputDir {j : ℕ} (d : Fin j → Fin 4) (s : OrderedSplit j) (i : Fin 4)
      (t : OrderedSplit (OrderedSplit.right s+2)) := rightDirections t (tail d s i)
  let coefficient₁ {j : ℕ} (d : Fin j → Fin 4) (s : OrderedSplit j) (i : Fin 4)
      (t : OrderedSplit (OrderedSplit.right s+2)) := plus (leftDirections t (tail d s i))
  let coefficient₂ {j : ℕ} (d : Fin j → Fin 4) (s : OrderedSplit j) := minus (leftDirections s d)
  have hActualCore (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T)
      (hTor : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T) :
      CovariantSobolev.SmoothTensor ad (conjugated T) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (conjugated T) ∧
      ∀ (j : ℕ) (q : P) (d : Fin j → Fin 4) (c : Fin r),
        eval (conjugated T) j q (orderedSlots d,c) =
          -((splits j).map (fun s => ∑ i : Fin 4,
            ((splits (OrderedSplit.right s+2)).map (fun t =>
              coefficient₂ d s q * (coefficient₁ d s i t q *
                eval T (OrderedSplit.right t) q (orderedSlots (inputDir d s i t),c)))).sum)).sum := by
    obtain ⟨hp, hProd⟩ := hOrdinaryProduct w hw T hT
    have hpo : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (physical T) :=
      original_orbifold_scalar_mul_tensor E S.atlas w hWorb 0 T hTor
    obtain ⟨hd, hdo⟩ := same_original_raw_literal_scalar_delta_orbifold S hGeom (physical T) hp hpo
    obtain ⟨hc, hConj⟩ := hOrdinaryProduct wi hwi (Δ (physical T)) hd
    refine ⟨hc, original_orbifold_scalar_mul_tensor E S.atlas wi hIorb 0 _ hdo, ?_⟩
    intro j q d c
    let A (s : OrderedSplit j) := realJet wi hwi (OrderedSplit.left s) q
      (orderedSlots (directions q (leftDirections s d)))
    let B (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2)) :=
      realJet w hw (OrderedSplit.left t) q (orderedSlots (directions q (leftDirections t (tail d s i))))
    let v (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2)) :=
      eval T (OrderedSplit.right t) q (orderedSlots (inputDir d s i t),c)
    have hΔ (s : OrderedSplit j) :
        read q c (Jet (Δ (physical T)) (OrderedSplit.right s) q
          (orderedSlots (directions q (rightDirections s d)))) =
          -(∑ i : Fin 4, ((splits (OrderedSplit.right s+2)).map (fun t => B s i t * v s i t)).sum) := by
      rw [hDeltaJet (physical T) hp, map_neg, map_sum]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      have hdirs : Fin.append (directions q (rightDirections s d)) (fun _ : Fin 2 => frame q i) =
          directions q (tail d s i) := by
        funext l
        refine Fin.addCases (m := OrderedSplit.right s) (n := 2) (fun a => ?_) (fun b => ?_) l
        · simp [directions, tail]
        · simp [directions, tail]
      rw [hdirs, hProd (OrderedSplit.right s+2) q (directions q (tail d s i)), map_list_sum, List.map_map]
      refine congrArg List.sum ?_
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, map_smul, smul_eq_mul]
      change B s i t * read q c (Jet T (OrderedSplit.right t) q
        (orderedSlots (directions q (inputDir d s i t)))) = B s i t * v s i t
      rw [← hEval]
    rw [hEval, hConj j q (directions q d), map_list_sum, List.map_map]
    calc
      _ = ((splits j).map (fun s =>
          -(∑ i : Fin 4, ((splits (OrderedSplit.right s+2)).map (fun t =>
            coefficient₂ d s q * (coefficient₁ d s i t q * v s i t))).sum))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro s _
        simp only [Function.comp_apply, map_smul, smul_eq_mul]
        change A s * read q c (Jet (Δ (physical T)) (OrderedSplit.right s) q
          (orderedSlots (directions q (rightDirections s d)))) = _
        rw [hΔ, mul_neg, Finset.mul_sum]
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro i _
        rw [hMulSum]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t _
        exact hCancel q (A s) (B s i t) (v s i t)
      _ = _ := hNegSum _ _
  run_tac liftM (recordBoundary "ORIGINAL_WEIGHT_FACTORS_CANCEL_AT_EACH_CORE_DIRECTION")
  let sourceSlot {j : ℕ} (k : ℕ) (hj : j ≤ k) (s : OrderedSplit j)
      (t : OrderedSplit (OrderedSplit.right s+2)) : Fin (k+2+1) :=
    ⟨OrderedSplit.right t, by
      have hs := split_right_le s
      have ht := split_right_le t
      omega⟩
  let term {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r)
      (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2)) :
      Jets (k+2) →L[ℝ] Lp ℝ 2 μ :=
    let n := OrderedSplit.right t
    let extract : Z n →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : idx n => ℝ) (orderedSlots (inputDir d s i t),c)
    let h := PiLp.proj (𝕜 := ℝ) 2 (fun l : Fin (k+2+1) => Lp (Z l.val) 2 μ) (sourceSlot k hj s t)
    (extract.compLpL 2 μ).comp ((Mminus (OrderedSplit.left s) (leftDirections s d) n).comp
      ((Mplus (OrderedSplit.left t) (leftDirections t (tail d s i)) n).comp h))
  let rawTerm {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r)
      (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2))
      (x : Jets (k+2)) (q : P) : ℝ :=
    coefficient₂ d s q * (coefficient₁ d s i t q *
      x.ofLp (sourceSlot k hj s t) q (orderedSlots (inputDir d s i t),c))
  have hTerm {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r)
      (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2))
      (x : Jets (k+2)) :
      (fun q : P => term k hj d c s i t x q) =ᵐ[μ] rawTerm k hj d c s i t x := by
    let n := OrderedSplit.right t
    let x₀ : Lp (Z n) 2 μ := x.ofLp (sourceSlot k hj s t)
    let y := Mplus (OrderedSplit.left t) (leftDirections t (tail d s i)) n x₀
    let z := Mminus (OrderedSplit.left s) (leftDirections s d) n y
    let extract : Z n →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : idx n => ℝ) (orderedSlots (inputDir d s i t),c)
    change (fun q : P => extract.compLpL 2 μ z q) =ᵐ[μ] _
    filter_upwards [extract.coeFn_compLpL z,
      (hM (OrderedSplit.left s) (leftDirections s d) n y).2,
      (hM (OrderedSplit.left t) (leftDirections t (tail d s i)) n x₀).1] with q hx hy hz
    rw [hx,hy,hz]
    rfl
  let termSum {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r) :=
    -((splits j).map (fun s => ∑ i : Fin 4,
      ((splits (OrderedSplit.right s+2)).map (term k hj d c s i)).sum)).sum
  let rawSum {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r)
      (x : Jets (k+2)) (q : P) :=
    -((splits j).map (fun s => ∑ i : Fin 4,
      ((splits (OrderedSplit.right s+2)).map (fun t => rawTerm k hj d c s i t x q)).sum)).sum
  have hSum {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r) (x : Jets (k+2)) :
      (fun q : P => termSum k hj d c x q) =ᵐ[μ] rawSum k hj d c x := by
    let l := (splits j)
    let M (s : OrderedSplit j) := ∑ i : Fin 4,
      ((splits (OrderedSplit.right s+2)).map (term k hj d c s i)).sum
    let f (s : OrderedSplit j) (q : P) := ∑ i : Fin 4,
      ((splits (OrderedSplit.right s+2)).map (fun t => rawTerm k hj d c s i t x q)).sum
    have hM' (s : OrderedSplit j) : (fun q : P => M s x q) =ᵐ[μ] f s := by
      simp only [M, sum_apply]
      let A (i : Fin 4) := ((splits (OrderedSplit.right s+2)).map (term k hj d c s i)).sum x
      have ha (i : Fin 4) :
          (fun q : P => A i q) =ᵐ[μ] (fun q =>
            ((splits (OrderedSplit.right s+2)).map (fun t => rawTerm k hj d c s i t x q)).sum) := by
        rw [show A i = ((splits (OrderedSplit.right s+2)).map (fun t => term k hj d c s i t x)).sum
          from clm_list_sum_apply (splits (OrderedSplit.right s+2)) (term k hj d c s i) x]
        exact lp_list_sum_read _ _ _ (fun t _ => hTerm k hj d c s i t x)
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ A, Filter.eventually_all.mpr ha] with q h₁ h₂
      exact h₁.trans (Finset.sum_congr rfl fun i _ => h₂ i)
    have hS := lp_list_sum_read l (fun s => M s x) f (fun s _ => hM' s)
    change (fun q : P => (-(l.map M).sum) x q) =ᵐ[μ] _
    rw [neg_apply, clm_list_sum_apply l M x]
    filter_upwards [Lp.coeFn_neg ((l.map (fun s => M s x)).sum), hS] with q h₁ h₂
    exact h₁.trans (congrArg Neg.neg h₂)
  let assemble (k : ℕ) (j : Fin (k+1)) : Jets (k+2) →L[ℝ] Lp (Z j.val) 2 μ :=
    ∑ a : idx j.val, ((insertCoord a).compLpL 2 μ).comp
      (termSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2)
  let ambient (k : ℕ) : Jets (k+2) →L[ℝ] Jets k := addJetSlots (assemble k)
  have hAmbientRead (k : ℕ) (j : Fin (k+1)) (x : Jets (k+2)) :
      ∀ᵐ q ∂μ, ∀ a : idx j.val,
        (ambient k x).ofLp j q a =
          rawSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2 x q := by
    let M (a : idx j.val) := termSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2 x
    let B (a : idx j.val) := (insertCoord a).compLpL 2 μ (M a)
    have hB (a : idx j.val) : (fun q : P => B a q) =ᵐ[μ] (fun q => insertCoord a (M a q)) :=
      (insertCoord a).coeFn_compLpL (M a)
    have hCore := Filter.eventually_all.mpr
      (fun a : idx j.val => hSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2 x)
    have h := Lp.coeFn_fun_finsetSum Finset.univ B
    filter_upwards [h, Filter.eventually_all.mpr hB, hCore] with q hq hBq hSq
    intro a
    rw [show (ambient k x).ofLp j = assemble k j x from addJetSlots_apply _ _ _]
    simp only [assemble, sum_apply]
    change (∑ b : idx j.val, B b) q a = _
    rw [hq]
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : idx j.val => ℝ) a) (∑ b : idx j.val, B b q) = _
    rw [map_sum, Finset.sum_eq_single a]
    · change B a q a = _
      rw [hBq a, insertCoord_apply, ite_eq_left rfl, hSq a]
    · intro b _ hb
      change B b q a = 0
      rw [hBq b, insertCoord_apply, ite_eq_right hb]
    · simp
  run_tac liftM (recordBoundary "FIVE_FINITE_SUM_OPERATIONS_ON_THE_ACTUAL_MEASURED_JET_SLOTS")
  have hCoreRead (k : ℕ) (a : Core k) (j : Fin (k+1)) :
      (fun q : P => (jet k a).ofLp j q) =ᵐ[μ] eval a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  have hCoreImage (k : ℕ) (a : Core (k+2)) :
      ∃ b : Core k, b.val.val = conjugated a.val.val ∧ ambient k (jet (k+2) a) = jet k b := by
    obtain ⟨hSmooth, hOrb, hPoint⟩ := hActualCore a.val.val a.val.property.1 a.property
    have hOutputRead (j : Fin (k+1)) :
        (fun q : P => (ambient k (jet (k+2) a)).ofLp j q) =ᵐ[μ] eval (conjugated a.val.val) j.val := by
      filter_upwards [hAmbientRead k j (jet (k+2) a), Filter.eventually_all.mpr (hCoreRead (k+2) a)] with q hq hin
      apply PiLp.ext
      intro b
      rw [hq b]
      have hb := hPoint j.val q (orderedDirections b.1) b.2
      rw [orderedSlots_directions] at hb
      rw [hb]
      apply congrArg Neg.neg
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      unfold rawTerm
      rw [hin (sourceSlot k (by omega : j.val ≤ k) s t)]
    have hMem (j : Fin (k+1)) : MemLp (eval (conjugated a.val.val) j.val) 2 μ :=
      (memLp_congr_ae (hOutputRead j)).mp (Lp.memLp ((ambient k (jet (k+2) a)).ofLp j))
    let b : Core k := ⟨⟨conjugated a.val.val, hSmooth, hMem⟩, hOrb⟩
    refine ⟨b,rfl,?_⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hOutputRead j).trans (hCoreRead k b j).symm)
  have hNative (k : ℕ) (x : X (k+2)) : ambient k x.val ∈ X k := by
    have hx : x.val ∈ closure (range (jet (k+2))) := by
      change x.val ∈ Native (k+2)
      rw [← hX]
      exact x.property
    change ambient k x.val ∈ (X k : Set (Jets k))
    rw [hX]
    change x.val ∈ (ambient k) ⁻¹' closure (range (jet k))
    apply closure_minimal _ (isClosed_closure.preimage (ambient k).continuous) hx
    rintro _ ⟨a,rfl⟩
    obtain ⟨b, _, hb⟩ := hCoreImage k a
    change ambient k (jet (k+2) a) ∈ closure (range (jet k))
    rw [hb]
    exact subset_closure (mem_range_self b)
  let N (k : ℕ) : X (k+2) →L[ℝ] X k :=
    ((ambient k).domRestrict (X (k+2))).codRestrict (X k) (hNative k)
  have hAction (k : ℕ) (a : Core (k+2)) (x : X (k+2)) (hx : x.val = jet (k+2) a) :
      ∃ b : Core k, b.val.val = conjugated a.val.val ∧ (N k x).val = jet k b := by
    obtain ⟨b,hb,hJet⟩ := hCoreImage k a
    refine ⟨b,hb,?_⟩
    change ambient k x.val = jet k b
    rw [hx,hJet]
  run_tac liftM (recordBoundary "EXACT_CONJUGATED_ORBIFOLD_CORE_AND_CLOSED_NATIVE_RANGE")
  let D (k : ℕ) := ‖N k‖ + 1
  refine ⟨D,N,fun k => ⟨by dsimp [D]; positivity, by dsimp [D]; linarith⟩,hAction,?_⟩
  intro k loDom loTarget hDom hTarget
  let emb (a : Core (k+2)) : X (k+2) :=
    ⟨jet (k+2) a, by
      change jet (k+2) a ∈ (X (k+2) : Set (Jets (k+2)))
      rw [hX]
      exact subset_closure (mem_range_self a)⟩
  have hOnCore (a : Core (k+2)) : loTarget (N k (emb a)) = N₀ (loDom (emb a)) := by
    let liftIndex (i : Fin 3) := Fin.castLE (by omega : 3 ≤ k+2+1) i
    let a₂ : Core 2 :=
      ⟨⟨a.val.val, a.val.property.1, fun i => a.val.property.2 (liftIndex i)⟩, a.property⟩
    have hdom : (loDom (emb a)).val = jet 2 a₂ := by
      apply PiLp.ext
      intro i
      rw [hDom]
      change (jet (k+2) a).ofLp (liftIndex i) = (jet 2 a₂).ofLp i
      exact Lp.ext ((hCoreRead (k+2) a (liftIndex i)).trans (hCoreRead 2 a₂ i).symm)
    obtain ⟨b,hb,hbJet⟩ := hAction k a (emb a) rfl
    obtain ⟨b₀,hb₀,hb₀Jet⟩ := hLow a₂ (loDom (emb a)) hdom
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      have hi := i.isLt
      omega
    subst i
    rw [hTarget,hbJet,hb₀Jet]
    apply Lp.ext
    have ha₂ : a₂.val.val = a.val.val := rfl
    filter_upwards [hCoreRead k b 0, hCoreRead 0 b₀ 0] with q hq hq₀
    rw [hq,hq₀]
    simp only [hb,hb₀,ha₂,Fin.val_zero]
  have hdense : DenseRange emb := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change x.val ∈ closure (Subtype.val '' range emb)
    rw [← Set.range_comp]
    change x.val ∈ Native (k+2)
    rw [← hX]
    exact x.property
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal (s := range emb)
    (t := {z | loTarget (N k z) = N₀ (loDom z)}) ?_
    (isClosed_eq (loTarget.continuous.comp (N k).continuous)
      (N₀.continuous.comp loDom.continuous)) (hdense x)
  rintro _ ⟨a,rfl⟩
  exact hOnCore a

run_cmd recordBoundary "SAME_LOWER_REFERENCE_ACTION_ON_THE_ORIGINAL_DENSE_CORE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction
