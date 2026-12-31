import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceLaplacianPreservesLocalJetEnergy
universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.GaugeGeometry
open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  pack splits leftDirections rightDirections parts list_splits list_get_eval
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private abbrev Rank := CovariantSobolev.tensorRank

private theorem scalar_rank (j : ℕ) : Rank 0 j = j := by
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

private theorem orderedSlots_append {V : Type*} {j : ℕ} (d : Fin j → V) (v : V) :
    Fin.addCases (m := Rank 0 j) (n := 2) (orderedSlots d) (fun _ => v) =
      orderedSlots (Fin.append d (fun _ : Fin 2 => v)) := by
  funext l
  refine Fin.addCases (m := Rank 0 j) (n := 2) (fun a => ?_) (fun b => ?_) l
  · rw [Fin.addCases_left]
    unfold orderedSlots
    have hc : Fin.cast (scalar_rank (j+2)) (Fin.castAdd 2 a) =
        Fin.castAdd 2 (Fin.cast (scalar_rank j) a) := Fin.ext rfl
    rw [hc, Fin.append_left]
  · rw [Fin.addCases_right]
    unfold orderedSlots
    have hc : Fin.cast (scalar_rank (j+2)) (Fin.natAdd (Rank 0 j) b) =
        Fin.natAdd j b := by
      apply Fin.ext
      change Rank 0 j + b.val = j + b.val
      rw [scalar_rank]
    rw [hc, Fin.append_right]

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

private theorem clm_list_sum_apply {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Type} (l : List A)
    (T : A → V →L[ℝ] F) (x : V) :
    (l.map T).sum x = (l.map (fun a => T a x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, add_apply, ih]

private theorem norm_list_sum_le_weighted {A : Type*} (l : List A)
    (f b : A → ℝ) (z : ℝ) (h : ∀ a ∈ l, ‖f a‖ ≤ b a * z) :
    ‖(l.map f).sum‖ ≤ (l.map b).sum * z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (h a List.mem_cons_self) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht))))

private theorem norm_list_sum_le_count {A : Type*} (l : List A) (f : A → ℝ)
    (z : ℝ) (h : ∀ a ∈ l, ‖f a‖ ≤ z) :
    ‖(l.map f).sum‖ ≤ (l.length : ℝ) * z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    calc
      _ ≤ ‖f a‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ z + (l.length : ℝ) * z :=
        add_le_add (h a List.mem_cons_self) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
      _ = _ := add_comm _ _

private theorem integrate_slot_energy {P ι κ : Type*} [MeasurableSpace P]
    [Fintype ι] [Fintype κ] {μ : Measure P}
    {F : ι → Type*} {H : κ → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ j, NormedAddCommGroup (H j)]
    (a : ∀ i, Lp (F i) 2 μ) (b : ∀ j, Lp (H j) 2 μ) (C : ℝ) (U : Set P)
    (h : ∀ᵐ q ∂μ, (∑ j, ‖b j q‖ ^ 2) ≤ C * ∑ i, ‖a i q‖ ^ 2) :
    (∑ j, ∫ q in U, ‖b j q‖ ^ 2 ∂μ) ≤ C * ∑ i, ∫ q in U, ‖a i q‖ ^ 2 ∂μ := by
  have ha (i : ι) : Integrable (fun q => ‖a i q‖ ^ 2) (μ.restrict U) :=
    ((Lp.memLp (a i)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).restrict
  have hb (j : κ) : Integrable (fun q => ‖b j q‖ ^ 2) (μ.restrict U) :=
    ((Lp.memLp (b j)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).restrict
  have hi := integral_mono_ae
    (integrable_finsetSum Finset.univ (fun j _ => hb j))
    ((integrable_finsetSum Finset.univ (fun i _ => ha i)).const_mul C)
    (ae_restrict_of_ae (s := U) h)
  rw [integral_finsetSum Finset.univ (fun j _ => hb j), integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => ha i)] at hi
  exact hi

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_weight_conjugated_reference_laplacian_has_locality_and_all_order_native_energy :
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
        ∃ (N : ∀ k : ℕ, X (k+2) →L[ℝ] X k) (C : ℕ → ℝ),
          N 0 = N₀ ∧
          (∀ (k : ℕ) (a : Core (k+2)) (x : X (k+2)), x.val = jet (k+2) a →
            ∃ b : Core k, b.val.val = conjugated a.val.val ∧ (N k x).val = jet k b) ∧
          ∀ k : ℕ, 0 < C k ∧
            (∀ x : X (k+2), ∀ᵐ q ∂μ,
              (∑ j : Fin (k+1), ‖(N k x).val.ofLp j q‖ ^ 2) ≤
                C k * ∑ i : Fin (k+2+1), ‖x.val.ofLp i q‖ ^ 2) ∧
            ∀ U : Set P, MeasurableSet U →
              (∀ x : X (k+2),
                (∑ j : Fin (k+1), ∫ q in U, ‖(N k x).val.ofLp j q‖ ^ 2 ∂μ) ≤
                  C k * ∑ i : Fin (k+2+1), ∫ q in U, ‖x.val.ofLp i q‖ ^ 2 ∂μ) ∧
              ∀ x y : X (k+2),
                (∀ i : Fin (k+2+1), (fun q : P => x.val.ofLp i q) =ᵐ[μ.restrict U]
                  (fun q : P => y.val.ofLp i q)) →
                ∀ j : Fin (k+1), (fun q : P => (N k x).val.ofLp j q) =ᵐ[μ.restrict U]
                  (fun q : P => (N k y).val.ofLp j q)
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
  obtain ⟨_, N, _, hAction, hCompare⟩ :=
    OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction.the_same_original_weight_conjugated_reference_laplacian_extends_to_every_higher_native_domain
      S hGeom hFrame reducible hWeight region hRegionOpen hRegion X hX N₀ hLow
  have hSameLow : N 0 = N₀ := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun
      (hCompare 0 (ContinuousLinearMap.id ℝ (X 2)) (ContinuousLinearMap.id ℝ (X 0))
        (fun _ _ => rfl) (fun _ => rfl)) x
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
  obtain ⟨_, _, hPos, _⟩ :=
    OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets.the_same_positive_full_axis_weight_and_reciprocal_have_exact_normalized_covariant_jets
      S hGeom reducible hWeight
  choose B hB hBounds using hMultipliers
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
    obtain ⟨M₁,M₂,_,_,hM⟩ := (hBounds j (orderedSlots d)).2.2.2 0 n
    exact ⟨M₁,M₂,hM⟩
  choose Mplus Mminus hM using hMeasured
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
  have hActualCore (T : Tensor 0) (hT : CovariantSobolev.SmoothTensor ad T) :
      ∀ (j : ℕ) (q : P) (d : Fin j → Fin 4) (c : Fin r),
        eval (conjugated T) j q (orderedSlots d,c) =
          -((splits j).map (fun s => ∑ i : Fin 4,
            ((splits (OrderedSplit.right s+2)).map (fun t =>
              coefficient₂ d s q * (coefficient₁ d s i t q *
                eval T (OrderedSplit.right t) q (orderedSlots (inputDir d s i t),c)))).sum)).sum := by
    obtain ⟨hp, hProd⟩ := hOrdinaryProduct w hw T hT
    obtain ⟨hd, _, hDeltaRead⟩ :=
      OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace.the_actual_unweighted_reference_laplacian_has_the_covariant_negative_trace_at_every_order
        S hGeom (physical T) hp
    obtain ⟨_, hConj⟩ := hOrdinaryProduct wi hwi (Δ (physical T)) hd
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
      rw [← hEval]
      have hh := hDeltaRead (OrderedSplit.right s) q (orderedSlots (rightDirections s d),c)
      change eval (Δ (physical T)) (OrderedSplit.right s) q
          (orderedSlots (rightDirections s d),c) =
        -(∑ i : Fin 4, eval (physical T) (OrderedSplit.right s+2) q
          (Fin.addCases (m := Rank 0 (OrderedSplit.right s)) (n := 2)
            (orderedSlots (rightDirections s d)) (fun _ => i),c)) at hh
      rw [hh]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      rw [orderedSlots_append, hEval, hProd (OrderedSplit.right s+2) q (directions q (tail d s i)),
        map_list_sum, List.map_map]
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
  have hCoreRead (k : ℕ) (a : Core k) (j : Fin (k+1)) :
      (fun q : P => (jet k a).ofLp j q) =ᵐ[μ] eval a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  -- Read each measured coordinate of the already constructed native operator.
  let coord (j : ℕ) (a : idx j) : Z j →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : idx j => ℝ) a
  let output (k : ℕ) (j : Fin (k+1)) (a : idx j.val) : X (k+2) →L[ℝ] Lp ℝ 2 μ :=
    ((coord j.val a).compLpL 2 μ).comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun l : Fin (k+1) => Lp (Z l.val) 2 μ) j).comp
        ((X k).subtypeL.comp (N k)))
  have hOutput (k : ℕ) (j : Fin (k+1)) (a : idx j.val) (x : X (k+2)) :
      (fun q : P => output k j a x q) =ᵐ[μ] (fun q => (N k x).val.ofLp j q a) :=
    (coord j.val a).coeFn_compLpL ((N k x).val.ofLp j)
  have hRead (k : ℕ) (j : Fin (k+1)) (a : idx j.val) (x : X (k+2)) :
      (fun q : P => (N k x).val.ofLp j q a) =ᵐ[μ]
        rawSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2 x.val := by
    let hj : j.val ≤ k := by omega
    let check : X (k+2) →L[ℝ] Lp ℝ 2 μ :=
      (termSum k hj (orderedDirections a.1) a.2).comp (X (k+2)).subtypeL
    have hCheck (y : X (k+2)) : (fun q : P => check y q) =ᵐ[μ]
        rawSum k hj (orderedDirections a.1) a.2 y.val :=
      hSum k hj (orderedDirections a.1) a.2 y.val
    have hEqual : output k j a x = check x := by
      have hx : x.val ∈ closure (range (jet (k+2))) := by
        change x.val ∈ Native (k+2)
        rw [← hX]
        exact x.property
      let emb (u : Core (k+2)) : X (k+2) :=
        ⟨jet (k+2) u, by
          change jet (k+2) u ∈ (X (k+2) : Set (Jets (k+2)))
          rw [hX]
          exact subset_closure (mem_range_self u)⟩
      have hx' : x ∈ closure (range emb) := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
        exact hx
      apply closure_minimal (s := range emb)
        (t := {z | output k j a z = check z}) _ (isClosed_eq (output k j a).continuous check.continuous) hx'
      rintro _ ⟨u,rfl⟩
      obtain ⟨b, hb, hbJet⟩ := hAction k u (emb u) rfl
      apply Lp.ext
      filter_upwards [hOutput k j a (emb u), hCheck (emb u), hCoreRead k b j,
        Filter.eventually_all.mpr (hCoreRead (k+2) u)] with q hq hr hOut hIn
      change output k j a (emb u) q = check (emb u) q
      rw [hq, hr, hbJet, hOut, hb]
      have hformula := hActualCore u.val.val u.val.property.1 j.val q (orderedDirections a.1) a.2
      rw [orderedSlots_directions] at hformula
      rw [hformula]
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
      change _ = coefficient₂ (orderedDirections a.1) s q *
        (coefficient₁ (orderedDirections a.1) s i t q *
          (jet (k+2) u).ofLp (sourceSlot k hj s t) q
            (orderedSlots (inputDir (orderedDirections a.1) s i t),a.2))
      rw [hIn (sourceSlot k hj s t)]
    exact (hOutput k j a x).symm.trans (hEqual ▸ hCheck x)
  -- The same finite family of normalized coefficients is bounded before choosing inputs or sets.
  let uniform (k : ℕ) := ∑ l : Fin (k+2+1), B l.val
  have hUniform (k : ℕ) : 0 ≤ uniform k :=
    Finset.sum_nonneg (fun l _ => (hB l.val).le)
  have hBUniform (k l : ℕ) (hl : l ≤ k+2) : B l ≤ uniform k := by
    let a : Fin (k+2+1) := ⟨l, by omega⟩
    exact Finset.single_le_sum (f := fun l : Fin (k+2+1) => B l.val)
      (fun l _ => (hB l.val).le) (Finset.mem_univ a)
  have hLeft {j : ℕ} (s : OrderedSplit j) : OrderedSplit.left s ≤ j := by
    have h := Fintype.card_congr (OrderedSplit.order s)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  let wordCount (j : ℕ) :=
    ((splits j).map (fun s => ∑ _i : Fin 4,
      ((splits (OrderedSplit.right s+2)).length : ℝ))).sum
  let slotBound (k j : ℕ) := wordCount j * (uniform k) ^ 2
  have hSlotBound (k j : ℕ) : 0 ≤ slotBound k j := by
    refine mul_nonneg ?_ (sq_nonneg _)
    apply List.sum_nonneg
    intro a ha
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let energy (k : ℕ) (x : Jets (k+2)) (q : P) :=
    ∑ i : Fin (k+2+1), ‖x.ofLp i q‖ ^ 2
  have hEnergy (k : ℕ) (x : Jets (k+2)) (q : P) : 0 ≤ energy k x q :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hRawTerm {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r)
      (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2))
      (x : Jets (k+2)) (q : P) :
      ‖rawTerm k hj d c s i t x q‖ ≤ (uniform k)^2 * Real.sqrt (energy k x q) := by
    have hs := split_right_le s
    have he := hEnergy k x q
    have h₁ : ‖coefficient₁ d s i t q‖ ≤ uniform k := by
      have h := ((hBounds (OrderedSplit.left t)
        (orderedSlots (leftDirections t (tail d s i)))).2.2.1 q).1
      exact h.trans (hBUniform k (OrderedSplit.left t) (le_trans (hLeft t) (by omega)))
    have h₂ : ‖coefficient₂ d s q‖ ≤ uniform k := by
      have h := ((hBounds (OrderedSplit.left s)
        (orderedSlots (leftDirections s d))).2.2.1 q).2
      exact h.trans (hBUniform k (OrderedSplit.left s) (le_trans (hLeft s) (by omega)))
    let a := sourceSlot k hj s t
    have hAt : ‖x.ofLp a q‖ ≤ Real.sqrt (energy k x q) := by
      apply (Real.le_sqrt (norm_nonneg _) he).2
      exact Finset.single_le_sum (f := fun l : Fin (k+2+1) => ‖x.ofLp l q‖ ^ 2)
        (fun l _ => sq_nonneg ‖x.ofLp l q‖) (Finset.mem_univ a)
    have hv : ‖x.ofLp a q (orderedSlots (inputDir d s i t), c)‖ ≤
        Real.sqrt (energy k x q) :=
      (PiLp.norm_apply_le (x.ofLp a q) (orderedSlots (inputDir d s i t),c)).trans hAt
    change ‖coefficient₂ d s q * (coefficient₁ d s i t q *
        x.ofLp a q (orderedSlots (inputDir d s i t),c))‖ ≤ _
    rw [norm_mul (coefficient₂ d s q) _, norm_mul (coefficient₁ d s i t q) _]
    calc
      _ ≤ uniform k * (uniform k * Real.sqrt (energy k x q)) :=
        mul_le_mul h₂
          (mul_le_mul h₁ hv (norm_nonneg _) (hUniform k))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hUniform k)
      _ = _ := by rw [pow_two, mul_assoc]
  have hRawSum {j : ℕ} (k : ℕ) (hj : j ≤ k) (d : Fin j → Fin 4) (c : Fin r)
      (x : Jets (k+2)) (q : P) :
      ‖rawSum k hj d c x q‖ ≤ slotBound k j * Real.sqrt (energy k x q) := by
    let z := (uniform k)^2 * Real.sqrt (energy k x q)
    let terms (s : OrderedSplit j) (i : Fin 4) (t : OrderedSplit (OrderedSplit.right s+2)) :=
      rawTerm k hj d c s i t x q
    let block (s : OrderedSplit j) (i : Fin 4) := ((splits (OrderedSplit.right s+2)).map (terms s i)).sum
    let count (s : OrderedSplit j) := ∑ _i : Fin 4,
      ((splits (OrderedSplit.right s+2)).length : ℝ)
    have hBlock (s : OrderedSplit j) (i : Fin 4) :
        ‖block s i‖ ≤ ((splits (OrderedSplit.right s+2)).length : ℝ) * z :=
      norm_list_sum_le_count _ _ z (fun t _ => hRawTerm k hj d c s i t x q)
    have hCount (s : OrderedSplit j) : ‖∑ i : Fin 4, block s i‖ ≤ count s * z := by
      change ‖∑ i : Fin 4, block s i‖ ≤ (∑ _i : Fin 4,
        ((splits (OrderedSplit.right s+2)).length : ℝ)) * z
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hBlock s i))
    change ‖-((splits j).map (fun s => ∑ i, block s i)).sum‖ ≤ _
    rw [norm_neg]
    calc
      _ ≤ wordCount j * z :=
        norm_list_sum_le_weighted (splits j) (fun s => ∑ i, block s i) count z (fun s _ => hCount s)
      _ = _ := by dsimp only [z, slotBound]; rw [mul_assoc]
  let C₀ (k : ℕ) := ∑ j : Fin (k+1), ∑ _a : idx j.val, (slotBound k j.val)^2
  let C (k : ℕ) := C₀ k + 1
  have hC₀ (k : ℕ) : 0 ≤ C₀ k :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun _ _ => sq_nonneg (slotBound k j.val)))
  have hPoint (k : ℕ) (x : X (k+2)) : ∀ᵐ q ∂μ,
      (∑ j : Fin (k+1), ‖(N k x).val.ofLp j q‖ ^ 2) ≤ C k * energy k x.val q := by
    have hReadAll (j : Fin (k+1)) : ∀ᵐ q ∂μ, ∀ a : idx j.val,
        (N k x).val.ofLp j q a =
          rawSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2 x.val q :=
      Filter.eventually_all.mpr (fun a => hRead k j a x)
    filter_upwards [Filter.eventually_all.mpr hReadAll] with q hq
    have he := hEnergy k x.val q
    have hSquare (j : Fin (k+1)) (a : idx j.val) :
        ‖(N k x).val.ofLp j q a‖ ^ 2 ≤ (slotBound k j.val)^2 * energy k x.val q := by
      rw [hq j a]
      calc
        _ ≤ (slotBound k j.val * Real.sqrt (energy k x.val q)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (hRawSum k (by omega : j.val ≤ k) (orderedDirections a.1) a.2 x.val q) 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt he]
    calc
      _ = ∑ j : Fin (k+1), ∑ a : idx j.val, ‖(N k x).val.ofLp j q a‖ ^ 2 := by
        exact Finset.sum_congr rfl (fun j _ => EuclideanSpace.norm_sq_eq ((N k x).val.ofLp j q))
      _ ≤ C₀ k * energy k x.val q := by
        unfold C₀
        simp only [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun a _ => hSquare j a))
      _ ≤ C k * energy k x.val q :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) he
  refine ⟨N, C, hSameLow, hAction, ?_⟩
  intro k
  refine ⟨by dsimp only [C]; linarith [hC₀ k], hPoint k, ?_⟩
  intro U _
  refine ⟨?_, ?_⟩
  · intro x
    exact integrate_slot_energy (fun i => x.val.ofLp i) (fun j => (N k x).val.ofLp j)
      (C k) U (hPoint k x)
  · intro x y hxy j
    have hZero (i : Fin (k+2+1)) :
        (fun q : P => (x-y).val.ofLp i q) =ᵐ[μ.restrict U] (fun _ => 0) := by
      have hSub := ae_restrict_of_ae (s := U) (Lp.coeFn_sub (x.val.ofLp i) (y.val.ofLp i))
      filter_upwards [hSub, hxy i] with q hq he
      change (x.val.ofLp i - y.val.ofLp i) q = 0
      exact hq.trans (sub_eq_zero.mpr he)
    have hNsub : ∀ᵐ q ∂(μ.restrict U), (N k (x-y)).val.ofLp j q =
        (N k x).val.ofLp j q - (N k y).val.ofLp j q := by
      rw [map_sub]
      exact ae_restrict_of_ae (Lp.coeFn_sub ((N k x).val.ofLp j) ((N k y).val.ofLp j))
    filter_upwards [ae_restrict_of_ae (s := U) (hPoint k (x-y)),
      Filter.eventually_all.mpr hZero, hNsub] with q hq hz hsub
    have hEnergyZero : energy k (x-y).val q = 0 := by
      unfold energy
      apply Finset.sum_eq_zero
      intro i _
      rw [hz i, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hSum : (∑ j' : Fin (k+1), ‖(N k (x-y)).val.ofLp j' q‖ ^ 2) ≤ 0 := by
      change (∑ j' : Fin (k+1), ‖(N k (x-y)).val.ofLp j' q‖ ^ 2) ≤
        C k * energy k (x-y).val q at hq
      simpa only [hEnergyZero, mul_zero] using hq
    have hj : ‖(N k (x-y)).val.ofLp j q‖ ^ 2 ≤
        ∑ j' : Fin (k+1), ‖(N k (x-y)).val.ofLp j' q‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin (k+1) => ‖(N k (x-y)).val.ofLp j' q‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hnorm : ‖(N k (x-y)).val.ofLp j q‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (hj.trans hSum) (sq_nonneg _))
    exact sub_eq_zero.mp (hsub.symm.trans (norm_eq_zero.mp hnorm))

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceLaplacianPreservesLocalJetEnergy
