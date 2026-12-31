import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientActsCompactlyOnTheActualHighJets
import KnotHolonomy.ProofExecution20261113.OriginalAllLowerScalarSlotsAreSimultaneouslyCompactInTheGaugeDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 82000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 130000000
set_option linter.style.haveILetI false

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open private orderedSplits orderedSplits_length packOrderedSlots
  selectCFCSlot selectCFCSlot_apply fixedCFCBracketTerm nativeBracketHasFixedCFCValue
  packedDirectionsSurjective packOrderedSlots_map packOrderedSlots_zero
  mapAppendDirections mappedListDirections mappedOrderedSplitsSum from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

open private dense_core_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private l2Norm_le_sumCoordinateNorms l2Norm_le_mul_of_coordinateNorm
  compactOfDenseNormBound listNorm_le_length_mul from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientActsCompactlyOnTheActualHighJets

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactSmoothOneFormsActCompactlyOnTheActualScalarGauge

universe u

theorem compact_smooth_one_forms_act_compactly_on_the_actual_scalar_gauge :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun p k => ASDDomains.OrbifoldCore E J S.atlas g μ A D p k;
  let jet := fun p k (b : Core p k) => ASDDomains.jetMap E J S.atlas g μ A D p k b;
  let row := fun (p k : ℕ) (b : Tensor p) =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
      ASDDomains.coefficientBasis (fun _ => 1) b k;
  letI targetModule : Module ℝ (X 1 m) := Submodule.module (X 1 m);
  letI : MulAction ℝ (X 1 m) := targetModule.toDistribMulAction.toMulAction;
  S.GeometryConditions →
  ∀ (B : X 1 m →L[ℝ] X 0 (m+1) →L[ℝ] X 1 m)
      (block : Tensor 1 → Tensor 0 → Tensor 1),
    (∀ (a : Tensor 1) (b : Tensor 0) (q : P) (e : Fin 1 → Tan q) (f : Fin 0 → Tan q),
      block a b q (Fin.append e f) =
        OriginalASDDataToCoulombQuotient.originalAdjointCommutator (E.Fiber q) (a q e) (b q f)) →
    (∀ (a : Core 1 m) (b : Core 0 (m+1)) (x : X 1 m) (y : X 0 (m+1)),
      x.val = jet 1 m a → y.val = jet 0 (m+1) b →
      ∃ c : Core 1 m, (B x y).val = jet 1 m c ∧ c.val.val = block a.val.val b.val.val) →
    ∀ (a : Core 1 m) (x : X 1 m), x.val = jet 1 m a →
    ∀ (K₀ : Set (Completion.Ambient disk)), IsCompact K₀ →
    ∀ (M₀ : ℝ), 0 ≤ M₀ →
      (∀ j ≤ m, ∀ q : P, ‖row 1 j a.val.val q‖ ≤ M₀ ∧
        (q.val ∉ K₀ → row 1 j a.val.val q = 0)) →
      IsCompactOperator (B x : X 0 (m+1) → X 1 m) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ m Tensor Tan X Core jet row
  letI targetModule : Module Real (X 1 m) := Submodule.module (X 1 m)
  let _ : MulAction Real (X 1 m) := targetModule.toDistribMulAction.toMulAction
  intro hGeom B block hBlock hCore a x hx K₀ hK₀ M₀ hM₀ hSupport
  let d := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let Z (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := d) p j
  let Idx (p j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := d) p j
  let ad := ASDAdjoint.AdjointModel
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q basis
  let Br (q : P) := originalAdjointCommutator (E.Fiber q)
  let W {p : ℕ} (a : Tensor p) (j : ℕ) := row p j a
  let covJet {p : ℕ} (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.jetAt ad g D.val a j
  let modelBr := originalModelCFCCommutator d basis
  have hCFC (q : P) (b c : ASDAdjoint.Fiber E q) :
      CF q (Br q b c) = modelBr (CF q b) (CF q c) :=
    nativeBracketHasFixedCFCValue E J d basis q b c
  have jetZero {p : ℕ} (b : Tensor p) (q : P) (v : Fin p → Tan q) :
      covJet b 0 q v = b q v := by
    change b q (fun i => FiberBundle.extend (Model 4) (v i) q) = b q v
    exact congrArg (b q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have readSlot {p : ℕ} (b : Tensor p) (j : ℕ) (q : P)
      (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) :
      selectCFCSlot d p j α (W b j q) = CF q (covJet b j q (fun i => frame q (α i))) := by
    apply PiLp.ext
    intro k
    simp only [selectCFCSlot_apply, W, row, CovariantSobolev.weightedJet, one_mul]
    rfl
  have hBracket (b : Core 0 (m+1)) :
      ∀ (q : P) (n : ℕ) (ds : Fin n → Tan q) (v : Fin 1 → Tan q) (w : Fin 0 → Tan q),
        covJet (block a.val.val b.val.val) n q (packOrderedSlots 1 n ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a.val.val t.1.length q (packOrderedSlots 1 t.1.length t.1.get v))
              (covJet b.val.val t.2.length q (packOrderedSlots 0 t.2.length t.2.get w)))).sum := by
    obtain ⟨c, _, _, hJets⟩ :=
      OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion
        S hGeom 1 0 a.val.val b.val.val a.val.property.1 b.val.property.1
    have hSpec (q : P) (n : ℕ) (ds : Fin n → Tan q) (v : Fin 1 → Tan q) (w : Fin 0 → Tan q) :
        covJet c n q (packOrderedSlots 1 n ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a.val.val t.1.length q (packOrderedSlots 1 t.1.length t.1.get v))
              (covJet b.val.val t.2.length q (packOrderedSlots 0 t.2.length t.2.get w)))).sum :=
      hJets q n ds v w
    have hc : c = block a.val.val b.val.val := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro α
      obtain ⟨ds, v, w, rfl⟩ := packedDirectionsSurjective 1 0 0 α
      rw [packOrderedSlots_zero, hBlock]
      simpa only [packOrderedSlots_zero, List.ofFn_zero, orderedSplits, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_nil, jetZero, add_zero] using hSpec q 0 ds v w
    subst c
    exact hSpec
  let term (b : Core 0 (m+1)) (q : P) (v : Fin 1 → Fin 4) (w : Fin 0 → Fin 4) (t : List (Fin 4) × List (Fin 4)) :=
    fixedCFCBracketTerm d 1 0 t.1.length t.2.length basis
      (packOrderedSlots 1 t.1.length t.1.get v)
      (packOrderedSlots 0 t.2.length t.2.get w)
      (W a.val.val t.1.length q) (W b.val.val t.2.length q)
  let words (n : ℕ) (ds : Fin n → Fin 4) := orderedSplits (List.ofFn ds)
  have hDirectional (b : Core 0 (m+1)) (q : P) (n : ℕ) (ds : Fin n → Fin 4) (v : Fin 1 → Fin 4) (w : Fin 0 → Fin 4) :
      selectCFCSlot d 1 n (packOrderedSlots 1 n ds (Fin.append v w))
        (W (block a.val.val b.val.val) n q) = ((words n ds).map (term b q v w)).sum := by
    rw [readSlot, packOrderedSlots_map, mapAppendDirections (frame q) v w,
      hBracket, map_list_sum, List.map_map]
    let f (t : List (Tan q) × List (Tan q)) := CF q
      (Br q (covJet a.val.val t.1.length q (packOrderedSlots 1 t.1.length t.1.get (frame q ∘ v)))
        (covJet b.val.val t.2.length q (packOrderedSlots 0 t.2.length t.2.get (frame q ∘ w))))
    change ((orderedSplits (List.ofFn (frame q ∘ ds))).map f).sum = _
    rw [mappedOrderedSplitsSum (frame q) ds f]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rcases t with ⟨v', w'⟩
    dsimp only [f, Function.comp_apply, term]
    change _ = modelBr (selectCFCSlot d 1 v'.length _ (W a.val.val v'.length q))
      (selectCFCSlot d 0 w'.length _ (W b.val.val w'.length q))
    rw [readSlot, readSlot, hCFC]
    rw [mappedListDirections (frame q) 1 (fun j τ => covJet a.val.val j q τ) v' v,
      mappedListDirections (frame q) 0 (fun j τ => covJet b.val.val j q τ) w' w]
  have hCarrier (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) = closure (Set.range (jet p k)) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let inCore (b : Core 0 (m+1)) : X 0 (m+1) := ⟨jet 0 (m+1) b, by
    change jet 0 (m+1) b ∈ (X 0 (m+1) : Set (ASDDomains.JetSpace μ 0 (m+1)))
    rw [hCarrier]
    exact subset_closure (Set.mem_range_self b)⟩
  have hDense : DenseRange inCore := dense_core_map (jet 0 (m+1)) (X 0 (m+1)) (hCarrier 0 (m+1))
  let _ : CompleteSpace (X 1 m) :=
    (show IsClosed (X 1 m : Set (ASDDomains.JetSpace μ 1 m)) by
      rw [hCarrier]
      exact isClosed_closure).isComplete.completeSpace_coe
  let V : Set P := (fun q : P => q.val) ⁻¹' K₀
  let L (j : Fin (m+1)) : Type := Lp (Z 0 j.val) 2 μ
  let slot (j : Fin (m+1)) : Fin (m+1+1) :=
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩
  obtain ⟨R, _, hJcRead, hRTot⟩ :=
    OriginalAllLowerScalarSlotsAreSimultaneouslyCompactInTheGaugeDomain.all_lower_scalar_slots_are_simultaneously_compact_in_the_gauge_domain
      S hGeom K₀ hK₀
  let Jc (j : Fin (m+1)) : X 0 (m+1) → L j := fun y => R y j
  have hTotal : TotallyBounded ((R ∘ inCore) '' {b : Core 0 (m+1) | ‖inCore b‖ ≤ 2}) := by
    apply (hRTot (Metric.closedBall 0 2) Metric.isBounded_closedBall).subset
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨inCore b, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb, rfl⟩
  have hJcore (b : Core 0 (m+1)) (j : Fin (m+1)) :
      (fun q : P => Jc j (inCore b) q) =ᵐ[μ] V.indicator (W b.val.val j.val) := by
    refine (hJcRead j (inCore b)).trans ?_
    have h : (fun q : P => ((inCore b).val.ofLp (slot j)) q) =ᵐ[μ] W b.val.val j.val :=
      (b.val.property.2 (slot j)).coeFn_toLp
    change V.indicator (fun p : P => (inCore b).val.ofLp (slot j) p) =ᵐ[μ]
      V.indicator (W b.val.val j.val)
    filter_upwards [h] with q hq
    by_cases hmem : q ∈ V
    · simpa only [Set.indicator_of_mem hmem] using hq
    · simp only [Set.indicator_of_notMem hmem]
  let major (y : X 0 (m+1)) (q : P) : ℝ := ∑ j, ‖Jc j y q‖
  have hMajor (y : X 0 (m+1)) (q : P) : 0 ≤ major y q := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let normRow (y : X 0 (m+1)) (j : Fin (m+1)) : Lp ℝ 2 μ :=
    ((Lp.memLp (Jc j y)).norm).toLp _
  let majorLp (y : X 0 (m+1)) : Lp ℝ 2 μ := ∑ j, normRow y j
  have hMajorRead (y : X 0 (m+1)) : (fun q : P => majorLp y q) =ᵐ[μ] major y := by
    have hNorm (j : Fin (m+1)) : (fun q : P => normRow y j q) =ᵐ[μ] fun q => ‖Jc j y q‖ :=
      ((Lp.memLp (Jc j y)).norm).coeFn_toLp
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (normRow y), ae_all_iff.mpr hNorm] with q hs hN
    rw [Finset.sum_apply] at hs
    exact hs.trans (Finset.sum_congr rfl (fun j _ => hN j))
  have hMajorBound (y : X 0 (m+1)) : ‖majorLp y‖ ≤ ((m+1 : ℕ) : ℝ) * ‖R y‖ := by
    have hNorm (j : Fin (m+1)) : ‖normRow y j‖ = ‖Jc j y‖ := by
      dsimp only [normRow]
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    calc
      _ ≤ ∑ j, ‖normRow y j‖ := norm_sum_le _ _
      _ = ∑ j, ‖Jc j y‖ := Finset.sum_congr rfl (fun j _ => hNorm j)
      _ ≤ _ := by
        change (∑ j, ‖R y j‖) ≤ _
        simpa only [Fintype.card_fin, nsmul_eq_mul] using Pi.sum_norm_apply_le_norm (R y)
  have hSelect (p j : ℕ) (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) (v : Z p j) :
      ‖selectCFCSlot d p j α v‖ ≤ (d : ℝ) * ‖v‖ := by
    calc
      _ ≤ ∑ i, ‖selectCFCSlot d p j α v i‖ := l2Norm_le_sumCoordinateNorms _
      _ ≤ ∑ _ : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [selectCFCSlot_apply]
        exact PiLp.norm_apply_le v (α, i)
      _ = _ := by simp
  let bracketBound := ‖modelBr‖ * ((d : ℝ) * M₀) * (d : ℝ)
  have hBracketBound : 0 ≤ bracketBound :=
    mul_nonneg (mul_nonneg modelBr.opNorm_nonneg (mul_nonneg (Nat.cast_nonneg _) hM₀))
      (Nat.cast_nonneg _)
  let count (n : ℕ) := ∑ ds : Fin n → Fin 4, ((words n ds).length : ℝ)
  have hCount (n : ℕ) : 0 ≤ count n := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hWords (n : ℕ) (ds : Fin n → Fin 4) : ((words n ds).length : ℝ) ≤ count n :=
    Finset.single_le_sum (f := fun t : Fin n → Fin 4 => ((words n t).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ ds)
  let rowBound (n : ℕ) := (Fintype.card (Idx 1 n) : ℝ) * (count n * bracketBound)
  have hRowBound (n : ℕ) : 0 ≤ rowBound n :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCount n) hBracketBound)
  let orderMajor (n : ℕ) (y : X 0 (m+1)) (q : P) : ℝ :=
    ∑ j : Fin (m+1), if j.val ≤ n then ‖Jc j y q‖ else 0
  have hOrderNonneg (n : ℕ) (y : X 0 (m+1)) (q : P) : 0 ≤ orderMajor n y q :=
    Finset.sum_nonneg (fun j _ => by split <;> positivity)
  have hOrderLe (n : ℕ) (y : X 0 (m+1)) (q : P) : orderMajor n y q ≤ major y q :=
    Finset.sum_le_sum (fun j _ => by
      split
      · exact le_rfl
      · exact norm_nonneg _)
  have hTermZero (b : Core 0 (m+1)) (n : ℕ) (hn : n ≤ m) (q : P) (hq : q ∉ V)
      (ds : Fin n → Fin 4) (v : Fin 1 → Fin 4) (w : Fin 0 → Fin 4) (t : List (Fin 4) × List (Fin 4))
      (ht : t ∈ words n ds) : term b q v w t = 0 := by
    have hOrd := orderedSplits_length ht
    rw [List.length_ofFn] at hOrd
    have ha := (hSupport t.1.length (by omega) q).2 hq
    change W a.val.val t.1.length q = 0 at ha
    change modelBr (selectCFCSlot d 1 t.1.length _ (W a.val.val t.1.length q))
      (selectCFCSlot d 0 t.2.length _ (W b.val.val t.2.length q)) = 0
    rw [ha, map_zero, map_zero]
    rfl
  have hBlockZero (b : Core 0 (m+1)) (n : ℕ) (hn : n ≤ m) (q : P) (hq : q ∉ V) :
      W (block a.val.val b.val.val) n q = 0 := by
    apply PiLp.ext
    intro i
    obtain ⟨ds, v, w, hα⟩ := packedDirectionsSurjective 1 0 n i.1
    have heq := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i.2) (hDirectional b q n ds v w)
    rw [selectCFCSlot_apply, ← hα] at heq
    have hz : (words n ds).map (term b q v w) = (words n ds).map (fun _ => 0) :=
      List.map_congr_left (fun t ht => hTermZero b n hn q hq ds v w t ht)
    rw [heq, hz]
    simp
  have hPointwise (b : Core 0 (m+1)) (n : ℕ) (hn : n ≤ m) (q : P)
      (hMask : ∀ j : Fin (m+1), Jc j (inCore b) q = V.indicator (W b.val.val j.val) q) :
      ‖W (block a.val.val b.val.val) n q‖ ≤ rowBound n * orderMajor n (inCore b) q := by
    let T := orderMajor n (inCore b) q
    have hT : 0 ≤ T := hOrderNonneg _ _ _
    by_cases hmem : q ∈ V
    swap
    · rw [hBlockZero b n hn q hmem, norm_zero]
      exact mul_nonneg (hRowBound n) hT
    have hTerm (ds : Fin n → Fin 4) (v : Fin 1 → Fin 4) (w : Fin 0 → Fin 4)
        (t : List (Fin 4) × List (Fin 4)) (ht : t ∈ words n ds) :
        ‖term b q v w t‖ ≤ bracketBound * T := by
      have hOrd := orderedSplits_length ht
      rw [List.length_ofFn] at hOrd
      have hLeft : t.1.length ≤ m := by omega
      let j : Fin (m+1) := ⟨t.2.length, by omega⟩
      let α := packOrderedSlots 1 t.1.length t.1.get v
      let β := packOrderedSlots 0 t.2.length t.2.get w
      have hCoeff : ‖selectCFCSlot d 1 t.1.length α (W a.val.val t.1.length q)‖ ≤ (d : ℝ) * M₀ :=
        (hSelect _ _ _ _).trans (mul_le_mul_of_nonneg_left ((hSupport t.1.length hLeft q).1)
          (Nat.cast_nonneg _))
      change ‖modelBr (selectCFCSlot d 1 t.1.length α (W a.val.val t.1.length q))
        (selectCFCSlot d 0 t.2.length β (W b.val.val t.2.length q))‖ ≤ _
      have hread : Jc j (inCore b) q = W b.val.val t.2.length q := by
        simpa only [Set.indicator_of_mem hmem] using hMask j
      have hjn : j.val ≤ n := by dsimp only [j]; omega
      have hSlot : ‖Jc j (inCore b) q‖ ≤ T := by
        have h := Finset.single_le_sum
          (f := fun l : Fin (m+1) => if l.val ≤ n then ‖Jc l (inCore b) q‖ else 0)
          (fun l _ => by split <;> positivity) (Finset.mem_univ j)
        simpa only [ite_eq_left hjn] using h
      have hb : ‖selectCFCSlot d 0 t.2.length β (W b.val.val t.2.length q)‖ ≤ (d : ℝ) * T :=
        (hSelect _ _ _ _).trans (mul_le_mul_of_nonneg_left
           ((le_of_eq (congrArg norm hread.symm)).trans hSlot) (Nat.cast_nonneg _))
      calc
        _ ≤ ‖modelBr‖ * ‖selectCFCSlot d 1 t.1.length α (W a.val.val t.1.length q)‖ *
               ‖selectCFCSlot d 0 t.2.length β (W b.val.val t.2.length q)‖ :=
          modelBr.le_opNorm₂ _ _
        _ ≤ (‖modelBr‖ * ((d : ℝ) * M₀)) * ((d : ℝ) * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCoeff modelBr.opNorm_nonneg) hb (norm_nonneg _)
            (mul_nonneg modelBr.opNorm_nonneg (mul_nonneg (Nat.cast_nonneg _) hM₀))
        _ = _ := by dsimp only [bracketBound]; ring
    have hCoordinate (i : Idx 1 n) :
        ‖W (block a.val.val b.val.val) n q i‖ ≤ (count n * bracketBound) * T := by
      obtain ⟨ds, v, w, hα⟩ := packedDirectionsSurjective 1 0 n i.1
      have heq := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i.2) (hDirectional b q n ds v w)
      rw [selectCFCSlot_apply, ← hα] at heq
      rw [heq]
      calc
        _ ≤ ‖((words n ds).map (term b q v w)).sum‖ := PiLp.norm_apply_le _ _
        _ ≤ ((words n ds).length : ℝ) * (bracketBound * T) :=
          listNorm_le_length_mul _ _ _ (fun t ht => hTerm ds v w t ht)
        _ ≤ count n * (bracketBound * T) := mul_le_mul_of_nonneg_right (hWords n ds)
            (mul_nonneg hBracketBound hT)
        _ = _ := (mul_assoc _ _ _).symm
    calc
      _ ≤ ∑ i, ‖W (block a.val.val b.val.val) n q i‖ := l2Norm_le_sumCoordinateNorms _
      _ ≤ ∑ _ : Idx 1 n, (count n * bracketBound) * T :=
        Finset.sum_le_sum (fun i _ => hCoordinate i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rowBound, mul_assoc, T]
  let C : ℝ := (∑ i : Fin (m+1), rowBound i.val) * ((m+1 : ℕ) : ℝ)
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg (fun i _ => hRowBound i.val)) (Nat.cast_nonneg _)
  let OutSlot (i : Fin (m+1)) : Type := Lp (Z 1 i.val) 2 μ
  have hCoreBound (b : Core 0 (m+1)) : ‖B x (inCore b)‖ ≤ C * ‖R (inCore b)‖ := by
    obtain ⟨c, hc, hTensor⟩ := hCore a b x (inCore b) hx rfl
    let outJet : PiLp 2 OutSlot := (B x (inCore b)).val
    have hEach (i : Fin (m+1)) : ‖outJet i‖ ≤ rowBound i.val * ‖majorLp (inCore b)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      have hRead : (fun q : P => (B x (inCore b)).val i q) =ᵐ[μ]
          W (block a.val.val b.val.val) i.val := by
        rw [hc, ← hTensor]
        exact (c.val.property.2 i).coeFn_toLp
      filter_upwards [hRead, hMajorRead (inCore b), ae_all_iff.mpr (hJcore b)] with q hOut hMajorVal hMask
      change ‖(B x (inCore b)).val i q‖ ≤ rowBound i.val * ‖majorLp (inCore b) q‖
      rw [hOut, hMajorVal, Real.norm_of_nonneg (show 0 ≤ major (inCore b) q from hMajor _ _)]
      exact (hPointwise b i.val (by omega) q hMask).trans
        (mul_le_mul_of_nonneg_left (hOrderLe i.val (inCore b) q) (hRowBound i.val))
    have hFinite : ‖outJet‖ ≤ (∑ i : Fin (m+1), rowBound i.val) * ‖majorLp (inCore b)‖ :=
      l2Norm_le_mul_of_coordinateNorm outJet (fun i => rowBound i.val) ‖majorLp (inCore b)‖ hEach
    change ‖outJet‖ ≤ _
    refine hFinite.trans ?_
    change _ ≤ (∑ i : Fin (m+1), rowBound i.val) * ((m+1 : ℕ) : ℝ) * ‖R (inCore b)‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hMajorBound _) (Finset.sum_nonneg (fun i _ => hRowBound i.val))
  exact compactOfDenseNormBound inCore hDense (B x) R C hC hTotal hCoreBound

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let m := S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun p k => ASDDomains.OrbifoldCore E J S.atlas g μ A D p k;
  let jet := fun p k (b : Core p k) => ASDDomains.jetMap E J S.atlas g μ A D p k b;
  let row := fun (p k : ℕ) (b : Tensor p) =>
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
      ASDDomains.coefficientBasis (fun _ => 1) b k;
  letI targetModule : Module ℝ (X 1 m) := Submodule.module (X 1 m);
  letI : MulAction ℝ (X 1 m) := targetModule.toDistribMulAction.toMulAction;
  S.GeometryConditions →
  ∀ (B : X 1 m →L[ℝ] X 0 (m+1) →L[ℝ] X 1 m)
      (block : Tensor 1 → Tensor 0 → Tensor 1),
    (∀ (a : Tensor 1) (b : Tensor 0) (q : P) (e : Fin 1 → Tan q) (f : Fin 0 → Tan q),
      block a b q (Fin.append e f) =
        OriginalASDDataToCoulombQuotient.originalAdjointCommutator (E.Fiber q) (a q e) (b q f)) →
    (∀ (a : Core 1 m) (b : Core 0 (m+1)) (x : X 1 m) (y : X 0 (m+1)),
      x.val = jet 1 m a → y.val = jet 0 (m+1) b →
      ∃ c : Core 1 m, (B x y).val = jet 1 m c ∧ c.val.val = block a.val.val b.val.val) →
    ∀ (a : Core 1 m) (x : X 1 m), x.val = jet 1 m a →
    ∀ (K₀ : Set (Completion.Ambient disk)), IsCompact K₀ →
    ∀ (M₀ : ℝ), 0 ≤ M₀ →
      (∀ j ≤ m, ∀ q : P, ‖row 1 j a.val.val q‖ ≤ M₀ ∧
        (q.val ∉ K₀ → row 1 j a.val.val q = 0)) →
      IsCompactOperator (B x : X 0 (m+1) → X 1 m) := compact_smooth_one_forms_act_compactly_on_the_actual_scalar_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompactSmoothOneFormsActCompactlyOnTheActualScalarGauge
