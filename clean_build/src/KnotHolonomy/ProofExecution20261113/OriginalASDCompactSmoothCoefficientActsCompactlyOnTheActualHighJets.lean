import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientActsCompactlyOnTheActualHighJets
universe u

def ExpectedWholeB2275 : Prop :=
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
  letI targetModule : Module ℝ (X 2 (m-1)) := Submodule.module (X 2 (m-1));
  letI : MulAction ℝ (X 2 (m-1)) := targetModule.toDistribMulAction.toMulAction;
  S.GeometryConditions →
  ∀ (B : X 1 (m-1) →L[ℝ] X 1 m →L[ℝ] X 2 (m-1))
      (block : Tensor 1 → Tensor 1 → Tensor 2),
    (∀ (a b : Tensor 1) (q : P) (e f : Fin 1 → Tan q),
      block a b q (Fin.append e f) =
        OriginalASDDataToCoulombQuotient.originalAdjointCommutator (E.Fiber q) (a q e) (b q f)) →
    (∀ (a : Core 1 (m-1)) (b : Core 1 m) (x : X 1 (m-1)) (y : X 1 m),
      x.val = jet 1 (m-1) a → y.val = jet 1 m b →
      ∃ c : Core 2 (m-1), (B x y).val = jet 2 (m-1) c ∧ c.val.val = block a.val.val b.val.val) →
    ∀ (a : Core 1 (m-1)) (x : X 1 (m-1)), x.val = jet 1 (m-1) a →
    ∀ (K₀ : Set (Completion.Ambient disk)), IsCompact K₀ →
    ∀ (M₀ : ℝ), 0 ≤ M₀ →
      (∀ j ≤ m-1, ∀ q : P, ‖row 1 j a.val.val q‖ ≤ M₀ ∧
        (q.val ∉ K₀ → row 1 j a.val.val q = 0)) →
      IsCompactOperator (B x : X 1 m → X 2 (m-1))

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open private orderedSplits orderedSplits_length packOrderedSlots
  selectCFCSlot selectCFCSlot_apply fixedCFCBracketTerm nativeBracketHasFixedCFCValue
  packedDirectionsSurjective packOrderedSlots_map packOrderedSlots_zero
  mapAppendDirections mappedListDirections mappedOrderedSplitsSum from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts

open private dense_core_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open private compact_of_dense_coordinate_comparison from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

private theorem l2Norm_le_sumCoordinateNorms {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)] (v : PiLp 2 F) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩

private theorem l2Norm_le_mul_of_coordinateNorm {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)]
    (z : PiLp 2 F) (bound : ι → ℝ) (M : ℝ) (h : ∀ i, ‖z i‖ ≤ bound i * M) :
    ‖z‖ ≤ (∑ i, bound i) * M := by
  calc
    _ ≤ ∑ i, ‖z i‖ := l2Norm_le_sumCoordinateNorms z
    _ ≤ ∑ i, bound i * M := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [Finset.sum_mul]

private theorem compactOfDenseNormBound {A X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : A → X) (he : DenseRange e) (B : X →L[ℝ] Y) (R : X →L[ℝ] Z)
    (C : ℝ) (hC : 0 ≤ C) (hr : TotallyBounded ((R ∘ e) '' {a | ‖e a‖ ≤ 2}))
    (hb : ∀ a, ‖B (e a)‖ ≤ C * ‖R (e a)‖) : IsCompactOperator (B : X → Y) := by
  let Q := {x : X | ‖B x‖ ≤ C * ‖R x‖}
  have hQ : IsClosed Q := isClosed_le B.continuous.norm (continuous_const.mul R.continuous.norm)
  have hSubset : Set.range e ⊆ Q := by
    rintro _ ⟨a, rfl⟩
    exact hb a
  have hBound (x : X) : ‖B x‖ ≤ C * ‖R x‖ :=
    (hQ.closure_subset_iff.mpr hSubset) (he x)
  apply compact_of_dense_coordinate_comparison e he B (R ∘ e) C hC hr
  intro a b
  simpa only [Function.comp_apply, dist_eq_norm, map_sub] using hBound (e a - e b)

private theorem listNorm_le_length_mul {ι F : Type*} [SeminormedAddCommGroup F]
    (s : List ι) (f : ι → F) (C : ℝ) (h : ∀ b ∈ s, ‖f b‖ ≤ C) :
    ‖(s.map f).sum‖ ≤ (s.length : ℝ) * C := by
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc
      _ ≤ ‖f b‖ + ‖(s.map f).sum‖ := norm_add_le _ _
      _ ≤ C + (s.length : ℝ) * C :=
        add_le_add (h b List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      _ = _ := add_comm _ _

set_option linter.style.haveILetI false in
/-- The same fixed compactly supported smooth coefficient gives a compact
linear map on the original native source, with the original bracket output. -/
theorem the_original_asd_compact_smooth_coefficient_acts_compactly_on_the_actual_high_jets
    : ExpectedWholeB2275.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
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
  intro E J g A D μ m Tensor Tan X Core jet row
  letI targetModule : Module Real (X 2 (m-1)) := Submodule.module (X 2 (m-1))
  letI : MulAction Real (X 2 (m-1)) := targetModule.toDistribMulAction.toMulAction
  intro hGeom B block hBlock hCore a x hx K₀ hK₀ M₀ hM₀ hSupport
  have hm : 4 ≤ m := hGeom.order_admissible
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
  have hBracket (b : Core 1 m) :
      ∀ (q : P) (n : ℕ) (ds : Fin n → Tan q) (v w : Fin 1 → Tan q),
        covJet (block a.val.val b.val.val) n q (packOrderedSlots 2 n ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a.val.val t.1.length q (packOrderedSlots 1 t.1.length t.1.get v))
              (covJet b.val.val t.2.length q (packOrderedSlots 1 t.2.length t.2.get w)))).sum := by
    obtain ⟨c, _, _, hJets⟩ :=
      OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion
        S hGeom 1 1 a.val.val b.val.val a.val.property.1 b.val.property.1
    have hSpec (q : P) (n : ℕ) (ds : Fin n → Tan q) (v w : Fin 1 → Tan q) :
        covJet c n q (packOrderedSlots 2 n ds (Fin.append v w)) =
          ((orderedSplits (List.ofFn ds)).map (fun t =>
            Br q (covJet a.val.val t.1.length q (packOrderedSlots 1 t.1.length t.1.get v))
              (covJet b.val.val t.2.length q (packOrderedSlots 1 t.2.length t.2.get w)))).sum :=
      hJets q n ds v w
    have hc : c = block a.val.val b.val.val := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro α
      obtain ⟨ds, v, w, rfl⟩ := packedDirectionsSurjective 1 1 0 α
      rw [packOrderedSlots_zero, hBlock]
      simpa only [packOrderedSlots_zero, List.ofFn_zero, orderedSplits, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_nil, jetZero, add_zero] using hSpec q 0 ds v w
    subst c
    exact hSpec
  let term (b : Core 1 m) (q : P) (v w : Fin 1 → Fin 4) (t : List (Fin 4) × List (Fin 4)) :=
    fixedCFCBracketTerm d 1 1 t.1.length t.2.length basis
      (packOrderedSlots 1 t.1.length t.1.get v)
      (packOrderedSlots 1 t.2.length t.2.get w)
      (W a.val.val t.1.length q) (W b.val.val t.2.length q)
  let words (n : ℕ) (ds : Fin n → Fin 4) := orderedSplits (List.ofFn ds)
  have hDirectional (b : Core 1 m) (q : P) (n : ℕ) (ds : Fin n → Fin 4) (v w : Fin 1 → Fin 4) :
      selectCFCSlot d 2 n (packOrderedSlots 2 n ds (Fin.append v w))
        (W (block a.val.val b.val.val) n q) = ((words n ds).map (term b q v w)).sum := by
    rw [readSlot, packOrderedSlots_map, mapAppendDirections (frame q) v w,
      hBracket, map_list_sum, List.map_map]
    let f (t : List (Tan q) × List (Tan q)) := CF q
      (Br q (covJet a.val.val t.1.length q (packOrderedSlots 1 t.1.length t.1.get (frame q ∘ v)))
        (covJet b.val.val t.2.length q (packOrderedSlots 1 t.2.length t.2.get (frame q ∘ w))))
    change ((orderedSplits (List.ofFn (frame q ∘ ds))).map f).sum = _
    rw [mappedOrderedSplitsSum (frame q) ds f]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rcases t with ⟨v', w'⟩
    dsimp only [f, Function.comp_apply, term]
    change _ = modelBr (selectCFCSlot d 1 v'.length _ (W a.val.val v'.length q))
      (selectCFCSlot d 1 w'.length _ (W b.val.val w'.length q))
    rw [readSlot, readSlot, hCFC]
    rw [mappedListDirections (frame q) 1 (fun j τ => covJet a.val.val j q τ) v' v,
      mappedListDirections (frame q) 1 (fun j τ => covJet b.val.val j q τ) w' w]
  have hCarrier (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) = closure (Set.range (jet p k)) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  try clear_value X
  let inCore (b : Core 1 m) : X 1 m := ⟨jet 1 m b, by
    change jet 1 m b ∈ (X 1 m : Set (ASDDomains.JetSpace μ 1 m))
    rw [hCarrier]
    exact subset_closure (Set.mem_range_self b)⟩
  have hDense : DenseRange inCore := dense_core_map (jet 1 m) (X 1 m) (hCarrier 1 m)
  letI : CompleteSpace (X 2 (m-1)) :=
    (show IsClosed (X 2 (m-1) : Set (ASDDomains.JetSpace μ 2 (m-1))) by
      rw [hCarrier]
      exact isClosed_closure).isComplete.completeSpace_coe
  have hSource : (X 1 m : Set (ASDLinearization.SourceSpace μ m)) =
      ASDLinearization.SourceSet E J S.atlas g μ S.reference D m := hCarrier 1 m
  let V : Set P := (fun q : P => q.val) ⁻¹' K₀
  let L (j : Fin m) : Type := Lp (Z 1 j.val) 2 μ
  let slot (j : Fin m) : Fin (m+1) := ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩
  have hCompactRead (j : Fin m) :
      ∃ Jc : X 1 m →L[ℝ] L j,
        ‖Jc‖ ≤ (1 : ℝ) ∧ IsCompactOperator (Jc : X 1 m → L j) ∧
          ∀ y : X 1 m, (fun q : P => Jc y q) =ᵐ[μ]
            V.indicator (fun q : P => y.val.ofLp (slot j) q) :=
    KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsReadEveryLowerNativeJetCompactly.the_original_asd_physical_compact_sets_read_every_lower_native_jet_compactly S hGeom m (X 1 m) hSource K₀ hK₀ j
  choose Jc _hJcNorm hJcCompact hJcRead using hCompactRead
  let R : X 1 m →L[ℝ] (∀ j : Fin m, L j) := ContinuousLinearMap.pi Jc
  have hRcompact (j : Fin m) :
      ∃ F : Set (L j), IsCompact F ∧ Jc j '' Metric.closedBall 0 2 ⊆ F :=
    (hJcCompact j).image_closedBall_subset_compact 2
  choose F hF hFImage using hRcompact
  have hTotal : TotallyBounded ((R ∘ inCore) '' {b : Core 1 m | ‖inCore b‖ ≤ 2}) := by
    apply (isCompact_univ_pi hF).totallyBounded.subset
    rintro _ ⟨b, hb, rfl⟩
    intro j _
    exact hFImage j ⟨inCore b, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb, rfl⟩
  have hJcore (b : Core 1 m) (j : Fin m) :
      (fun q : P => Jc j (inCore b) q) =ᵐ[μ] V.indicator (W b.val.val j.val) := by
    refine (hJcRead j (inCore b)).trans ?_
    have h : (fun q : P => ((inCore b).val.ofLp (slot j)) q) =ᵐ[μ] W b.val.val j.val :=
      (b.val.property.2 (slot j)).coeFn_toLp
    filter_upwards [h] with q hq
    by_cases hmem : q ∈ V
    · simpa only [Set.indicator_of_mem hmem] using hq
    · simp only [Set.indicator_of_notMem hmem]
  let major (y : X 1 m) (q : P) : ℝ := ∑ j, ‖Jc j y q‖
  have hMajor (y : X 1 m) (q : P) : 0 ≤ major y q := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let normRow (y : X 1 m) (j : Fin m) : Lp ℝ 2 μ :=
    ((Lp.memLp (Jc j y)).norm).toLp _
  let majorLp (y : X 1 m) : Lp ℝ 2 μ := ∑ j, normRow y j
  have hMajorRead (y : X 1 m) : (fun q : P => majorLp y q) =ᵐ[μ] major y := by
    have hNorm (j : Fin m) : (fun q : P => normRow y j q) =ᵐ[μ] fun q => ‖Jc j y q‖ :=
      ((Lp.memLp (Jc j y)).norm).coeFn_toLp
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (normRow y), ae_all_iff.mpr hNorm] with q hs hN
    rw [Finset.sum_apply] at hs
    exact hs.trans (Finset.sum_congr rfl (fun j _ => hN j))
  have hMajorBound (y : X 1 m) : ‖majorLp y‖ ≤ (m : ℝ) * ‖R y‖ := by
    have hNorm (j : Fin m) : ‖normRow y j‖ = ‖Jc j y‖ := by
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
  let rowBound (n : ℕ) := (Fintype.card (Idx 2 n) : ℝ) * (count n * bracketBound)
  have hRowBound (n : ℕ) : 0 ≤ rowBound n :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCount n) hBracketBound)
  let orderMajor (n : ℕ) (y : X 1 m) (q : P) : ℝ :=
    ∑ j : Fin m, if j.val ≤ n then ‖Jc j y q‖ else 0
  have hOrderNonneg (n : ℕ) (y : X 1 m) (q : P) : 0 ≤ orderMajor n y q :=
    Finset.sum_nonneg (fun j _ => by split <;> positivity)
  have hOrderLe (n : ℕ) (y : X 1 m) (q : P) : orderMajor n y q ≤ major y q :=
    Finset.sum_le_sum (fun j _ => by
      split
      · exact le_rfl
      · exact norm_nonneg _)
  have hTermZero (b : Core 1 m) (n : ℕ) (hn : n ≤ m-1) (q : P) (hq : q ∉ V)
      (ds : Fin n → Fin 4) (v w : Fin 1 → Fin 4) (t : List (Fin 4) × List (Fin 4))
      (ht : t ∈ words n ds) : term b q v w t = 0 := by
    have hOrd := orderedSplits_length ht
    rw [List.length_ofFn] at hOrd
    have ha := (hSupport t.1.length (by omega) q).2 hq
    change W a.val.val t.1.length q = 0 at ha
    change modelBr (selectCFCSlot d 1 t.1.length _ (W a.val.val t.1.length q))
      (selectCFCSlot d 1 t.2.length _ (W b.val.val t.2.length q)) = 0
    rw [ha, map_zero, map_zero]
    rfl
  have hBlockZero (b : Core 1 m) (n : ℕ) (hn : n ≤ m-1) (q : P) (hq : q ∉ V) :
      W (block a.val.val b.val.val) n q = 0 := by
    apply PiLp.ext
    intro i
    obtain ⟨ds, v, w, hα⟩ := packedDirectionsSurjective 1 1 n i.1
    have heq := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i.2) (hDirectional b q n ds v w)
    rw [selectCFCSlot_apply, ← hα] at heq
    have hz : (words n ds).map (term b q v w) = (words n ds).map (fun _ => 0) :=
      List.map_congr_left (fun t ht => hTermZero b n hn q hq ds v w t ht)
    rw [heq, hz]
    simp
  have hPointwise (b : Core 1 m) (n : ℕ) (hn : n ≤ m-1) (q : P)
      (hMask : ∀ j : Fin m, Jc j (inCore b) q = V.indicator (W b.val.val j.val) q) :
      ‖W (block a.val.val b.val.val) n q‖ ≤ rowBound n * orderMajor n (inCore b) q := by
    let T := orderMajor n (inCore b) q
    have hT : 0 ≤ T := hOrderNonneg _ _ _
    by_cases hmem : q ∈ V
    swap
    · rw [hBlockZero b n hn q hmem, norm_zero]
      exact mul_nonneg (hRowBound n) hT
    have hTerm (ds : Fin n → Fin 4) (v w : Fin 1 → Fin 4)
        (t : List (Fin 4) × List (Fin 4)) (ht : t ∈ words n ds) :
        ‖term b q v w t‖ ≤ bracketBound * T := by
      have hOrd := orderedSplits_length ht
      rw [List.length_ofFn] at hOrd
      have hLeft : t.1.length ≤ m-1 := by omega
      let j : Fin m := ⟨t.2.length, by omega⟩
      let α := packOrderedSlots 1 t.1.length t.1.get v
      let β := packOrderedSlots 1 t.2.length t.2.get w
      have hCoeff : ‖selectCFCSlot d 1 t.1.length α (W a.val.val t.1.length q)‖ ≤ (d : ℝ) * M₀ :=
        (hSelect _ _ _ _).trans (mul_le_mul_of_nonneg_left ((hSupport t.1.length hLeft q).1)
          (Nat.cast_nonneg _))
      change ‖modelBr (selectCFCSlot d 1 t.1.length α (W a.val.val t.1.length q))
        (selectCFCSlot d 1 t.2.length β (W b.val.val t.2.length q))‖ ≤ _
      have hread : Jc j (inCore b) q = W b.val.val t.2.length q := by
        simpa only [Set.indicator_of_mem hmem] using hMask j
      have hjn : j.val ≤ n := by dsimp only [j]; omega
      have hSlot : ‖Jc j (inCore b) q‖ ≤ T := by
        have h := Finset.single_le_sum
          (f := fun l : Fin m => if l.val ≤ n then ‖Jc l (inCore b) q‖ else 0)
          (fun l _ => by split <;> positivity) (Finset.mem_univ j)
        simpa only [ite_eq_left hjn] using h
      have hb : ‖selectCFCSlot d 1 t.2.length β (W b.val.val t.2.length q)‖ ≤ (d : ℝ) * T :=
        (hSelect _ _ _ _).trans (mul_le_mul_of_nonneg_left
           ((le_of_eq (congrArg norm hread.symm)).trans hSlot) (Nat.cast_nonneg _))
      calc
        _ ≤ ‖modelBr‖ * ‖selectCFCSlot d 1 t.1.length α (W a.val.val t.1.length q)‖ *
               ‖selectCFCSlot d 1 t.2.length β (W b.val.val t.2.length q)‖ :=
          modelBr.le_opNorm₂ _ _
        _ ≤ (‖modelBr‖ * ((d : ℝ) * M₀)) * ((d : ℝ) * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCoeff modelBr.opNorm_nonneg) hb (norm_nonneg _)
            (mul_nonneg modelBr.opNorm_nonneg (mul_nonneg (Nat.cast_nonneg _) hM₀))
        _ = _ := by dsimp only [bracketBound]; ring
    have hCoordinate (i : Idx 2 n) :
        ‖W (block a.val.val b.val.val) n q i‖ ≤ (count n * bracketBound) * T := by
      obtain ⟨ds, v, w, hα⟩ := packedDirectionsSurjective 1 1 n i.1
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
      _ ≤ ∑ _ : Idx 2 n, (count n * bracketBound) * T :=
        Finset.sum_le_sum (fun i _ => hCoordinate i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rowBound, mul_assoc, T]
  let C : ℝ := (∑ i : Fin (m-1+1), rowBound i.val) * (m : ℝ)
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg (fun i _ => hRowBound i.val)) (Nat.cast_nonneg _)
  let OutSlot (i : Fin (m-1+1)) : Type := Lp (Z 2 i.val) 2 μ
  have hCoreBound (b : Core 1 m) : ‖B x (inCore b)‖ ≤ C * ‖R (inCore b)‖ := by
    obtain ⟨c, hc, hTensor⟩ := hCore a b x (inCore b) hx rfl
    let outJet : PiLp 2 OutSlot := (B x (inCore b)).val
    have hEach (i : Fin (m-1+1)) : ‖outJet i‖ ≤ rowBound i.val * ‖majorLp (inCore b)‖ := by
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
    have hFinite : ‖outJet‖ ≤ (∑ i : Fin (m-1+1), rowBound i.val) * ‖majorLp (inCore b)‖ :=
      l2Norm_le_mul_of_coordinateNorm outJet (fun i => rowBound i.val) ‖majorLp (inCore b)‖ hEach
    change ‖outJet‖ ≤ _
    refine hFinite.trans ?_
    change _ ≤ (∑ i : Fin (m-1+1), rowBound i.val) * (m : ℝ) * ‖R (inCore b)‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hMajorBound _) (Finset.sum_nonneg (fun i _ => hRowBound i.val))
  exact compactOfDenseNormBound inCore hDense (B x) R C hC hTotal hCoreBound

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientActsCompactlyOnTheActualHighJets
