import KnotHolonomy.ProofExecution20261113.OriginalASDThreeNativeJetsHaveTheirActualBoundedCubicProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors
import KnotHolonomy.ProofExecution20261113.OriginalASDActualMetricTraceCommutesWithHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDFixedCFCBracketContractionsActOnTheActualNativeSlots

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn

universe u

set_option backward.isDefEq.respectTransparency false

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1501:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a96afbc24fb6_B1501_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

open KnotHolonomy.Dots.Development.GaugeGeometry
open private core_add jetMap_add smooth_add weightedJet_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  splits leftDirections rightDirections list_splits list_get_eval pack pack_cons pack_zero rank_normal parts
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private nestedJetAt_same
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets

private theorem split_rank {n : ℕ} (s : OrderedSplit n) : (OrderedSplit.left s) + (OrderedSplit.right s) = n := by
  simpa using Fintype.card_congr (OrderedSplit.order s)

private abbrev DirectionWord (n : ℕ) := Fin n → Fin 4

private def noDirections {V : Type*} : Fin 0 → V := Fin.elim0

private def scalarWord {V : Type*} {j : ℕ} (d : Fin j → V) :
    Fin (CovariantSobolev.tensorRank 0 j) → V := pack 0 j d noDirections

private def directionMap {V W : Type*} (f : V → W) {n : ℕ} (d : Fin n → V) :
    Fin n → W := fun i => f (d i)

private def derivativeDirections {V : Type*} (p j : ℕ)
    (x : Fin (CovariantSobolev.tensorRank p j) → V) : Fin j → V :=
  fun i => x (Fin.cast (rank_normal p j).symm (i.castAdd p))

private def originalDirections {V : Type*} (p j : ℕ)
    (x : Fin (CovariantSobolev.tensorRank p j) → V) : Fin p → V :=
  fun i => x (Fin.cast (rank_normal p j).symm (i.natAdd j))

private theorem pack_eta {V : Type*} (p j : ℕ)
    (x : Fin (CovariantSobolev.tensorRank p j) → V) :
    pack p j (derivativeDirections p j x) (originalDirections p j x) = x := by
  funext i
  let k := Fin.cast (rank_normal p j) i
  change Fin.append (derivativeDirections p j x) (originalDirections p j x) k = x i
  have hi : Fin.cast (rank_normal p j).symm k = i := Fin.ext rfl
  rw [← hi]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · simp only [Fin.append_left, derivativeDirections]
  · simp only [Fin.append_right, originalDirections]

private theorem pack_directionMap {V W : Type*} (f : V → W)
    (p j : ℕ) (d : Fin j → V) (v : Fin p → V) :
    directionMap f (pack p j d v) = pack p j (directionMap f d) (directionMap f v) := by
  funext i
  change f (Fin.append d v (Fin.cast (rank_normal p j) i)) =
    Fin.append (directionMap f d) (directionMap f v) (Fin.cast (rank_normal p j) i)
  refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (rank_normal p j) i)
  · simp [directionMap]
  · simp [directionMap]

private theorem rank_nested (p j m : ℕ) :
    CovariantSobolev.tensorRank (CovariantSobolev.tensorRank p j) m =
      CovariantSobolev.tensorRank p (j+m) := by
  calc
    _ = m + CovariantSobolev.tensorRank p j := rank_normal _ _
    _ = (j+m)+p := by
      have h := rank_normal p j
      change CovariantSobolev.tensorRank p j = j+p at h
      omega
    _ = _ := (rank_normal p (j+m)).symm

private def firstDirections {V : Type*} (p j : ℕ) (d : Fin j → V) (v : Fin (p+1) → V) :
    Fin (CovariantSobolev.tensorRank p (1+j)) → V :=
  fun l => pack (p+1) j d v (Fin.cast (rank_nested p 1 j).symm l)

private theorem first_directionMap {V W : Type*} (f : V → W) (p j : ℕ)
    (d : Fin j → V) (v : Fin (p+1) → V) :
    directionMap f (firstDirections p j d v) = firstDirections p j (directionMap f d) (directionMap f v) := by
  funext l
  exact congrFun (pack_directionMap f (p+1) j d v) (Fin.cast (rank_nested p 1 j).symm l)

private theorem trace_indices {V : Type*} {j : ℕ} (d : Fin j → V) (v : V)
    (l : Fin (CovariantSobolev.tensorRank 2 j))
    (h : CovariantSobolev.tensorRank 2 j = CovariantSobolev.tensorRank 0 j + 2) :
    Fin.append (scalarWord d) (fun _ : Fin 2 => v) (Fin.cast h l) =
      pack 2 j d (fun _ => v) l := by
  let x := Fin.cast (rank_normal 2 j) l
  have hn : j+2 = CovariantSobolev.tensorRank 0 j + 2 := by
      have hz := rank_normal 0 j
      change CovariantSobolev.tensorRank 0 j = j + 0 at hz
      omega
  have hex : Fin.cast h l = Fin.cast hn x := Fin.ext rfl
  rw [hex]
  change Fin.append (scalarWord d) (fun _ : Fin 2 => v) _ =
    Fin.append d (fun _ : Fin 2 => v) x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · rw [Fin.append_left]
    have hi : Fin.cast hn (i.castAdd 2) = (Fin.cast (rank_normal 0 j).symm (i.castAdd 0)).castAdd 2 :=
      Fin.ext rfl
    rw [hi, Fin.append_left]
    change Fin.append d noDirections _ = _
    rw [show Fin.cast (rank_normal 0 j) (Fin.cast (rank_normal 0 j).symm (i.castAdd 0)) =
      i.castAdd 0 from Fin.ext rfl, Fin.append_left]
  · rw [Fin.append_right]
    have hi : Fin.cast hn (i.natAdd j) = i.natAdd (CovariantSobolev.tensorRank 0 j) := by
      have hz := rank_normal 0 j
      change CovariantSobolev.tensorRank 0 j = j + 0 at hz
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hi, Fin.append_right]

private theorem list_sum_neg {A F : Type*} [AddCommGroup F] (xs : List A) (f : A → F) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

private theorem list_split_sum {V W : Type*} [AddMonoid W] {j : ℕ}
    (d : Fin j → V) (F : ∀ n m : ℕ, (Fin n → V) → (Fin m → V) → W) :
    (((parts
        (List.ofFn d)).map (fun ab => F ab.1.length ab.2.length ab.1.get ab.2.get))).sum =
      ((splits j).map fun s => F (OrderedSplit.left s) (OrderedSplit.right s) (leftDirections s d) (rightDirections s d)).sum := by
  rw [← list_splits j d, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  have ofFn_eval (n m : ℕ) (a : Fin n → V) (b : Fin m → V) :
      F (List.ofFn a).length (List.ofFn b).length (List.ofFn a).get (List.ofFn b).get =
        F n m a b := by
    have hn : (List.ofFn a).length = n := List.length_ofFn
    have hm : (List.ofFn b).length = m := List.length_ofFn
    let applyLists (n m : ℕ) (a : Fin n → V) (b : Fin m → V) (l r : List V)
        (hn : l.length = n) (hm : r.length = m)
        (ha : ∀ i : Fin l.length, l.get i = a (Fin.cast hn i))
        (hb : ∀ i : Fin r.length, r.get i = b (Fin.cast hm i)) :
        F l.length r.length l.get r.get = F n m a b := by
      subst n
      subst m
      have heqa : l.get = a := funext (fun i => ha i)
      have heqb : r.get = b := funext (fun i => hb i)
      rw [heqa, heqb]
    exact applyLists n m a b _ _ hn hm (by intro i; rw [List.get_ofFn])
      (by intro i; rw [List.get_ofFn])
  exact ofFn_eval _ _ (leftDirections s d) (rightDirections s d)

section BoundedAlgebra

variable {X Y U V W : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup U] [NormedSpace ℝ U] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

private def post₂ (L : V →L[ℝ] W) (B : X →L[ℝ] U →L[ℝ] V) :
    X →L[ℝ] U →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ U V W L).comp B

@[simp] private theorem post₂_apply (L : V →L[ℝ] W) (B : X →L[ℝ] U →L[ℝ] V) (x : X) (u : U) :
    post₂ L B x u = L (B x u) := rfl

private def restrict₂ (S : Submodule ℝ V) (B : X →L[ℝ] U →L[ℝ] V)
    (h : ∀ x u, B x u ∈ S) : X →L[ℝ] U →L[ℝ] S :=
  LinearMap.mkContinuous {
    toFun := fun x => (B x).codRestrict S (h x)
    map_add' := by
      intro x y
      ext u
      simp
    map_smul' := by
      intro c x
      ext u
      simp } ‖B‖ (fun x => by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖B x u‖ ≤ ‖B‖ * ‖x‖ * ‖u‖
    exact B.le_opNorm₂ x u)

private theorem range₂ (S : Submodule ℝ V) (hS : IsClosed (S : Set V))
    (B : X →L[ℝ] U →L[ℝ] V) {A : Type*} {D : Type*}
    (f : A → X) (g : D → U) (hf : DenseRange f) (hg : DenseRange g)
    (h : ∀ a d, B (f a) (g d) ∈ S) : ∀ x u, B x u ∈ S := by
  intro x u
  have hfirst (a : A) : B (f a) u ∈ S :=
    (hS.preimage (B (f a)).continuous).closure_subset_iff.mpr (by
      rintro _ ⟨d, rfl⟩
      exact h a d) (hg u)
  exact (hS.preimage (((ContinuousLinearMap.apply ℝ V u).comp B)).continuous).closure_subset_iff.mpr (by
    rintro _ ⟨a, rfl⟩
    exact hfirst a) (hf x)

end BoundedAlgebra

run_cmd recordBoundary "FINITE_ORDERED_SPLITS_AND_CLOSED_MULTILINEAR_ASSEMBLY"

section MeasuredAssembly

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

private structure BoundedCoefficient (P : Type*) [MeasurableSpace P] where
  fn : P → ℝ
  measurable : Measurable fn
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖fn q‖ ≤ C

private def BoundedCoefficient.mul (f g : BoundedCoefficient P) : BoundedCoefficient P where
  fn q := f.fn q * g.fn q
  measurable := f.measurable.mul g.measurable
  bounded := by
    obtain ⟨C, hC, hCf⟩ := f.bounded
    obtain ⟨D, hD, hDg⟩ := g.bounded
    exact ⟨C * D, mul_nonneg hC hD, fun q =>
      (norm_mul _ _).le.trans (mul_le_mul (hCf q) (hDg q) (norm_nonneg _) hC)⟩

private def insertLpSlot {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (i : α) : F i →L[ℝ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℝ F).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.single ℝ F i))

private theorem insertLpSlot_same {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (i : α) (x : F i) : (insertLpSlot i x).ofLp i = x := by
  simp [insertLpSlot]

private theorem insertLpSlot_other {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {i j : α} (h : i ≠ j) (x : F i) : (insertLpSlot i x).ofLp j = 0 := by
  simp [insertLpSlot, Ne.symm h]

private def mask {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α :=
  (insertLpSlot i).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : α => ℝ) i)

private theorem mask_same {α : Type*} [Fintype α] [DecidableEq α] (i : α)
    (x : EuclideanSpace ℝ α) : mask i x i = x i := by
  exact insertLpSlot_same (F := fun _ : α => ℝ) i (x i)

private theorem mask_other {α : Type*} [Fintype α] [DecidableEq α] {i j : α}
    (h : i ≠ j) (x : EuclideanSpace ℝ α) : mask i x j = 0 :=
  insertLpSlot_other (F := fun _ : α => ℝ) h (x i)

private theorem assembled_read {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → Lp (EuclideanSpace ℝ α) 2 μ) (f : P → EuclideanSpace ℝ α)
    (hx : ∀ i, (fun q => x i q i) =ᵐ[μ] (fun q => f q i)) :
    (fun q => (∑ i, (mask i).compLpL 2 μ (x i)) q) =ᵐ[μ] f := by
  have hm (i : α) : (fun q => ((mask i).compLpL 2 μ (x i)) q) =ᵐ[μ]
      (fun q => mask i (x i q)) := (mask i).coeFn_compLpL (x i)
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : α => (mask i).compLpL 2 μ (x i)), ae_all_iff.mpr hm, ae_all_iff.mpr hx]
    with q hsum hmask hval
  apply PiLp.ext
  intro i
  rw [hsum]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : α => ℝ) i)
      ((∑ j, ((mask j).compLpL 2 μ (x j) : P → EuclideanSpace ℝ α)) q) = _
  rw [Finset.sum_apply]
  rw [map_sum]
  simp only [hmask]
  rw [Finset.sum_eq_single i]
  · change mask i (x i q) i = _
    rw [mask_same]
    exact hval i
  · intro j _ hji
    exact mask_other hji (x j q)
  · simp

private theorem lp_read_list_sum {A F : Type*} [NormedAddCommGroup F]
    (xs : List A) (M : A → Lp F 2 μ) (f : A → P → F)
    (h : ∀ a ∈ xs, (fun q => M a q) =ᵐ[μ] f a) :
    (fun q => (xs.map M).sum q) =ᵐ[μ] (fun q => (xs.map fun a => f a q).sum) := by
  induction xs with
  | nil => exact Lp.coeFn_zero F 2 μ
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (M a) (xs.map M).sum,
      h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))] with q h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· + ·) h₂ h₃)

end MeasuredAssembly

run_cmd recordBoundary "FINITE_MEASURED_COORDINATE_INSERTION_AND_POSTCOMPOSITION"

private structure PairAtom (P : Type*) [MeasurableSpace P] (s n : ℕ) where
  a : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 1 j)
  u : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 0 j)
  order : a.1 ≤ s
  localOrder : a.1 ≤ n+1
  coefficient : BoundedCoefficient P

private structure TripleAtom (P : Type*) [MeasurableSpace P] (s n : ℕ) where
  a : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 1 j)
  b : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 1 j)
  u : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 0 j)
  order : a.1 + b.1 + 1 ≤ s
  localOrder : a.1 + b.1 ≤ n
  coefficient : BoundedCoefficient P

private theorem list_sum_flatMap {A B F : Type*} [AddMonoid F] (xs : List A)
    (l : A → List B) (f : B → F) :
    ((xs.flatMap l).map f).sum = (xs.map (fun a => ((l a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_finRange {F : Type*} [AddCommMonoid F] (n : ℕ) (f : Fin n → F) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  simp only [← List.ofFn_id, List.map_ofFn, List.sum_ofFn, Function.comp_id]


private theorem append_nil {V : Type*} {p : ℕ} (x : Fin p → V) :
    Fin.append x noDirections = x := by
  funext i
  have hi : i = i.castAdd 0 := Fin.ext rfl
  conv_lhs => rw [hi]
  rw [Fin.append_left]

private theorem append_const {V : Type*} {p r : ℕ} (x : V) :
    Fin.append (fun _ : Fin p => x) (fun _ : Fin r => x) = fun _ => x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

private theorem append_pair {V : Type*} (x y : V) : Fin.append ![x] ![y] = ![x,y] := by
  funext i
  fin_cases i <;> rfl


private theorem left_list {A F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F) (as : List A) (x : A → F) (y : F) :
    B (as.map x).sum y = (as.map fun a => B (x a) y).sum := by
  exact (map_list_sum (B.flip y) (as.map x)).trans (by rw [List.map_map]; rfl)

private theorem bilinear_lists {A C F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F) (as : List A) (cs : List C) (x : A → F) (y : C → F) :
    B (as.map x).sum (cs.map y).sum =
      (as.map (fun a => (cs.map fun c => B (x a) (y c)).sum)).sum := by
  let L := (ContinuousLinearMap.apply ℝ F (cs.map y).sum).comp B
  have hl := map_list_sum L (as.map x)
  change B (as.map x).sum (cs.map y).sum = _ at hl
  rw [hl, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact (map_list_sum (B (x a)) (cs.map y)).trans (by rw [List.map_map]; rfl)

private theorem fixed_nested_lists {A C F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F) (as : List A) (cs : List C)
    (x : A → F) (y : C → F) (z : F) :
    B (as.map x).sum (B (cs.map y).sum z) =
      (as.map (fun a => (cs.map (fun c => B (x a) (B (y c) z))).sum)).sum := by
  rw [left_list B cs y z, bilinear_lists B as cs x]

private theorem list_smul_map {A F : Type*} [AddCommMonoid F] [Module ℝ F]
    (r : ℝ) (xs : List A) (f : A → F) :
    r • (xs.map f).sum = (xs.map (fun a => r • f a)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]


private theorem lp_read_list_coord {P A I : Type*} [MeasurableSpace P] {μ : Measure P}
    [Fintype I] (xs : List A) (M : A → Lp (EuclideanSpace ℝ I) 2 μ)
    (i : I) (f : A → P → ℝ) (h : ∀ a ∈ xs, (fun q => M a q i) =ᵐ[μ] f a) :
    (fun q => (xs.map M).sum q i) =ᵐ[μ] (fun q => (xs.map fun a => f a q).sum) := by
  induction xs with
  | nil =>
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ I) 2 μ] with q hzero
    change (0 : Lp (EuclideanSpace ℝ I) 2 μ) q i = 0
    have hz : (0 : Lp (EuclideanSpace ℝ I) 2 μ) q = (0 : EuclideanSpace ℝ I) :=
      hzero
    exact (congrArg (fun v : EuclideanSpace ℝ I => v i) hz).trans (PiLp.zero_apply _ i)
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (M a) (xs.map M).sum,
      h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      with q h₁ h₂ h₃
    change (M a + (xs.map M).sum) q i = _
    rw [h₁]
    simp only [Pi.add_apply, PiLp.add_apply, h₂, h₃]

private theorem dependent_slots_sum {I : Type*} [Fintype I] [DecidableEq I]
    {F : I → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (v : ∀ i, F i) (j : I) :
    (∑ i, insertLpSlot i (v i) : PiLp 2 F).ofLp j = v j := by
  change (PiLp.proj (𝕜 := ℝ) 2 F j) (∑ i, insertLpSlot i (v i)) = v j
  rw [map_sum, Finset.sum_eq_single j]
  · exact insertLpSlot_same j (v j)
  · intro i _ h
    exact insertLpSlot_other h (v i)
  · simp


private theorem eval_negative_list_sum {A I : Type*} [Fintype I]
    (xs : List A) (f : A → EuclideanSpace ℝ I) (i : I) :
    (-(xs.map f).sum : EuclideanSpace ℝ I) i = -(xs.map fun a => f a i).sum := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : I => ℝ) i
  change L (-(xs.map f).sum) = _
  rw [map_neg, map_list_sum, List.map_map]
  rfl

open private holder_four_four same_read_bound from KnotHolonomy.ProofExecution20261113.OriginalASDThreeNativeJetsHaveTheirActualBoundedCubicProduct
open private single_const append_single_empty cons_single cons_empty update_single from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors

open scoped NNReal

private theorem fixed_L2_product
    {P F G V : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : F →L[ℝ] G →L[ℝ] V)
    (v : P → G) (hv : MemLp v ∞ μ) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp V 2 μ,
      ∀ f, (fun q => R f q) =ᵐ[μ] fun q => B (f q) (v q) := by
  let D := (eLpNorm v (∞ : ℝ≥0∞) μ).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hSup : ∀ᵐ q ∂μ, ‖v q‖ ≤ D := by
    have hTop : eLpNormEssSup v μ ≠ (∞ : ℝ≥0∞) := by
      simpa only [eLpNorm_exponent_top hv.aestronglyMeasurable] using hv.eLpNorm_ne_top
    filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := μ)] with q hq
    rw [← toReal_enorm, show D = (eLpNorm v (∞ : ℝ≥0∞) μ).toReal from rfl,
      eLpNorm_exponent_top hv.aestronglyMeasurable]
    exact (ENNReal.toReal_le_toReal enorm_ne_top hTop).2 hq
  have hM : 0 ≤ ‖B.flip‖ * D :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg B.flip) hD
  obtain ⟨R, _, hR⟩ := bounded_real_operator_L2_multiplier_ae μ
    (fun q => B.flip (v q)) (B.flip.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (‖B.flip‖ * D) hM (by
      filter_upwards [hSup] with q hq
      exact ((B.flip).le_opNorm (v q)).trans
        (mul_le_mul_of_nonneg_left hq (ContinuousLinearMap.opNorm_nonneg B.flip)))
  exact ⟨R, hR⟩

private theorem fixed_L4_L4_product
    {P X Y F G H V : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : X →L[ℝ] Lp F 2 μ) (R : Y →L[ℝ] Lp G 2 μ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hL : ∀ x, eLpNorm (L x) 4 μ ≤ ENNReal.ofReal (A*‖x‖))
    (hR : ∀ y, eLpNorm (R y) 4 μ ≤ ENNReal.ofReal (C*‖y‖))
    (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] V) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ a b u, ‖B a b u‖ ≤ M * ‖a‖ * ‖b‖ * ‖u‖)
    (v : P → H) (hv : MemLp v ∞ μ) :
    ∃ Q : X →L[ℝ] Y →L[ℝ] Lp V 2 μ,
      ∀ x y, (fun q => Q x y q) =ᵐ[μ] fun q => B (L x q) (R y q) (v q) := by
  let : ENNReal.HolderTriple 4 4 2 := holder_four_four
  let B' : F →L[ℝ] G →L[ℝ] H →L[ℝ] V := B
  let m : ℝ≥0 := ⟨M,hM⟩
  let mid (x : X) (y : Y) (q : P) := B' (L x q) (R y q)
  let E (x : X) (y : Y) : ℝ≥0∞ :=
    (m : ℝ≥0∞) * ENNReal.ofReal (A*‖x‖) * ENNReal.ofReal (C*‖y‖)
  have hE (x : X) (y : Y) : E x y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hBound (x : X) (y : Y) : eLpNorm (mid x y) 2 μ ≤ E x y := by
    have h :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
        (fun a b => B' a b) m B'.continuous₂ (Lp.aestronglyMeasurable (L x))
        (Lp.aestronglyMeasurable (R y)) (ae_of_all _ fun q =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hB (L x q) (R y q)))
    exact h.trans (mul_le_mul' (mul_le_mul_right (hL x) _) (hR y))
  have hMem (x : X) (y : Y) : MemLp (mid x y) 2 μ :=
    (hBound x y).trans_lt (lt_top_iff_ne_top.mpr (hE x y))
  let val (x : X) (y : Y) := (hMem x y).toLp (mid x y)
  have hRead (x : X) (y : Y) : (fun q => val x y q) =ᵐ[μ] mid x y :=
    (hMem x y).coeFn_toLp
  have hNorm (x : X) (y : Y) : ‖val x y‖ ≤ (M*A*C)*‖x‖*‖y‖ := by
    change ‖(hMem x y).toLp (mid x y)‖ ≤ _
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono (hE x y) (hBound x y)).trans_eq ?_
    simp only [E, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (mul_nonneg hA (norm_nonneg x)),
      ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg y))]
    change M * (A*‖x‖) * (C*‖y‖) = _
    ring
  let bilinear : X →ₗ[ℝ] Y →ₗ[ℝ] Lp (H →L[ℝ] V) 2 μ := LinearMap.mk₂ ℝ val
    (by
      intro x x' y
      apply Lp.ext
      filter_upwards [hRead (x+x') y,hRead x y,hRead x' y,
        Lp.coeFn_add (val x y) (val x' y), Lp.coeFn_add (L x) (L x')] with q h₁ h₂ h₃ h₄ h₅
      change val (x+x') y q = (val x y + val x' y) q
      rw [h₁,h₄]
      simp only [Pi.add_apply,h₂,h₃,mid,map_add,h₅,add_apply])
    (by
      intro t x y
      apply Lp.ext
      filter_upwards [hRead (t • x) y,hRead x y,Lp.coeFn_smul t (val x y),
        Lp.coeFn_smul t (L x)] with q h₁ h₂ h₃ h₄
      change val (t • x) y q = (t • val x y) q
      rw [h₁,h₃]
      simp only [Pi.smul_apply,h₂,mid,map_smul,h₄,smul_apply])
    (by
      intro x y y'
      apply Lp.ext
      filter_upwards [hRead x (y+y'),hRead x y,hRead x y',
        Lp.coeFn_add (val x y) (val x y'), Lp.coeFn_add (R y) (R y')] with q h₁ h₂ h₃ h₄ h₅
      change val x (y+y') q = (val x y + val x y') q
      rw [h₁,h₄]
      simp only [Pi.add_apply,h₂,h₃,mid,map_add,h₅])
    (by
      intro t x y
      apply Lp.ext
      filter_upwards [hRead x (t • y),hRead x y,Lp.coeFn_smul t (val x y),
        Lp.coeFn_smul t (R y)] with q h₁ h₂ h₃ h₄
      change val x (t • y) q = (t • val x y) q
      rw [h₁,h₃]
      simp only [Pi.smul_apply,h₂,mid,map_smul,h₄])
  let Q := bilinear.mkContinuous₂ (M*A*C) hNorm
  obtain ⟨U,hU⟩ := fixed_L2_product μ (ContinuousLinearMap.apply ℝ V).flip v hv
  refine ⟨post₂ U Q, ?_⟩
  intro x y
  filter_upwards [hU (val x y), hRead x y] with q hq hr
  change U (val x y) q = _
  rw [hq,hr]
  rfl

run_cmd recordBoundary "FIXED_CARTAN_LINFTY_WITH_TWO_ACTUAL_L4_INPUTS"

set_option linter.style.haveILetI false in
private theorem measured_bilinear_bound
    {X U V : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (M : X →L[ℝ] U →L[ℝ] V) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x u, ‖M x u‖ ≤ D * ‖x‖ * ‖u‖ := by
  letI : SeminormedAddCommGroup (U →L[ℝ] V) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (U →L[ℝ] V) := ContinuousLinearMap.toNormedSpace
  exact ⟨‖M‖, ContinuousLinearMap.opNorm_nonneg M, M.le_opNorm₂⟩

set_option maxHeartbeats 34000000 in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_literal_bounded_cartan_argument_gives_the_higher_native_connection_difference_column :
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
    let Jets := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let jet := fun (p k : ℕ) (a : Core p k) =>
      ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let ad := ASDAdjoint.AdjointModel;
    let b := ASDDomains.coefficientBasis;
    let coeff := fun (p : ℕ) (a : Tensor p) (j : ℕ) =>
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a j;
    let s := S.order;
    ∀ (hs : 4 ≤ s),
    let h := s-1;
    let weighted := fun (a : Tensor 1) (q : P) => S.weight q • a q;
    let deltaCartan := fun (cR : Tensor 0) (a : Tensor 1)
        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref (weighted a))) (q : P) =>
      (S.weight q)⁻¹ •
        (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (weighted a)) DA cR q -
          scalarNativeDeltaCore E J g Aref Dref cR q);
    ∀ (cR : Tensor 0), CovariantSobolev.SmoothTensor ad cR →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
      (∀ j : ℕ, MemLp (coeff 0 cR j) ∞ μ) →
      ∀ (q₀ : P) (XA : Submodule ℝ (Jets 1 s)) (Y : Submodule ℝ (Jets 0 h)),
        (XA : Set (Jets 1 s)) = Native 1 s → (Y : Set (Jets 0 h)) = Native 0 h →
        ∃ (C : ℝ) (P₁ : XA →L[ℝ] Y) (P₂ : XA →L[ℝ] XA →L[ℝ] Y),
          0 < C ∧
          (∀ a b : XA, ‖P₁ a‖ ≤ C * ‖a‖ ∧ ‖P₂ a b‖ ≤ C * ‖a‖ * ‖b‖) ∧
          (∀ (ac : Core 1 s) (a : XA), a.val = jet 1 s ac →
            ∀ DA : ASDAdjoint.NativeAdjointConnection E J
                (ASDAdjoint.addToConnection E Aref (weighted ac.val.val)),
              ∃ f : Core 0 h,
                f.val.val = deltaCartan cR ac.val.val DA ∧
                (P₁ a + P₂ a a).val = jet 0 h f) ∧
          ∀ (eModel : ASDAdjoint.ModelIdentification) (a : XA) (aNorm : Tensor 1),
            CovariantSobolev.SmoothTensor ad aNorm →
            (∀ i : Fin 2, let slot : Fin (s+1) := ⟨i.val,by omega⟩;
              (fun q : P => a.val.ofLp slot q) =ᵐ[μ] coeff 1 aNorm i.val) →
            ∀ DA : ASDAdjoint.NativeAdjointConnection E J
                (ASDAdjoint.addToConnection E Aref (weighted aNorm)),
              (fun q : P => (P₁ a + P₂ a a).val.ofLp 0 q) =ᵐ[μ] coeff 0 (deltaCartan cR aNorm DA) 0 := by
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
  letI : BorelSpace P := ⟨rfl⟩
  intro Tan TanMap hGeom hFrame reducible hWeight region hRegionOpen hRegion
  intro E J g Aref Dref μ Tensor Jets Native Core jet ad b coeff s hs h weighted deltaCartan
  intro cR hcR hcROrb hcInf _q₀ XA Y hXA hY
  run_tac liftM (recordBoundary "PUBLIC_TYPE_AND_NATIVE_BINDERS")
  let r := ASDDomains.coefficientDimension
  let basis := b
  let Z (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p j
  let I (p j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) p j
  let weight := S.weight
  let wts (p : ℕ) (T : Tensor p) : Tensor p := fun q => weight q • T q
  let invWeight (q : P) := (weight q)⁻¹
  let frame := CovariantSobolev.metricFrame g
  let Frame (q : P) {n : ℕ} (d : DirectionWord n) := directionMap (frame q) d
  have frame_pack (q : P) (p n : ℕ) (d : DirectionWord n) (v : DirectionWord p) :
      Frame q (pack p n d v) = pack p n (Frame q d) (Frame q v) :=
    pack_directionMap (frame q) p n d v
  have frame_first (q : P) (p n : ℕ) (d : DirectionWord n) (v : DirectionWord (p+1)) :
      Frame q (firstDirections p n d v) =
        firstDirections p n (Frame q d) (Frame q v) :=
    first_directionMap (frame q) p n d v
  have frame_scalar (q : P) {n : ℕ} (d : DirectionWord n) :
      Frame q (scalarWord d) = scalarWord (Frame q d) := by
    rw [scalarWord, frame_pack]
    exact congrArg (pack 0 n (Frame q d)) (Subsingleton.elim _ _)
  let Orb (p : ℕ) (T : Tensor p) := ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T
  let Smooth {p : ℕ} (T : Tensor p) := CovariantSobolev.SmoothTensor ad T
  let Jet {p : ℕ} (T : Tensor p) (j : ℕ) (q : P) :=
    CovariantSobolev.jetAt ad g Dref.val T j q
  let read {p : ℕ} (T : Tensor p) (j : ℕ) (q : P) :=
    CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T j q
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q basis
  let slot (p j : ℕ) (i : DirectionWord (CovariantSobolev.tensorRank p j)) :=
    originalCFCCoefficientSlot r (CovariantSobolev.tensorRank p j) i
  let Tr := originalScalarMetricTrace E g
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q)
  let B := originalModelCFCCommutator r basis
  have read_slot {p : ℕ} (T : Tensor p) (j : ℕ) (q : P)
      (i : DirectionWord (CovariantSobolev.tensorRank p j)) :
      slot p j i (read T j q) = CF q (Jet T j q (Frame q i)) := by
    apply PiLp.ext
    intro a
    simp only [slot, originalCFCCoefficientSlot, read, CovariantSobolev.weightedJet,
      one_mul]
    rfl
  have core_read (p n : ℕ) (a : Core p n) (j : Fin (n+1)) :
      (fun q => (jet p n a).ofLp j q) =ᵐ[μ] read a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  run_tac liftM (recordBoundary "SAME_CFC_JET_READ_AND_DIRECTION_WORDS")
  obtain ⟨hw, hwi, hMeasured⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hFrame reducible hWeight region hRegionOpen hRegion
  have hData : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible S.delta S.weight := hWeight
  have hRes : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) reducible S.delta S.weight := hData.1
  have hPos : ∀ q : P, 0 < weight q ∧ weight q ≤ 1 := hRes.2.1
  have hWorb : ASDDomains.OrbifoldScalar E S.atlas weight :=
    (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
      S hWeight).2
  have hIorb : ASDDomains.OrbifoldScalar E S.atlas invWeight :=
    same_full_positive_lift_supplies_the_same_inverse_weight S hData.2
  run_tac liftM (recordBoundary "SAME_FULL_AXIS_WEIGHT_WITNESSES")
  let plus {j : ℕ} (d : DirectionWord j) (q : P) :=
    invWeight q * originalRealScalarJet g weight hw j q (Frame q (scalarWord d))
  let minus {j : ℕ} (d : DirectionWord j) (q : P) :=
    weight q * originalRealScalarJet g invWeight hwi j q (Frame q (scalarWord d))
  have scalar_measured (j : ℕ) (d : DirectionWord j) :
      Measurable (plus d) ∧ Measurable (minus d) := by
    obtain ⟨C, hc, hC⟩ := hMeasured j
    exact ⟨(hC (scalarWord d)).1, (hC (scalarWord d)).2.1⟩
  have scalar_bound (j : ℕ) (d : DirectionWord j) :
      ∃ C > (0 : ℝ), ∀ q : P, ‖plus d q‖ ≤ C ∧ ‖minus d q‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := hMeasured j
    exact ⟨C, hC, (h (scalarWord d)).2.2.1⟩
  obtain ⟨hCFBr, hPairModel, hTripleModel⟩ :=
    OriginalASDFixedCFCBracketContractionsActOnTheActualNativeSlots.the_original_native_bracket_has_its_fixed_bilinear_and_nested_trilinear_slot_contractions S
  run_tac liftM (recordBoundary "SAME_WEIGHT_READS_AND_BOUNDED_NATIVE_PRODUCTS")
  let weightAtom : BoundedCoefficient P :=
    ⟨weight, hw.continuous.measurable,
      ⟨1, zero_le_one, fun q => by
        rw [Real.norm_of_nonneg (hPos q).1.le]
        exact (hPos q).2⟩⟩
  let plusAtom (j : ℕ) (d : DirectionWord j) : BoundedCoefficient P :=
    ⟨plus d, (scalar_measured j d).1, by
      obtain ⟨C, hC, hb⟩ := scalar_bound j d
      exact ⟨C,hC.le, fun q => (hb q).1⟩⟩
  let minusAtom (j : ℕ) (d : DirectionWord j) : BoundedCoefficient P :=
    ⟨minus d, (scalar_measured j d).2, by
      obtain ⟨C, hC, hb⟩ := scalar_bound j d
      exact ⟨C,hC.le, fun q => (hb q).2⟩⟩

  let proj (i : Fin (s+1)) : XA →L[ℝ] Lp (Z 1 i.val) 2 μ :=
    (PiLp.proj 2 (fun i : Fin (s+1) => Lp (Z 1 i.val) 2 μ) i).domRestrict XA
  have hFour (j : ℕ) (hj : j+1 ≤ s) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : XA,
        eLpNorm (proj ⟨j,by omega⟩ x) 4 μ ≤ ENNReal.ofReal (C*‖x‖) := by
    let i : Fin (s+1) := ⟨j,by omega⟩
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨C,hC,hFour⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom 1 j
    have hB (x : XA) : eLpNorm (proj i x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ := by
      let y : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s :=
        ⟨x.val, by
          change x.val ∈ Native 1 s
          rw [← hXA]
          exact x.property⟩
      exact hFour s hj y
    obtain ⟨W,hVal,hNorm⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
      μ (proj i) C hC hB
    exact ⟨C.toReal,ENNReal.toReal_nonneg,same_read_bound μ 4 _ W C.toReal hNorm hVal⟩
  let LZ (j : ℕ) := Lp (Z 0 j) 2 μ
  have multiplier (j : ℕ) (c : BoundedCoefficient P) :
      ∃ L : LZ j →L[ℝ] LZ j, ∀ x : LZ j,
        (fun q => L x q) =ᵐ[μ] (fun q => c.fn q • x q) := by
    obtain ⟨C, hC, hb⟩ := c.bounded
    obtain ⟨L, _, hL⟩ := bounded_real_scalar_L2_multiplier μ (F := Z 0 j) c.fn c.measurable C hC hb
    exact ⟨L,hL⟩
  choose mulL mulLAE using multiplier
  have two_term (n a u : ℕ) (hord : a ≤ s)
      (va : DirectionWord (CovariantSobolev.tensorRank 1 a))
      (vu : DirectionWord (CovariantSobolev.tensorRank 0 u)) (c : BoundedCoefficient P) :
      ∃ L : XA →L[ℝ] LZ n, ∀ (x : XA) (i : I 0 n),
        (fun q => L x q i) =ᵐ[μ]
          fun q => c.fn q * B (slot 1 a va (x.val.ofLp ⟨a,by omega⟩ q))
            (slot 0 u vu (read cR u q)) i.2 := by
    obtain ⟨b, hb⟩ := hPairModel 1 a 0 u 0 n (fun _ => va) (fun _ => vu)
    obtain ⟨L,hL⟩ := fixed_L2_product μ b (read cR u) (hcInf u)
    refine ⟨(mulL n c).comp (L.comp (proj ⟨a,by omega⟩)), ?_⟩
    intro x i
    filter_upwards [mulLAE n c (L (proj ⟨a,by omega⟩ x)), hL (proj ⟨a,by omega⟩ x)] with q hq hv
    change mulL n c (L (proj ⟨a,by omega⟩ x)) q i = _
    rw [hq, hv, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c.fn q * ·) (hb _ _ i.1 i.2)
  choose term₂ term₂_ae using two_term
  have three_term (n a b u : ℕ) (hord : a+b+1 ≤ s)
      (va : DirectionWord (CovariantSobolev.tensorRank 1 a))
      (vb : DirectionWord (CovariantSobolev.tensorRank 1 b))
      (vu : DirectionWord (CovariantSobolev.tensorRank 0 u)) (c : BoundedCoefficient P) :
      ∃ L : XA →L[ℝ] XA →L[ℝ] LZ n, ∀ (x y : XA) (i : I 0 n),
        (fun q => L x y q i) =ᵐ[μ]
          fun q => c.fn q * B (slot 1 a va (x.val.ofLp ⟨a,by omega⟩ q))
            (B (slot 1 b vb (y.val.ofLp ⟨b,by omega⟩ q))
              (slot 0 u vu (read cR u q))) i.2 := by
    obtain ⟨t, M, hM, hTN, ht⟩ := hTripleModel 1 a 1 b 0 u 0 n
      (fun _ => va) (fun _ => vb) (fun _ => vu)
    obtain ⟨A,hA,hL⟩ := hFour a (by omega)
    obtain ⟨C,hC,hR⟩ := hFour b (by omega)
    obtain ⟨L,hLval⟩ := fixed_L4_L4_product μ (proj ⟨a,by omega⟩) (proj ⟨b,by omega⟩)
      A C hA hC hL hR t M hM hTN (read cR u) (hcInf u)
    refine ⟨post₂ (mulL n c) L, ?_⟩
    intro x y i
    filter_upwards [mulLAE n c (L x y), hLval x y] with q hq hv
    rw [post₂_apply, hq, hv, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c.fn q * ·) (ht _ _ _ i.1 i.2)
  choose term₃ term₃_ae using three_term
  run_tac liftM (recordBoundary "ACTUAL_L2_LINFTY_AND_L4_L4_LINFTY_CFC_ATOMS")
  have hJetZero {p : ℕ} (T : Tensor p) (q : P) (v : Fin p → Tan q) :
      Jet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have weighted_product_0 (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (T : Tensor 0) (hT : Smooth T) (j : ℕ) (q : P)
      (d : Fin j → Tan q) (v : Fin 0 → Tan q) :
      Jet (fun x => a x • T x) j q (pack 0 j d v) =
        ((splits j).map (fun z =>
          originalRealScalarJet g a ha (OrderedSplit.left z) q
            (scalarWord (leftDirections z d)) •
          Jet T (OrderedSplit.right z) q
            (pack 0 (OrderedSplit.right z) (rightDirections z d) v))).sum := by
    let Ta := originalRealScalarTensor a
    let hTa := original_real_scalar_tensor_smooth a ha
    let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let realEval (q : P) (m : ℕ) := CovariantSobolev.jetAt ℝ g Dr Ta m q
    have realJetEq (m : ℕ) (v : Fin (CovariantSobolev.tensorRank 0 m) → Tan q) :
        realEval q m v = originalRealScalarJet g a ha m q v :=
      (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr Ta hTa
        original_real_trivial_covariant_derivative_smooth_on m q) v).symm
    obtain ⟨C, _, _, hC⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 0 Ta T hTa hT
    have append_empty (q : P) (v : Fin 0 → Tan q) :
        Fin.append (noDirections : Fin 0 → Tan q) v = v := by
      funext i
      fin_cases i <;> rfl
    have hCval : C = fun q => a q • T q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hh := hC q 0 noDirections noDirections v
      change Jet C 0 q (pack 0 0 noDirections (Fin.append noDirections v)) =
        (realEval q 0 (pack 0 0 noDirections noDirections)) • Jet T 0 q (pack 0 0 noDirections v) + 0 at hh
      simp only [add_zero, append_empty, pack_zero, hJetZero] at hh
      change C q v = (Ta q noDirections) • T q v at hh
      exact hh
    have hh := hC q j d noDirections v
    change Jet C j q (pack 0 j d (Fin.append noDirections v)) =
      ((parts (List.ofFn d)).map (fun ab =>
        (realEval q ab.1.length (pack 0 ab.1.length ab.1.get noDirections)) •
          Jet T ab.2.length q (pack 0 ab.2.length ab.2.get v))).sum at hh
    rw [hCval] at hh
    simp only [append_empty] at hh
    refine hh.trans ((list_split_sum d (fun n m da du =>
      realEval q n (scalarWord da) • Jet T m q (pack 0 m du v))).trans ?_)
    simp only [realJetEq]
  have weighted_product_1 (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (T : Tensor 1) (hT : Smooth T) (j : ℕ) (q : P)
      (d : Fin j → Tan q) (v : Fin 1 → Tan q) :
      Jet (fun x => a x • T x) j q (pack 1 j d v) =
        ((splits j).map (fun z =>
          originalRealScalarJet g a ha (OrderedSplit.left z) q
            (scalarWord (leftDirections z d)) •
          Jet T (OrderedSplit.right z) q
            (pack 1 (OrderedSplit.right z) (rightDirections z d) v))).sum := by
    let Ta := originalRealScalarTensor a
    let hTa := original_real_scalar_tensor_smooth a ha
    let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let realEval (q : P) (m : ℕ) := CovariantSobolev.jetAt ℝ g Dr Ta m q
    have realJetEq (m : ℕ) (v : Fin (CovariantSobolev.tensorRank 0 m) → Tan q) :
        realEval q m v = originalRealScalarJet g a ha m q v :=
      (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr Ta hTa
        original_real_trivial_covariant_derivative_smooth_on m q) v).symm
    obtain ⟨C, _, _, hC⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 1 Ta T hTa hT
    have append_empty (q : P) (v : Fin 1 → Tan q) :
        Fin.append (noDirections : Fin 0 → Tan q) v = v := by
      funext i
      fin_cases i <;> rfl
    have hCval : C = fun q => a q • T q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      have hh := hC q 0 noDirections noDirections v
      change Jet C 0 q (pack 1 0 noDirections (Fin.append noDirections v)) =
        (realEval q 0 (pack 0 0 noDirections noDirections)) • Jet T 0 q (pack 1 0 noDirections v) + 0 at hh
      simp only [add_zero, append_empty, pack_zero, hJetZero] at hh
      change C q v = (Ta q noDirections) • T q v at hh
      exact hh
    have hh := hC q j d noDirections v
    change Jet C j q (pack 1 j d (Fin.append noDirections v)) =
      ((parts (List.ofFn d)).map (fun ab =>
        (realEval q ab.1.length (pack 0 ab.1.length ab.1.get noDirections)) •
          Jet T ab.2.length q (pack 1 ab.2.length ab.2.get v))).sum at hh
    rw [hCval] at hh
    simp only [append_empty] at hh
    refine hh.trans ((list_split_sum d (fun n m da du =>
      realEval q n (scalarWord da) • Jet T m q (pack 1 m du v))).trans ?_)
    simp only [realJetEq]
  have bracket_product (p m : ℕ) (T : Tensor p) (U : Tensor m)
      (hT : Smooth T) (hU : Smooth U) :
      ∃ C : Tensor (p+m), Smooth C ∧ (Orb p T → Orb m U → Orb (p+m) C) ∧
        (∀ (q : P) (v : Fin p → Tan q) (w : Fin m → Tan q),
          C q (Fin.append v w) = Br q (T q v) (U q w)) ∧
        ∀ (j : ℕ) (q : P) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin m → Tan q),
          Jet C j q (pack (p+m) j d (Fin.append v w)) =
            ((splits j).map (fun z =>
              Br q (Jet T (OrderedSplit.left z) q
                (pack p (OrderedSplit.left z) (leftDirections z d) v))
                (Jet U (OrderedSplit.right z) q
                  (pack m (OrderedSplit.right z) (rightDirections z d) w)))).sum := by
    obtain ⟨C, hC, hCo, hJet⟩ :=
      OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.the_same_native_bracket_has_the_literal_ordered_covariant_Leibniz_expansion
        S hGeom p m T U hT hU
    refine ⟨C, hC, hCo, ?_, ?_⟩
    · intro q v w
      have hh := hJet q 0 noDirections v w
      change Jet C 0 q (pack (p+m) 0 noDirections (Fin.append v w)) =
        Br q (Jet T 0 q (pack p 0 noDirections v)) (Jet U 0 q (pack m 0 noDirections w)) + 0 at hh
      simpa only [add_zero, pack_zero, hJetZero] using hh
    · intro j q d v w
      exact (hJet q j d v w).trans (list_split_sum d (fun n m' da du =>
        Br q (Jet T n q (pack p n da v)) (Jet U m' q (pack m m' du w))))
  run_tac liftM (recordBoundary "ACTUAL_ORDERED_SCALAR_AND_BRACKET_LEIBNIZ")
  let Input (p : ℕ) := Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank p j)
  let splitInput (p : ℕ) (a : Input p) (z : OrderedSplit a.1) : Input p :=
    ⟨OrderedSplit.right z, pack p (OrderedSplit.right z)
      (rightDirections z (derivativeDirections p a.1 a.2)) (originalDirections p a.1 a.2)⟩
  let splitWeight (p : ℕ) (a : Input p) (z : OrderedSplit a.1) : BoundedCoefficient P :=
    plusAtom (OrderedSplit.left z) (leftDirections z (derivativeDirections p a.1 a.2))
  let Read (p : ℕ) (a : Input p) (T : Tensor p) (q : P) :=
    slot p a.1 a.2 (read T a.1 q)
  let scaleRead (p : ℕ) (a : Input p) (T : Tensor p) (q : P) :=
    ((splits a.1).map fun z =>
      (splitWeight p a z).fn q • Read p (splitInput p a z) T q).sum
  have hScaleRead (p : ℕ)
      (prod : ∀ (T : Tensor p), Smooth T → ∀ (j : ℕ) (q : P)
        (d : Fin j → Tan q) (v : Fin p → Tan q),
        Jet (wts p T) j q (pack p j d v) =
          ((splits j).map fun z =>
            originalRealScalarJet g weight hw (OrderedSplit.left z) q
              (scalarWord (leftDirections z d)) •
            Jet T (OrderedSplit.right z) q
              (pack p (OrderedSplit.right z) (rightDirections z d) v)).sum)
      (a : Input p) (T : Tensor p) (hT : Smooth T) (q : P) :
      Read p a (wts p T) q = weight q • scaleRead p a T q := by
    let d := derivativeDirections p a.1 a.2
    let v := originalDirections p a.1 a.2
    have hp := pack_eta p a.1 a.2
    have he : Frame q a.2 = pack p a.1 (Frame q d) (Frame q v) :=
      (congrArg (Frame q) hp).symm.trans (pack_directionMap (frame q) p a.1 d v)
    simp only [Read]
    rw [read_slot, he, prod T hT, map_list_sum]
    change _ = weight q • ((splits a.1).map fun z =>
      (splitWeight p a z).fn q • Read p (splitInput p a z) T q).sum
    rw [list_smul_map]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply]
    rw [map_smul, ← mul_smul]
    change _ =
      (weight q * (splitWeight p a z).fn q) •
        slot p (OrderedSplit.right z) (splitInput p a z).2
          (read T (OrderedSplit.right z) q)
    rw [read_slot]
    have hplus : weight q * (splitWeight p a z).fn q =
        originalRealScalarJet g weight hw (OrderedSplit.left z) q
          (scalarWord (leftDirections z (Frame q d))) := by
      change weight q * (invWeight q * _) = _
      have hp : weight q * invWeight q = 1 := mul_inv_cancel₀ (hPos q).1.ne'
      rw [← mul_assoc, hp, one_mul]
      exact congrArg (originalRealScalarJet g weight hw (OrderedSplit.left z) q) (frame_scalar q _)
    rw [hplus]
    congr 2
    symm
    exact congrArg (Jet T (OrderedSplit.right z) q) (frame_pack q p _ _ _)
  let scale1 := hScaleRead 1 (fun T hT j q d v => weighted_product_1 weight hw T hT j q d v)
  let binInputs (derivativeOnA : Bool) {n : ℕ} (t : OrderedSplit n)
      (d : DirectionWord n) (i : Fin 4) : Input 1 × Input 0 :=
    match derivativeOnA with
    | true =>
      (⟨1 + OrderedSplit.left t, firstDirections 1 (OrderedSplit.left t)
          (leftDirections t d) (fun _ => i)⟩,
       ⟨OrderedSplit.right t, scalarWord (rightDirections t d)⟩)
    | false =>
      (⟨OrderedSplit.left t, pack 1 (OrderedSplit.left t) (leftDirections t d) (fun _ => i)⟩,
       ⟨1 + OrderedSplit.right t, firstDirections 0 (OrderedSplit.right t)
          (rightDirections t d) (fun _ => i)⟩)
  have bin_sum (derivativeOnA : Bool) {n : ℕ} (t : OrderedSplit n)
      (d : DirectionWord n) (i : Fin 4) :
      (binInputs derivativeOnA t d i).1.1 + (binInputs derivativeOnA t d i).2.1 = n+1 := by
    have hn := split_rank t
    cases derivativeOnA <;> dsimp [binInputs] <;> omega
  let cubicInputs {n : ℕ} (t : OrderedSplit n) (z : OrderedSplit (OrderedSplit.right t))
      (d : DirectionWord n) (i : Fin 4) : Input 1 × Input 1 × Input 0 :=
    (⟨OrderedSplit.left t, pack 1 (OrderedSplit.left t) (leftDirections t d) (fun _ => i)⟩,
     ⟨OrderedSplit.left z, pack 1 (OrderedSplit.left z) (leftDirections z (rightDirections t d)) (fun _ => i)⟩,
     ⟨OrderedSplit.right z, scalarWord (rightDirections z (rightDirections t d))⟩)
  have cubic_sum {n : ℕ} (t : OrderedSplit n) (z : OrderedSplit (OrderedSplit.right t))
      (d : DirectionWord n) (i : Fin 4) :
      (cubicInputs t z d i).1.1 + (cubicInputs t z d i).2.1.1 +
        (cubicInputs t z d i).2.2.1 = n := by
    have ht := split_rank t
    have hz := split_rank z
    dsimp [cubicInputs]
    omega
  run_tac liftM (recordBoundary "ACTUAL_FINITE_ORDER_BUDGETS_AND_NORMALIZED_INPUT_SLOT_VALUES")
  have hOrder : 4 ≤ s := hGeom.order_admissible
  let derive {p : ℕ} (T : Tensor p) (hT : Smooth T) : Tensor (p+1) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1
  have derive_smooth {p : ℕ} (T : Tensor p) (hT : Smooth T) :
      Smooth (derive T hT) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT 1
  have derive_orbifold {p : ℕ} (T : Tensor p) (hT : Smooth T) (hTo : Orb p T) :
      Orb (p+1) (derive T hT) :=
    (OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
      S hGeom p T hT hTo 1).1
  have derive_jet {p : ℕ} (T : Tensor p) (hT : Smooth T) (j : ℕ) (q : P)
      (d : Fin j → Tan q) (v : Fin (p+1) → Tan q) :
      Jet (derive T hT) j q (pack (p+1) j d v) =
        Jet T (1+j) q (firstDirections p j d v) :=
    nestedJetAt_same E J g Aref Dref p T hT 1 j q (pack (p+1) j d v)
  have derive_value {p : ℕ} (T : Tensor p) (hT : Smooth T) (q : P)
      (v : Fin (p+1) → Tan q) : derive T hT q v = Jet T 1 q v :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT 1 q) v
  let conjTrace (T : Tensor 2) : Tensor 0 := fun q => invWeight q • Tr T q
  have trace_smooth (T : Tensor 2) (hT : Smooth T) :
      Smooth (conjTrace T) ∧ (Orb 2 T → Orb 0 (conjTrace T)) := by
    obtain ⟨ht, hto, _, _⟩ :=
      OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
        S hGeom T hT
    exact ⟨original_smooth_scalar_mul_tensor E J invWeight hwi 0 (Tr T) ht,
      fun hTo => original_orbifold_scalar_mul_tensor E S.atlas invWeight hIorb 0 (Tr T) (hto hTo)⟩
  have trace_jet (T : Tensor 2) (hT : Smooth T) (j : ℕ) (q : P) (d : DirectionWord j) :
      CF q (Jet (conjTrace T) j q (Frame q (scalarWord d))) =
        -((splits j).map (fun o =>
          originalRealScalarJet g invWeight hwi (OrderedSplit.left o) q
            (Frame q (scalarWord (leftDirections o d))) •
          ∑ i : Fin 4, CF q (Jet T (OrderedSplit.right o) q
            (Frame q (pack 2 (OrderedSplit.right o) (rightDirections o d) (fun _ => i)))))).sum := by
    obtain ⟨htr, _, hTrJet, _⟩ :=
      OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
        S hGeom T hT
    have he : Frame q (scalarWord d) = pack 0 j (Frame q d) noDirections := frame_scalar q d
    rw [he, weighted_product_0 invWeight hwi (Tr T) htr, map_list_sum]
    simp only [List.map_map]
    rw [← list_sum_neg]
    apply congrArg List.sum
    apply List.map_congr_left
    intro o _
    simp only [Function.comp_apply]
    let n := OrderedSplit.right o
    let e := rightDirections o d
    have hArg (i : Fin 4) (l : Fin (CovariantSobolev.tensorRank 2 n))
        (hr : CovariantSobolev.tensorRank 2 n = CovariantSobolev.tensorRank 0 n + 2) :
        Fin.append (scalarWord (Frame q e)) (fun _ : Fin 2 => frame q i) (Fin.cast hr l) =
          Frame q (pack 2 n e (fun _ => i)) l := by
      rw [frame_pack]
      exact trace_indices (Frame q e) (frame q i) l hr
    have hSub :
        Jet (Tr T) n q (scalarWord (Frame q e)) =
          -(∑ i : Fin 4, Jet T n q (Frame q (pack 2 n e (fun _ => i)))) := by
      refine (hTrJet n q (scalarWord (Frame q e))).trans ?_
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (Jet T n q)
      exact funext fun l => hArg i l _
    have hd : Frame q (scalarWord (leftDirections o d)) =
        scalarWord (leftDirections o (Frame q d)) := frame_scalar q (leftDirections o d)
    change CF q (_ • Jet (Tr T) n q (scalarWord (Frame q e))) = -(_ • _)
    rw [hd, map_smul, hSub, map_neg, map_sum, smul_neg]
  run_tac liftM (recordBoundary "ACTUAL_FIRST_SLOT_AND_SIGNED_FINAL_PAIR_TRACE")
  have smooth_weighted {p : ℕ} (T : Tensor p) (hT : Smooth T) : Smooth (wts p T) :=
    original_smooth_scalar_mul_tensor E J weight hw p T hT
  have orbifold_weighted {p : ℕ} (T : Tensor p) (hT : Orb p T) : Orb p (wts p T) :=
    original_orbifold_scalar_mul_tensor E S.atlas weight hWorb p T hT
  let pairRaw (b : Bool) (j : ℕ) (d : DirectionWord j) (i : Fin 4)
      (A : Tensor 1) (U : Tensor 0) (q : P) :=
    ((splits j).map fun t =>
      let ab := binInputs b t d i
      B (Read 1 ab.1 (wts 1 A) q) (Read 0 ab.2 U q)).sum
  let cubicRaw (j : ℕ) (d : DirectionWord j) (i : Fin 4)
      (A C : Tensor 1) (U : Tensor 0) (q : P) :=
    ((splits j).map fun t =>
      ((splits (OrderedSplit.right t)).map fun v =>
        let ab := cubicInputs t v d i
        B (Read 1 ab.1 (wts 1 A) q)
          (B (Read 1 ab.2.1 (wts 1 C) q) (Read 0 ab.2.2 U q))).sum).sum
  let traceRead (T : Tensor 2) (j : ℕ) (d : DirectionWord j) (i : Fin 4) (q : P) :=
    CF q (Jet T j q (Frame q (pack 2 j d (fun _ => i))))
  have hPairCore (b : Bool) (A : Tensor 1) (U : Tensor 0)
      (hA : Smooth A) (hU : Smooth U) :
      ∃ T : Tensor 2, Smooth T ∧ (Orb 1 A → Orb 0 U → Orb 2 T) ∧
        (∀ (q : P) (x y : Tan q), T q ![x,y] =
          if b then Br q (Jet (wts 1 A) 1 q ![x,y]) (U q noDirections)
          else Br q (wts 1 A q ![x]) (Jet U 1 q ![y])) ∧
        ∀ (j : ℕ) (d : DirectionWord j) (i : Fin 4) (q : P),
          traceRead T j d i q = pairRaw b j d i A U q := by
    let AW := wts 1 A
    let UW := U
    have hAw := smooth_weighted A hA
    have hUw := hU
    cases b
    · obtain ⟨T, ht, hto, hVal, hJet⟩ :=
        bracket_product 1 1 AW (derive UW hUw) hAw (derive_smooth UW hUw)
      refine ⟨T, ht, fun ha hu => hto (orbifold_weighted A ha) (derive_orbifold UW hUw hu), ?_, ?_⟩
      · intro q x y
        simpa only [append_pair, Bool.false_eq_true, ite_false, derive_value] using hVal q ![x] ![y]
      · intro j d i q
        let X : Fin 1 → Tan q := fun _ => frame q i
        have he : Fin.append X X = fun _ : Fin 2 => frame q i := append_const _
        dsimp only [traceRead, pairRaw]
        rw [frame_pack]
        have hFrame : Frame q (fun _ : Fin 2 => i) = Fin.append X X := he.symm
        rw [hFrame, hJet, map_list_sum]
        apply congrArg List.sum
        rw [List.map_map]
        apply List.map_congr_left
        intro t _
        rw [Function.comp_apply, hCFBr, derive_jet]
        dsimp only [binInputs, Read]
        rw [read_slot, read_slot, frame_pack, frame_first]
        rfl
    · obtain ⟨T, ht, hto, hVal, hJet⟩ :=
        bracket_product 2 0 (derive AW hAw) UW (derive_smooth AW hAw) hUw
      refine ⟨T, ht, fun ha hu => hto (derive_orbifold AW hAw (orbifold_weighted A ha)) hu, ?_, ?_⟩
      · intro q x y
        simpa only [append_nil, ite_true, derive_value] using hVal q ![x,y] noDirections
      · intro j d i q
        let X : Fin 2 → Tan q := fun _ => frame q i
        have he : Fin.append X noDirections = X := append_nil _
        dsimp only [traceRead, pairRaw]
        rw [frame_pack]
        have hFrame : Frame q (fun _ : Fin 2 => i) = Fin.append X noDirections := he.symm
        rw [hFrame, hJet, map_list_sum]
        apply congrArg List.sum
        rw [List.map_map]
        apply List.map_congr_left
        intro t _
        rw [Function.comp_apply, hCFBr, derive_jet]
        dsimp only [binInputs, Read]
        rw [read_slot, read_slot, frame_first, frame_scalar]
        rfl
  have hTripleCore (A C : Tensor 1) (U : Tensor 0)
      (hA : Smooth A) (hC : Smooth C) (hU : Smooth U) :
      ∃ T : Tensor 2, Smooth T ∧ (Orb 1 A → Orb 1 C → Orb 0 U → Orb 2 T) ∧
        (∀ (q : P) (x y : Tan q), T q ![x,y] =
          Br q (wts 1 A q ![x]) (Br q (wts 1 C q ![y]) (U q noDirections))) ∧
        ∀ (j : ℕ) (d : DirectionWord j) (i : Fin 4) (q : P),
          traceRead T j d i q = cubicRaw j d i A C U q := by
    let AW := wts 1 A
    let CW := wts 1 C
    let UW := U
    obtain ⟨V, hv, hvo, hVval, hVjet⟩ :=
      bracket_product 1 0 CW UW (smooth_weighted C hC) hU
    obtain ⟨T, ht, hto, hTval, hTjet⟩ :=
      bracket_product 1 1 AW V (smooth_weighted A hA) hv
    refine ⟨T, ht, fun ha hb hu => hto (orbifold_weighted A ha) (hvo (orbifold_weighted C hb) hu), ?_, ?_⟩
    · intro q x y
      have hx := hTval q ![x] ![y]
      have hy := hVval q ![y] noDirections
      rw [append_pair] at hx
      rw [append_nil] at hy
      rw [hx, hy]
    · intro j d i q
      let X : Fin 1 → Tan q := fun _ => frame q i
      have he : Fin.append X X = fun _ : Fin 2 => frame q i := append_const _
      dsimp only [traceRead, cubicRaw]
      rw [frame_pack]
      have hFrame : Frame q (fun _ : Fin 2 => i) = Fin.append X X := he.symm
      rw [hFrame, hTjet, map_list_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      rw [Function.comp_apply, hCFBr]
      have hInner := hVjet (OrderedSplit.right t) q (rightDirections t (Frame q d)) X noDirections
      rw [append_nil] at hInner
      rw [hInner, map_list_sum, map_list_sum, List.map_map, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      rw [Function.comp_apply, Function.comp_apply, hCFBr]
      dsimp only [cubicInputs, Read]
      rw [read_slot, read_slot, read_slot, frame_pack, frame_pack, frame_scalar]
      rfl
  run_tac liftM (recordBoundary "ACTUAL_SAME_SMOOTH_ORBIFOLD_CORE_BRACKET_FACTORS")
  let pairAtoms (j : Fin (h+1)) (d : DirectionWord j.val) (derivativeOnA : Bool) :
      List (PairAtom P s j.val) :=
    (splits j.val).flatMap (fun o =>
      (List.finRange 4).flatMap (fun i =>
        (splits (OrderedSplit.right o)).flatMap (fun t =>
          let ab := binInputs derivativeOnA t (rightDirections o d) i
          (splits ab.1.1).map (fun z =>
            { a := splitInput 1 ab.1 z
              u := ab.2
              order := by
                have ho := split_rank o
                have ht := bin_sum derivativeOnA t (rightDirections o d) i
                have hz := split_rank z
                have hj := j.isLt
                dsimp [h] at hj
                change OrderedSplit.right z ≤ s
                dsimp only [ab] at hz
                omega
              localOrder := by
                have ho := split_rank o
                have ht := bin_sum derivativeOnA t (rightDirections o d) i
                have hz := split_rank z
                change OrderedSplit.right z ≤ j.val+1
                dsimp only [ab] at hz
                omega
              coefficient := (minusAtom _ (leftDirections o d)).mul (splitWeight 1 ab.1 z) }))))
  let tripleAtoms (j : Fin (h+1)) (d : DirectionWord j.val) : List (TripleAtom P s j.val) :=
    (splits j.val).flatMap (fun o =>
      (List.finRange 4).flatMap (fun i =>
        (splits (OrderedSplit.right o)).flatMap (fun t =>
          (splits (OrderedSplit.right t)).flatMap (fun v =>
            let ab := cubicInputs t v (rightDirections o d) i
            (splits ab.1.1).flatMap (fun z =>
              (splits ab.2.1.1).map (fun y =>
                { a := splitInput 1 ab.1 z
                  b := splitInput 1 ab.2.1 y
                  u := ab.2.2
                  order := by
                    have ho := split_rank o
                    have ht := cubic_sum t v (rightDirections o d) i
                    have hz := split_rank z
                    have hy := split_rank y
                    have hj := j.isLt
                    dsimp [h] at hj
                    change OrderedSplit.right z + OrderedSplit.right y+1 ≤ s
                    dsimp only [ab] at hz hy
                    omega
                  localOrder := by
                    have ho := split_rank o
                    have ht := cubic_sum t v (rightDirections o d) i
                    have hz := split_rank z
                    have hy := split_rank y
                    change OrderedSplit.right z + OrderedSplit.right y ≤ j.val
                    dsimp only [ab] at hz hy
                    omega
                  coefficient := (((weightAtom.mul (minusAtom _ (leftDirections o d))).mul
                      (splitWeight 1 ab.1 z)).mul (splitWeight 1 ab.2.1 y)) }))))))
  let pairOp (j : ℕ) (t : PairAtom P s j) :=
    term₂ j t.a.1 t.u.1 t.order t.a.2 t.u.2 t.coefficient
  let tripleOp (j : ℕ) (t : TripleAtom P s j) :=
    term₃ j t.a.1 t.b.1 t.u.1 t.order t.a.2 t.b.2 t.u.2 t.coefficient
  let pairValue {j : ℕ} (t : PairAtom P s j) (a : Tensor 1) (q : P) :=
    t.coefficient.fn q • B (Read 1 t.a a q) (Read 0 t.u cR q)
  let tripleValue {j : ℕ} (t : TripleAtom P s j) (a b : Tensor 1) (q : P) :=
    t.coefficient.fn q • B (Read 1 t.a a q) (B (Read 1 t.b b q) (Read 0 t.u cR q))
  let pairAtDirection (j : Fin (h+1)) (b : Bool) (idx : I 0 j.val) :=
    -((pairAtoms j (derivativeDirections 0 j.val idx.1) b).map (pairOp j.val)).sum
  let tripleAtDirection (j : Fin (h+1)) (idx : I 0 j.val) :=
    -((tripleAtoms j (derivativeDirections 0 j.val idx.1)).map (tripleOp j.val)).sum
  let pairSlot (j : Fin (h+1)) (b : Bool) : XA →L[ℝ] LZ j.val :=
    ∑ idx : I 0 j.val, ((mask idx).compLpL 2 μ).comp (pairAtDirection j b idx)
  let tripleSlot (j : Fin (h+1)) : XA →L[ℝ] XA →L[ℝ] LZ j.val :=
    ∑ idx : I 0 j.val, post₂ ((mask idx).compLpL 2 μ) (tripleAtDirection j idx)
  let pairAll (b : Bool) : XA →L[ℝ] Jets 0 h :=
    ∑ j : Fin (h+1), (insertLpSlot j).comp (pairSlot j b)
  let tripleAll : XA →L[ℝ] XA →L[ℝ] Jets 0 h :=
    ∑ j : Fin (h+1), post₂ (insertLpSlot j) (tripleSlot j)
  run_tac liftM (recordBoundary "SEPARATE_LINEAR_AND_ORDERED_BILINEAR_FINITE_OPERATORS")
  have pair_formula (b : Bool) (A : Tensor 1)
      (hA : Smooth A) (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = pairRaw b j d i A cR q)
      (j : Fin (h+1)) (d : DirectionWord j.val) (q : P) :
      CF q (Jet (conjTrace T) j.val q (Frame q (scalarWord d))) =
        -((pairAtoms j d b).map (fun t => pairValue t A q)).sum := by
    rw [trace_jet T hT j.val q d]
    simp only [pairAtoms, list_sum_flatMap, sum_finRange, List.map_map]
    apply congrArg Neg.neg
    apply congrArg List.sum
    apply List.map_congr_left
    intro o _
    change _ • (∑ i : Fin 4, traceRead T (OrderedSplit.right o) (rightDirections o d) i q) = _
    simp only [hRaw]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [pairRaw]
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    let ab := binInputs b t (rightDirections o d) i
    rw [scale1 ab.1 A hA q]
    simp only [map_smul, smul_apply, ← mul_smul]
    simp only [scaleRead]
    rw [left_list, list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply, map_smul, smul_apply, ← mul_smul]
    dsimp only [pairValue, BoundedCoefficient.mul, minusAtom, minus]
    congr 1
    ring
  have triple_formula (A C : Tensor 1)
      (hA : Smooth A) (hC : Smooth C)
      (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = cubicRaw j d i A C cR q)
      (j : Fin (h+1)) (d : DirectionWord j.val) (q : P) :
      CF q (Jet (conjTrace T) j.val q (Frame q (scalarWord d))) =
        -((tripleAtoms j d).map (fun t => tripleValue t A C q)).sum := by
    rw [trace_jet T hT j.val q d]
    simp only [tripleAtoms, list_sum_flatMap, sum_finRange, List.map_map]
    apply congrArg Neg.neg
    apply congrArg List.sum
    apply List.map_congr_left
    intro o _
    change _ • (∑ i : Fin 4, traceRead T (OrderedSplit.right o) (rightDirections o d) i q) = _
    simp only [hRaw]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [cubicRaw]
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    let ab := cubicInputs t v (rightDirections o d) i
    rw [scale1 ab.1 A hA q, scale1 ab.2.1 C hC q]
    simp only [map_smul, smul_apply, scaleRead, ← mul_smul]
    rw [fixed_nested_lists, list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_apply, map_smul, smul_apply, ← mul_smul]
    dsimp [tripleValue, BoundedCoefficient.mul, weightAtom, minusAtom, minus]
    congr 1
    ring
  run_tac liftM (recordBoundary "NORMALIZED_WEIGHT_AND_ITS_SQUARE_WITH_THE_SAME_SIGNED_JET_VALUES")
  let CanRead (j : ℕ) (a : XA) (A : Tensor 1) : Prop :=
    ∀ (n : ℕ) (_ : n ≤ j+1) (hsn : n < s+1),
      (fun q : P => a.val.ofLp ⟨n,hsn⟩ q) =ᵐ[μ] read A n
  have actual_core_read (j : ℕ) (ac : Core 1 s) (a : XA) (ha : a.val = jet 1 s ac) :
      CanRead j a ac.val.val := by
    intro n _ hsn
    rw [ha]
    exact core_read 1 s ac ⟨n,hsn⟩
  have pair_atom_read (j : ℕ) (t : PairAtom P s j) (A : Tensor 1)
      (a : XA) (ha : CanRead j a A) (i : I 0 j) :
      (fun q => pairOp j t a q i) =ᵐ[μ] fun q => pairValue t A q i.2 := by
    have hta : t.a.1 < s+1 := by have ht := t.order; omega
    filter_upwards [term₂_ae j t.a.1 t.u.1 t.order t.a.2 t.u.2 t.coefficient a i,
      ha t.a.1 t.localOrder hta] with q h₀ h₁
    rw [h₀, h₁]
    rfl
  have triple_atom_read (j : ℕ) (t : TripleAtom P s j) (A C : Tensor 1)
      (a b : XA) (ha : CanRead j a A) (hb : CanRead j b C) (i : I 0 j) :
      (fun q => tripleOp j t a b q i) =ᵐ[μ] fun q => tripleValue t A C q i.2 := by
    have hta : t.a.1 < s+1 := by have ht := t.order; omega
    have htb : t.b.1 < s+1 := by have ht := t.order; omega
    have hla : t.a.1 ≤ j+1 := by have ht := t.localOrder; omega
    have hlb : t.b.1 ≤ j+1 := by have ht := t.localOrder; omega
    filter_upwards [term₃_ae j t.a.1 t.b.1 t.u.1 t.order t.a.2 t.b.2 t.u.2
      t.coefficient a b i, ha t.a.1 hla hta, hb t.b.1 hlb htb] with q h₀ h₁ h₂
    rw [h₀, h₁, h₂]
    rfl
  have pair_neg_sum (j : ℕ) (ts : List (PairAtom P s j)) (a : XA) :
      (-((ts.map (pairOp j)).sum)) a = -((ts.map fun t => pairOp j t a).sum) := by
    let ev := ContinuousLinearMap.apply ℝ (LZ j) a
    change ev (-((ts.map (pairOp j)).sum)) = _
    rw [map_neg, map_list_sum, List.map_map]
    rfl
  have triple_neg_sum (j : ℕ) (ts : List (TripleAtom P s j)) (a b : XA) :
      (-((ts.map (tripleOp j)).sum)) a b = -((ts.map fun t => tripleOp j t a b).sum) := by
    let ev := (ContinuousLinearMap.apply ℝ (LZ j) b).comp
      (ContinuousLinearMap.apply ℝ (XA →L[ℝ] LZ j) a)
    change ev (-((ts.map (tripleOp j)).sum)) = _
    rw [map_neg, map_list_sum, List.map_map]
    rfl
  have pairSlot_read (kind : Bool) (A : Tensor 1) (a : XA) (hA : Smooth A)
      (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = pairRaw kind j d i A cR q)
      (j : Fin (h+1)) (ha : CanRead j.val a A) :
      (fun q => pairSlot j kind a q) =ᵐ[μ] read (conjTrace T) j.val := by
    simp only [pairSlot, _root_.sum_apply]
    apply assembled_read
    intro i
    let d := derivativeDirections 0 j.val i.1
    let ts := pairAtoms j d kind
    let M := (ts.map fun t => pairOp j.val t a).sum
    have hp := lp_read_list_coord ts (fun t => pairOp j.val t a) i
      (fun t q => pairValue t A q i.2)
      (fun t _ => pair_atom_read j.val t A a ha i)
    filter_upwards [hp, Lp.coeFn_neg M] with q hq hneg
    change pairAtDirection j kind i a q i = read (conjTrace T) j.val q i
    have hE : pairAtDirection j kind i a = -M := pair_neg_sum j.val ts a
    rw [hE]
    have hNegCoord : (-M) q i = -(M q i) := congrArg (fun v : Z 0 j.val => v i) hneg
    rw [hNegCoord, hq]
    have hVal := pair_formula kind A hA T hT hRaw j d q
    have hd : scalarWord d = i.1 :=
      (congrArg (pack 0 j.val d) (Subsingleton.elim _ (originalDirections 0 j.val i.1))).trans
        (pack_eta 0 j.val i.1)
    rw [hd, ← read_slot (conjTrace T) j.val q i.1] at hVal
    have hCoord := congrArg (fun v : EuclideanSpace ℝ (Fin r) => v i.2) hVal
    rw [eval_negative_list_sum] at hCoord
    exact hCoord.symm
  have tripleSlot_read (A C : Tensor 1) (a b : XA) (hA : Smooth A) (hC : Smooth C)
      (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = cubicRaw j d i A C cR q)
      (j : Fin (h+1)) (ha : CanRead j.val a A) (hb : CanRead j.val b C) :
      (fun q => tripleSlot j a b q) =ᵐ[μ] read (conjTrace T) j.val := by
    simp only [tripleSlot, _root_.sum_apply, post₂_apply]
    apply assembled_read
    intro i
    let d := derivativeDirections 0 j.val i.1
    let ts := tripleAtoms j d
    let M := (ts.map fun t => tripleOp j.val t a b).sum
    have hp := lp_read_list_coord ts (fun t => tripleOp j.val t a b) i
      (fun t q => tripleValue t A C q i.2)
      (fun t _ => triple_atom_read j.val t A C a b ha hb i)
    filter_upwards [hp, Lp.coeFn_neg M] with q hq hneg
    rw [show tripleAtDirection j i a b = -M from triple_neg_sum j.val ts a b]
    change (-M) q i = read (conjTrace T) j.val q i
    have hNegCoord : (-M) q i = -(M q i) := congrArg (fun v : Z 0 j.val => v i) hneg
    rw [hNegCoord, hq]
    have hVal := triple_formula A C hA hC T hT hRaw j d q
    have hd : scalarWord d = i.1 :=
      (congrArg (pack 0 j.val d) (Subsingleton.elim _ (originalDirections 0 j.val i.1))).trans
        (pack_eta 0 j.val i.1)
    rw [hd, ← read_slot (conjTrace T) j.val q i.1] at hVal
    have hCoord := congrArg (fun v : EuclideanSpace ℝ (Fin r) => v i.2) hVal
    rw [eval_negative_list_sum] at hCoord
    exact hCoord.symm
  have pairAll_slot (j : Fin (h+1)) (kind : Bool) (a : XA) :
      (pairAll kind a).ofLp j = pairSlot j kind a := by
    simp only [pairAll, _root_.sum_apply]
    exact dependent_slots_sum (fun j => pairSlot j kind a) j
  have tripleAll_slot (j : Fin (h+1)) (a b : XA) :
      (tripleAll a b).ofLp j = tripleSlot j a b := by
    simp only [tripleAll, _root_.sum_apply, post₂_apply]
    exact dependent_slots_sum (fun j => tripleSlot j a b) j
  run_tac liftM (recordBoundary "SAME_AE_JET_READS_WITH_LOCAL_INPUT_ORDER_BUDGET")
  have pair_core (kind : Bool) (ac : Core 1 s) (a : XA) (ha : a.val = jet 1 s ac) :
      ∃ (T : Tensor 2) (f : Core 0 h),
        (∀ (q : P) (x y : Tan q), T q ![x,y] =
          if kind then Br q (Jet (weighted ac.val.val) 1 q ![x,y]) (cR q noDirections)
          else Br q (weighted ac.val.val q ![x]) (Jet cR 1 q ![y])) ∧
        f.val.val = conjTrace T ∧ pairAll kind a = jet 0 h f := by
    obtain ⟨T,hT,hTo,hPoint,hRaw⟩ := hPairCore kind ac.val.val cR ac.val.property.1 hcR
    have hSlots (j : Fin (h+1)) :=
      pairSlot_read kind ac.val.val a ac.val.property.1 T hT hRaw j
        (actual_core_read j.val ac a ha)
    obtain ⟨hs, ho⟩ := trace_smooth T hT
    let f : Core 0 h := ⟨⟨conjTrace T, hs,
      fun j => (memLp_congr_ae (hSlots j)).1 (MeasureTheory.Lp.memLp (pairSlot j kind a))⟩,ho (hTo ac.property hcROrb)⟩
    refine ⟨T,f,hPoint,rfl,?_⟩
    apply PiLp.ext
    intro j
    rw [pairAll_slot]
    exact Lp.ext ((hSlots j).trans ((core_read 0 h f j).symm))
  have triple_core (ac bc : Core 1 s) (a b : XA) (ha : a.val = jet 1 s ac)
      (hb : b.val = jet 1 s bc) :
      ∃ (T : Tensor 2) (f : Core 0 h),
        (∀ (q : P) (x y : Tan q), T q ![x,y] =
          Br q (weighted ac.val.val q ![x])
            (Br q (weighted bc.val.val q ![y]) (cR q noDirections))) ∧
        f.val.val = conjTrace T ∧ tripleAll a b = jet 0 h f := by
    obtain ⟨T,hT,hTo,hPoint,hRaw⟩ :=
      hTripleCore ac.val.val bc.val.val cR ac.val.property.1 bc.val.property.1 hcR
    have hSlots (j : Fin (h+1)) :=
      tripleSlot_read ac.val.val bc.val.val a b ac.val.property.1 bc.val.property.1 T hT hRaw j
        (actual_core_read j.val ac a ha) (actual_core_read j.val bc b hb)
    obtain ⟨hs, ho⟩ := trace_smooth T hT
    let f : Core 0 h := ⟨⟨conjTrace T, hs,
      fun j => (memLp_congr_ae (hSlots j)).1 (MeasureTheory.Lp.memLp (tripleSlot j a b))⟩,ho (hTo ac.property bc.property hcROrb)⟩
    refine ⟨T,f,hPoint,rfl,?_⟩
    apply PiLp.ext
    intro j
    rw [tripleAll_slot]
    exact Lp.ext ((hSlots j).trans ((core_read 0 h f j).symm))
  run_tac liftM (recordBoundary "ACTUAL_CORE_TRACE_SLOTS_ARE_IN_THE_FIXED_HIGHER_TARGET")
  have physical_trace_difference (aNorm : Tensor 1) (hNorm : Smooth aNorm)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref (weighted aNorm)))
      (U V W : Tensor 2)
      (hU0 : ∀ (q : P) (x y : Tan q), U q ![x,y] =
        Br q (Jet (weighted aNorm) 1 q ![x,y]) (cR q noDirections))
      (hVVal : ∀ (q : P) (x y : Tan q), V q ![x,y] =
        Br q (weighted aNorm q ![x]) (Jet cR 1 q ![y]))
      (hW0 : ∀ (q : P) (x y : Tan q), W q ![x,y] =
        Br q (weighted aNorm q ![x]) (Br q (weighted aNorm q ![y]) (cR q noDirections))) :
      deltaCartan cR aNorm DA =
        (fun q => conjTrace U q + conjTrace V q + conjTrace V q + conjTrace W q) := by
    let a := weighted aNorm
    let u := cR
    let hu := hcR
    let A := ASDAdjoint.addToConnection E Aref a
    have ha : Smooth a := smooth_weighted aNorm hNorm
    have hn (q : P) : (0 : Fin 0 → Tan q) = noDirections := Subsingleton.elim _ _
    have bracket :=
      OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule.the_actual_native_bracket_tensor_is_orbifold_smooth_and_has_the_exact_first_leibniz_rule
        S hGeom
    obtain ⟨b,hb,_,hbAppend,hbRule⟩ := bracket 1 0 a u ha hu
    have hbVal (q : P) (x : Tan q) : b q ![x] = Br q (a q ![x]) (u q 0) := by
      simpa only [append_single_empty] using hbAppend q ![x] 0
    have hUVal (q : P) (x y : Tan q) :
        U q ![x,y] = Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,y]) (u q 0) := by
      rw [hn]
      exact hU0 q x y
    have hWVal (q : P) (x y : Tan q) : W q ![x,y] = Br q (a q ![x]) (b q ![y]) := by
      rw [hbVal, hn]
      exact hW0 q x y
    have hbJet (q : P) (x y : Tan q) :
        CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] = U q ![x,y] + V q ![y,x] := by
      have hr := hbRule q x ![y] 0
      rw [append_single_empty, cons_single, cons_empty] at hr
      rw [hUVal, hVVal]
      exact hr
    have hH (q : P) (x y : Tan q) :
        CovariantSobolev.jetAt ad g DA.val u 2 q ![x,y] -
        CovariantSobolev.jetAt ad g Dref.val u 2 q ![x,y] =
          U q ![x,y] + V q ![x,y] + V q ![y,x] + W q ![x,y] := by
      obtain ⟨X,hX,hx⟩ := original_global_smooth_vector_field_with_value q x
      obtain ⟨Y,hY,hy⟩ := original_global_smooth_vector_field_with_value q y
      let field := CovariantSobolev.VectorField (n := 4) (M := P)
      let L : Fin 2 → field := Fin.cons X (fun _ : Fin 1 => Y)
      have hL (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun z => (⟨z,L i z⟩ : TangentBundle (𝓡 4) P)) q := by
        fin_cases i
        · exact hX.contMDiffAt.mdifferentiableAt (by simp)
        · exact hY.contMDiffAt.mdifferentiableAt (by simp)
      have hLval : (fun i => L i q) = ![x,y] := by
        funext i
        fin_cases i
        · exact hx
        · exact hy
      let bY : ASDAdjoint.Section E := fun z => b z ![Y z]
      let lc := CovariantSobolev.leviCivitaFormula g Y X q
      have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g Dref.val b hb q L hL
      have hFirst := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val b hb q)
        (![x,y] : Fin 2 → Tan q)
      have hbStep : Dref.val bY q (X q) - b q ![lc] =
          CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] := by
        rw [hLval, hFirst] at hStep
        simp only [CovariantSobolev.covariantStep, L, Fin.cons_zero, Fin.cons_succ] at hStep
        have hSection : (fun z : P => b z (fun _ : Fin 1 => Y z)) = bY := by
          funext z
          exact congrArg (b z) (single_const (Y z))
        have hCorrection : b q (fun _ : Fin 1 => lc) = b q ![lc] :=
          congrArg (b q) (single_const lc)
        have hSum :
            (∑ i : Fin 1, b q (fun j =>
              (Function.update (fun _ : Fin 1 => Y) i (CovariantSobolev.leviCivitaFormula g Y X)) j q)) =
                b q (fun _ : Fin 1 => lc) := by
          rw [Fin.sum_univ_one, update_single]
        rw [hSection] at hStep
        change Dref.val bY q (X q) -
            (∑ i : Fin 1, b q (fun j =>
              (Function.update (fun _ : Fin 1 => Y) i (CovariantSobolev.leviCivitaFormula g Y X)) j q)) =
            CovariantSobolev.jetAt ad g Dref.val b 1 q ![x,y] at hStep
        rw [hSum, hCorrection] at hStep
        exact hStep
      have hEvalA (z : P) (v : Tan z) : a z (fun _ : Fin 1 => v) = a z ![v] :=
        congrArg (a z) (single_const v)
      have hYRead : (fun z : P => Br z (a z (fun _ : Fin 1 => Y z)) (u z 0)) = bY := by
        funext z
        rw [hEvalA]
        exact (hbVal z (Y z)).symm
      have huRead : CovariantSobolev.jetAt ad g Dref.val u 1 q ![y] =
          Dref.val (fun z => u z 0) q y :=
        actual_scalar_first_jet_is_native_derivative E J g Aref Dref u q ![y]
      have hDiff := original_actual_scalar_second_native_jet_connection_difference_value E J g
        Aref Dref a DA u hu X Y hX hY q
      change _ = Dref.val (fun z => Br z (a z (fun _ : Fin 1 => Y z)) (u z 0)) q (X q) +
        Br q (a q (fun _ : Fin 1 => X q)) (Dref.val (fun z => u z 0) q (Y q)) +
        Br q (a q (fun _ : Fin 1 => X q))
          (Br q (a q (fun _ : Fin 1 => Y q)) (u q 0)) -
        Br q (a q (fun _ : Fin 1 => lc)) (u q 0) at hDiff
      rw [hYRead] at hDiff
      simp only [hEvalA,hx,hy] at hDiff
      rw [← huRead, ← hVVal q x y, ← hbVal q y, ← hWVal q x y, ← hbVal q lc] at hDiff
      rw [hDiff]
      calc
        _ = (Dref.val bY q x - b q ![lc]) + V q ![x,y] + W q ![x,y] := by abel
        _ =
          U q ![x,y] + V q ![x,y] + V q ![y,x] + W q ![x,y] := by
          rw [← hx, hbStep, hbJet, hx]
          abel
    funext q
    apply ContinuousMultilinearMap.ext
    intro d
    let m (i : Fin 4) := CovariantSobolev.metricFrame g q i
    let e (i : Fin 4) := CovariantSobolev.tangentFrame q i
    let R (i j : Fin 4) := (CovariantSobolev.metricGram g q)⁻¹ i j
    let AL := CovariantSobolev.jetAt ad g DA.val u 2 q
    let RL := CovariantSobolev.jetAt ad g Dref.val u 2 q
    change invWeight q • (-(∑ i : Fin 4, ∑ j : Fin 4, R i j • AL ![e i,e j]) -
      -(∑ i : Fin 4, ∑ j : Fin 4, R i j • RL ![e i,e j])) =
        invWeight q • -(∑ i : Fin 4, U q ![m i,m i]) +
        invWeight q • -(∑ i : Fin 4, V q ![m i,m i]) +
        invWeight q • -(∑ i : Fin 4, V q ![m i,m i]) +
        invWeight q • -(∑ i : Fin 4, W q ![m i,m i])
    rw [← original_scalar_second_jet_trace E J g A DA u hu q,
        ← original_scalar_second_jet_trace E J g Aref Dref u hu q]
    change invWeight q • (-(∑ i : Fin 4, AL ![m i,m i]) - -(∑ i : Fin 4, RL ![m i,m i])) = _
    have hSum : (∑ i : Fin 4, AL ![m i,m i]) - (∑ i : Fin 4, RL ![m i,m i]) =
        ∑ i : Fin 4, (U q ![m i,m i] + V q ![m i,m i] + V q ![m i,m i] + W q ![m i,m i]) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hH q (m i) (m i)
    have hNeg (x y : ASDAdjoint.Fiber E q) : -x - -y = -(x-y) := by abel
    rw [hNeg, hSum]
    simp only [Finset.sum_add_distrib, neg_add, smul_add]
  run_tac liftM (recordBoundary "ARBITRARY_SMOOTH_INPUT_ACTUAL_NATIVE_DIFFERENCE_WITHOUT_ORBIFOLD_LIFT")
  let incA (a : Core 1 s) : XA := ⟨jet 1 s a, by
    change jet 1 s a ∈ (XA : Set (Jets 1 s))
    rw [hXA]
    exact subset_closure ⟨a,rfl⟩⟩
  have dA : DenseRange incA := by
    intro z
    rw [closure_subtype]
    have hRange : Subtype.val '' Set.range incA = Set.range (jet 1 s) := by
      ext v
      constructor
      · rintro ⟨_, ⟨a,rfl⟩,rfl⟩
        exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨incA a,⟨a,rfl⟩,rfl⟩
    rw [hRange]
    change z.val ∈ Native 1 s
    rw [← hXA]
    exact z.property
  have closedY : IsClosed (Y : Set (Jets 0 h)) := by
    rw [hY]
    exact isClosed_closure
  have jet_in_Y (f : Core 0 h) : jet 0 h f ∈ Y := by
    change jet 0 h f ∈ (Y : Set (Jets 0 h))
    rw [hY]
    exact subset_closure ⟨f,rfl⟩
  have incA_val (a : Core 1 s) : (incA a).val = jet 1 s a := rfl
  have native_member {x : Jets 0 h} (f : Core 0 h) (hf : x = jet 0 h f) : x ∈ Y :=
    hf.symm ▸ jet_in_Y f
  have pair_range (kind : Bool) (a : Core 1 s) : pairAll kind (incA a) ∈ Y := by
    let result := Classical.choose_spec (pair_core kind a (incA a) (incA_val a))
    exact native_member (Classical.choose result) (Classical.choose_spec result).2.2
  have triple_range (a b : Core 1 s) : tripleAll (incA a) (incA b) ∈ Y := by
    let result := Classical.choose_spec (triple_core a b (incA a) (incA b) (incA_val a) (incA_val b))
    exact native_member (Classical.choose result) (Classical.choose_spec result).2.2
  have pair_in (kind : Bool) (a : XA) : pairAll kind a ∈ Y :=
    (closedY.preimage (pairAll kind).continuous).closure_subset_iff.mpr
      (by rintro _ ⟨x,rfl⟩; exact pair_range kind x) (dA a)
  have triple_in : ∀ a b, tripleAll a b ∈ Y :=
    range₂ Y closedY tripleAll incA incA dA dA triple_range
  let L := pairAll true + pairAll false + pairAll false
  have hL (a : XA) : L a ∈ Y :=
    Y.add_mem (Y.add_mem (pair_in true a) (pair_in false a)) (pair_in false a)
  let P₁ := L.codRestrict Y hL
  let P₂ := restrict₂ Y tripleAll triple_in
  obtain ⟨D, hD, hDB⟩ := measured_bilinear_bound tripleAll
  let C := ‖L‖ + D + 1
  have hC₁ : ‖L‖ ≤ C := by dsimp [C]; linarith
  have hC₂ : D ≤ C := by dsimp [C]; linarith [ContinuousLinearMap.opNorm_nonneg L]
  have hC : 0 < C := by dsimp [C]; linarith [ContinuousLinearMap.opNorm_nonneg L]
  run_tac liftM (recordBoundary "LINEAR_AND_BILINEAR_MAPS_IN_ACTUAL_CLOSED_NATIVE_TARGET")
  refine ⟨C,P₁,P₂,hC,?_,?_,?_⟩
  · intro a b
    constructor
    · change ‖L a‖ ≤ _
      exact (L.le_opNorm a).trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg a))
    · change ‖tripleAll a b‖ ≤ _
      exact (hDB a b).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (norm_nonneg a)) (norm_nonneg b))
  · intro ac a ha DA
    obtain ⟨TU, fU, hTU, hvU, hjU⟩ := pair_core true ac a ha
    obtain ⟨TV, fV, hTV, hvV, hjV⟩ := pair_core false ac a ha
    obtain ⟨TW, fW, hTW, hvW, hjW⟩ := triple_core ac ac a a ha ha
    run_tac liftM (recordBoundary "ACTUAL_WEAK_CARTAN_CORE_WITNESSES")
    let plusCore := core_add E J S.atlas g μ Aref Dref 0 h
    let f := plusCore (plusCore (plusCore fU fV) fV) fW
    have heq := physical_trace_difference ac.val.val ac.val.property.1 DA TU TV TW
      (fun q x y => by simpa only [ite_true] using hTU q x y)
      (fun q x y => by simpa only [Bool.false_eq_true, ite_false] using hTV q x y)
      hTW
    refine ⟨f,?_,?_⟩
    · funext q
      have hf : f.val.val q = fU.val.val q + fV.val.val q + fV.val.val q + fW.val.val q := rfl
      rw [hf, congrFun hvU q, congrFun hvV q, congrFun hvW q, congrFun heq q]
    · have hJetAdd (x y : Core 0 h) : jet 0 h (plusCore x y) = jet 0 h x + jet 0 h y :=
        jetMap_add E J S.atlas g μ Aref Dref 0 h x y
      change L a + tripleAll a a = jet 0 h f
      simp only [L, add_apply, hjU, hjV, hjW, f, hJetAdd]
  · intro _ a aNorm ha hRead DA
    have h0 : (0 : ℕ) < h+1 := by omega
    let z : Fin (h+1) := ⟨0,h0⟩
    have hA : CanRead z.val a aNorm := by
      intro n hn hn'
      have hn₂ : n < 2 := by change n ≤ 0+1 at hn; omega
      exact hRead ⟨n,hn₂⟩
    obtain ⟨TU,hTU,_,hUVal,hURaw⟩ := hPairCore true aNorm cR ha hcR
    obtain ⟨TV,hTV,_,hVVal,hVRaw⟩ := hPairCore false aNorm cR ha hcR
    obtain ⟨TW,hTW,_,hWVal,hWRaw⟩ := hTripleCore aNorm aNorm cR ha ha hcR
    have heq := physical_trace_difference aNorm ha DA TU TV TW
      (fun q x y => by simpa only [ite_true] using hUVal q x y)
      (fun q x y => by simpa only [Bool.false_eq_true, ite_false] using hVVal q x y)
      hWVal
    run_tac liftM (recordBoundary "ARBITRARY_NATIVE_INPUT_DIAGONAL_FORMULA")
    have hU := pairSlot_read true aNorm a ha TU hTU hURaw z hA
    have hV := pairSlot_read false aNorm a ha TV hTV hVRaw z hA
    have hW := tripleSlot_read aNorm aNorm a a ha ha TW hTW hWRaw z hA hA
    have hSum (q : P) :
        read (deltaCartan cR aNorm DA) 0 q = read (conjTrace TU) 0 q +
          read (conjTrace TV) 0 q + read (conjTrace TV) 0 q + read (conjTrace TW) 0 q := by
      let F₁ := conjTrace TU
      let F₂ := conjTrace TV
      let F₃ := conjTrace TW
      have hs₁ : Smooth F₁ := (trace_smooth TU hTU).1
      have hs₂ : Smooth F₂ := (trace_smooth TV hTV).1
      have hs₃ : Smooth F₃ := (trace_smooth TW hTW).1
      have h12 : Smooth (F₁ + F₂) := smooth_add E J F₁ F₂ hs₁ hs₂
      have h122 : Smooth (F₁ + F₂ + F₂) := smooth_add E J (F₁+F₂) F₂ h12 hs₂
      have read_add (F G : Tensor 0) (hF : Smooth F) (hG : Smooth G) :
          read (F + G) 0 q = read F 0 q + read G 0 q :=
        congrFun (weightedJet_add E J g Aref Dref F G hF hG 0) q
      rw [heq]
      change read (F₁ + F₂ + F₂ + F₃) 0 q = read F₁ 0 q + read F₂ 0 q + read F₂ 0 q + read F₃ 0 q
      rw [read_add _ _ h122 hs₃, read_add _ _ h12 hs₂, read_add _ _ hs₁ hs₂]
    let u := pairSlot z true a
    let v := pairSlot z false a
    let w := tripleSlot z a a
    have hSlot :
        (P₁ a + P₂ a a).val.ofLp 0 = u + v + v + w := by
      let projZ : Jets 0 h →L[ℝ] LZ z.val := PiLp.proj 2 (fun j => LZ j.val) z
      change projZ (pairAll true a + pairAll false a + pairAll false a + tripleAll a a) = _
      have hUproj : projZ (pairAll true a) = u := pairAll_slot z true a
      have hVproj : projZ (pairAll false a) = v := pairAll_slot z false a
      have hWproj : projZ (tripleAll a a) = w := tripleAll_slot z a a
      simp only [map_add, hUproj, hVproj, hWproj]
    change (fun q : P => (P₁ a + P₂ a a).val.ofLp 0 q) =ᵐ[μ] read (deltaCartan cR aNorm DA) 0
    rw [hSlot]
    filter_upwards [hU,hV,hW,Lp.coeFn_add u v,Lp.coeFn_add (u+v) v,
      Lp.coeFn_add (u+v+v) w] with q hu hv hw huv huvv htotal
    rw [hSum q]
    simp only [Pi.add_apply] at huv huvv htotal
    rw [htotal, huvv, huv]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hu hv) hv) hw
  run_tac liftM (recordBoundary "BOTH_ORIGINAL_CORE_AND_ARBITRARY_SMOOTH_ZEROTH_READ_CLAUSES")

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_literal_bounded_cartan_argument_gives_the_higher_native_connection_difference_column

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn
