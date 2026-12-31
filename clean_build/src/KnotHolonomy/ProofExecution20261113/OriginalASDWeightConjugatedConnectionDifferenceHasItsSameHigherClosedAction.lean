import KnotHolonomy.ProofExecution20261113.OriginalASDNativeConnectionJetProductsIncludeTheirHighestOrderTerm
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction

universe u

set_option backward.isDefEq.respectTransparency false

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1496:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ae0cf48b60f6_B1496_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

open KnotHolonomy.Dots.Development.GaugeGeometry
open private core_add jetMap_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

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

private def post₃ (L : V →L[ℝ] W) (B : X →L[ℝ] Y →L[ℝ] U →L[ℝ] V) :
    X →L[ℝ] Y →L[ℝ] U →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ Y (U →L[ℝ] V) (U →L[ℝ] W)
    (ContinuousLinearMap.compL ℝ U V W L)).comp B

@[simp] private theorem post₂_apply (L : V →L[ℝ] W) (B : X →L[ℝ] U →L[ℝ] V) (x : X) (u : U) :
    post₂ L B x u = L (B x u) := rfl

@[simp] private theorem post₃_apply (L : V →L[ℝ] W)
    (B : X →L[ℝ] Y →L[ℝ] U →L[ℝ] V) (x : X) (y : Y) (u : U) :
    post₃ L B x y u = L (B x y u) := rfl

set_option linter.style.haveILetI false in
private theorem norm_trilinear (T : X →L[ℝ] Y →L[ℝ] U →L[ℝ] V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (y : Y) (u : U), ‖T x y u‖ ≤ C * ‖x‖ * ‖y‖ * ‖u‖ := by
  letI : SeminormedAddCommGroup (U →L[ℝ] V) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (U →L[ℝ] V) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (Y →L[ℝ] U →L[ℝ] V) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (Y →L[ℝ] U →L[ℝ] V) := ContinuousLinearMap.toNormedSpace
  refine ⟨‖T‖, norm_nonneg _, fun x y u => ((T x).le_opNorm₂ y u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg y)) (norm_nonneg u)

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

private def restrict₃ (S : Submodule ℝ V) (B : X →L[ℝ] Y →L[ℝ] U →L[ℝ] V)
    (h : ∀ x y u, B x y u ∈ S) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y u, ‖B x y u‖ ≤ C * ‖x‖ * ‖y‖ * ‖u‖) :
    X →L[ℝ] Y →L[ℝ] U →L[ℝ] S := by
  letI : SeminormedAddCommGroup (U →L[ℝ] S) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (U →L[ℝ] S) := ContinuousLinearMap.toNormedSpace
  let f (x : X) (y : Y) : U →L[ℝ] S := (B x y).codRestrict S (h x y)
  let F : X →ₗ[ℝ] Y →ₗ[ℝ] U →L[ℝ] S :=
    LinearMap.mk₂ ℝ f
      (by intro x z y; ext u; simp [f])
      (by intro c x y; ext u; simp [f])
      (by intro x y z; ext u; simp [f])
      (by intro c x y; ext u; simp [f])
  exact F.mkContinuous₂ C (fun x y => by
    change ‖f x y‖ ≤ C * ‖x‖ * ‖y‖
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    exact hBound x y)

@[simp] private theorem restrict₂_apply (S : Submodule ℝ V) (B : X →L[ℝ] U →L[ℝ] V)
    (h : ∀ x u, B x u ∈ S) (x : X) (u : U) :
    ((restrict₂ S B h x u : S) : V) = B x u := rfl

@[simp] private theorem restrict₃_apply (S : Submodule ℝ V) (B : X →L[ℝ] Y →L[ℝ] U →L[ℝ] V)
    (h : ∀ x y u, B x y u ∈ S) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x y u, ‖B x y u‖ ≤ C * ‖x‖ * ‖y‖ * ‖u‖)
    (x : X) (y : Y) (u : U) :
    ((restrict₃ S B h C hC hBound x y u : S) : V) = B x y u := rfl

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

private theorem range₃ (S : Submodule ℝ V) (hS : IsClosed (S : Set V))
    (B : X →L[ℝ] X →L[ℝ] U →L[ℝ] V) {A : Type*} {D : Type*}
    (f : A → X) (g : D → U) (hf : DenseRange f) (hg : DenseRange g)
    (h : ∀ a b d, B (f a) (f b) (g d) ∈ S) : ∀ x y u, B x y u ∈ S := by
  intro x y u
  have hfirst (a : A) : B (f a) y u ∈ S := range₂ S hS (B (f a)) f g hf hg (h a) y u
  let atY := (ContinuousLinearMap.apply ℝ (U →L[ℝ] V) y).comp B
  exact (hS.preimage (((ContinuousLinearMap.apply ℝ V u).comp atY)).continuous).closure_subset_iff.mpr (by
    rintro _ ⟨a, rfl⟩
    exact hfirst a) (hf x)

private theorem assemble_bounded_native_return
    (S : Submodule ℝ V) (L R : X →L[ℝ] U →L[ℝ] V)
    (T : X →L[ℝ] X →L[ℝ] U →L[ℝ] V)
    (hL : ∀ a u, L a u ∈ S) (hR : ∀ a u, R a u ∈ S)
    (hT : ∀ a b u, T a b u ∈ S) :
    ∃ (C : ℝ) (P₁ : X →L[ℝ] U →L[ℝ] S) (P₂ : X →L[ℝ] X →L[ℝ] U →L[ℝ] S),
      0 < C ∧
      (∀ (a b : X) (u : U),
        ‖P₁ a u‖ ≤ C * ‖a‖ * ‖u‖ ∧ ‖P₂ a b u‖ ≤ C * ‖a‖ * ‖b‖ * ‖u‖) ∧
      (∀ (a : X) (u : U), (P₁ a u).val = L a u + R a u + R a u) ∧
      (∀ (a b : X) (u : U), (P₂ a b u).val = T a b u) := by
  let B := L + R + R
  have hB (a : X) (u : U) : B a u ∈ S :=
    S.add_mem (S.add_mem (hL a u) (hR a u)) (hR a u)
  obtain ⟨D,hD,hBound⟩ := norm_trilinear T
  let P₁ := restrict₂ S B hB
  let P₂ := restrict₃ S T hT D hD hBound
  let C := ‖B‖ + D + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : ‖B‖ ≤ C := by dsimp [C]; linarith
  have hC₂ : D ≤ C := by dsimp [C]; linarith [norm_nonneg B]
  refine ⟨C,P₁,P₂,hC,?_,fun _ _ => rfl,fun _ _ _ => rfl⟩
  intro a b u
  constructor
  · change ‖B a u‖ ≤ _
    exact (B.le_opNorm₂ a u).trans (by gcongr)
  · change ‖T a b u‖ ≤ _
    exact (hBound a b u).trans (by gcongr)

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

private structure PairAtom (P : Type*) [MeasurableSpace P] (s : ℕ) where
  a : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 1 j)
  u : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 0 j)
  order : a.1 + u.1 ≤ s
  coefficient : BoundedCoefficient P

private structure TripleAtom (P : Type*) [MeasurableSpace P] (s : ℕ) where
  a : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 1 j)
  b : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 1 j)
  u : Σ j : ℕ, DirectionWord (CovariantSobolev.tensorRank 0 j)
  order : a.1 + b.1 + u.1 + 1 ≤ s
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

private theorem trilinear_lists {A C D F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F) (as : List A) (cs : List C) (ds : List D)
    (x : A → F) (y : C → F) (z : D → F) :
    B (as.map x).sum (B (cs.map y).sum (ds.map z).sum) =
      (as.map (fun a => (cs.map (fun c =>
        (ds.map (fun d => B (x a) (B (y c) (z d)))).sum)).sum)).sum := by
  rw [bilinear_lists B cs ds y z, bilinear_lists B as cs x]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw [map_list_sum, List.map_map]
  rfl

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


private def ClosedAction {X U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (captures : (X →L[ℝ] U →L[ℝ] V) →
      (X →L[ℝ] X →L[ℝ] U →L[ℝ] V) → Prop) : Prop :=
  ∃ (C : ℝ) (P₁ : X →L[ℝ] U →L[ℝ] V) (P₂ : X →L[ℝ] X →L[ℝ] U →L[ℝ] V),
    0 < C ∧ (∀ (a b : X) (u : U),
      ‖P₁ a u‖ ≤ C * ‖a‖ * ‖u‖ ∧ ‖P₂ a b u‖ ≤ C * ‖a‖ * ‖b‖ * ‖u‖) ∧
    captures P₁ P₂

private theorem finish_bounded_native_action
    {X U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (L R : X →L[ℝ] U →L[ℝ] V)
    (T : X →L[ℝ] X →L[ℝ] U →L[ℝ] V)
    (hL : ∀ a u, L a u ∈ S) (hR : ∀ a u, R a u ∈ S)
    (hT : ∀ a b u, T a b u ∈ S)
    {captures : (X →L[ℝ] U →L[ℝ] S) →
      (X →L[ℝ] X →L[ℝ] U →L[ℝ] S) → Prop}
    (hCapture : ∀ (P₁ : X →L[ℝ] U →L[ℝ] S) (P₂ : X →L[ℝ] X →L[ℝ] U →L[ℝ] S),
      (∀ a u, (P₁ a u).val = L a u + R a u + R a u) →
      (∀ a b u, (P₂ a b u).val = T a b u) → captures P₁ P₂) :
    ClosedAction (X := X) (U := U) (V := S) captures := by
  obtain ⟨C,P₁,P₂,hC,hBounds,hP₁,hP₂⟩ := assemble_bounded_native_return S L R T hL hR hT
  exact ⟨C,P₁,P₂,hC,hBounds,hCapture P₁ P₂ hP₁ hP₂⟩

private theorem combine_native_core_terms
    {T F A Y : Type*} [Add A] [Add Y]
    (read : F → A) (jet : F → Y) (trace : T → A) (addCore : F → F → F)
    (hReadAdd : ∀ x y, read (addCore x y) = read x + read y)
    (hJetAdd : ∀ x y, jet (addCore x y) = jet x + jet y)
    (U V W : T → Prop) (yu yv yw y : Y) (δ : A)
    (hδ : ∀ t₁ t₂ t₃, U t₁ → V t₂ → W t₃ →
      trace t₁ + trace t₂ + trace t₂ + trace t₃ = δ)
    (hSum : y = yu + yv + yv + yw)
    (hU : ∃ (t : T) (f : F), U t ∧ read f = trace t ∧ yu = jet f)
    (hV : ∃ (t : T) (f : F), V t ∧ read f = trace t ∧ yv = jet f)
    (hW : ∃ (t : T) (f : F), W t ∧ read f = trace t ∧ yw = jet f) :
    ∃ f : F, read f = δ ∧ y = jet f := by
  obtain ⟨tu,fu,hu,htu,hju⟩ := hU
  obtain ⟨tv,fv,hv,htv,hjv⟩ := hV
  obtain ⟨tw,fw,hw,htw,hjw⟩ := hW
  refine ⟨addCore (addCore (addCore fu fv) fv) fw,?_,?_⟩
  · rw [hReadAdd,hReadAdd,hReadAdd,htu,htv,htw]
    exact hδ tu tv tw hu hv hw
  · rw [hSum,hju,hjv,hjw,hJetAdd,hJetAdd,hJetAdd]

run_cmd recordBoundary "OPAQUE_TYPED_CORE_AND_BOUNDED_RETURN_ASSEMBLERS"

private theorem eval_negative_list_sum {A I : Type*} [Fintype I]
    (xs : List A) (f : A → EuclideanSpace ℝ I) (i : I) :
    (-(xs.map f).sum : EuclideanSpace ℝ I) i = -(xs.map fun a => f a i).sum := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : I => ℝ) i
  change L (-(xs.map f).sum) = _
  rw [map_neg, map_list_sum, List.map_map]
  rfl


section MaskedSums

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
  {I A X U Y : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private abbrev CoordLp (I P : Type*) [Fintype I] [MeasurableSpace P] (μ : Measure P) :=
  Lp (EuclideanSpace ℝ I) 2 μ

private theorem masked_negList_read (terms : I → List A)
    (M : I → A → CoordLp I P μ) (v : I → A → P → ℝ)
    (read : P → EuclideanSpace ℝ I)
    (hRead : ∀ i a, a ∈ terms i → (fun q => M i a q i) =ᵐ[μ] v i a)
    (hValue : ∀ q i, -(((terms i).map (fun a => v i a q)).sum) = read q i) :
    (fun q => (∑ i, ((mask i).compLpL 2 μ) (-(((terms i).map (M i)).sum))) q) =ᵐ[μ] read := by
  apply assembled_read
  intro i
  let sm := ((terms i).map (M i)).sum
  filter_upwards [Lp.coeFn_neg sm, lp_read_list_coord (terms i) (M i) i (v i) (hRead i)]
    with q hNeg hSum
  change (-sm) q i = read q i
  have hCoord : (-sm) q i = -(sm q i) :=
    congrArg (fun a : EuclideanSpace ℝ I => a i) hNeg
  rw [hCoord, hSum]
  exact hValue q i

private def masked_negList₂ (terms : I → List A)
    (M : I → A → X →L[ℝ] U →L[ℝ] CoordLp I P μ) :
    X →L[ℝ] U →L[ℝ] CoordLp I P μ :=
  ∑ i, post₂ ((mask i).compLpL 2 μ) (-(((terms i).map (M i)).sum))

local instance topInnerSeminormed : SeminormedAddCommGroup (U →L[ℝ] CoordLp I P μ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

local instance topInnerNormed : NormedSpace ℝ (U →L[ℝ] CoordLp I P μ) :=
  ContinuousLinearMap.toNormedSpace

local instance topMiddleSeminormed :
    SeminormedAddCommGroup (Y →L[ℝ] U →L[ℝ] CoordLp I P μ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

local instance topMiddleNormed : NormedSpace ℝ (Y →L[ℝ] U →L[ℝ] CoordLp I P μ) :=
  ContinuousLinearMap.toNormedSpace

private def masked_negList₃ (terms : I → List A)
    (M : I → A → X →L[ℝ] Y →L[ℝ] U →L[ℝ] CoordLp I P μ) :
    X →L[ℝ] Y →L[ℝ] U →L[ℝ] CoordLp I P μ :=
  ∑ i, post₃ ((mask i).compLpL 2 μ) (-(((terms i).map (M i)).sum))

private theorem masked_negList₂_read (terms : I → List A)
    (M : I → A → X →L[ℝ] U →L[ℝ] CoordLp I P μ) (x : X) (u : U)
    (v : I → A → P → ℝ) (read : P → EuclideanSpace ℝ I)
    (hRead : ∀ i a, a ∈ terms i → (fun q => M i a x u q i) =ᵐ[μ] v i a)
    (hValue : ∀ q i, -(((terms i).map (fun a => v i a q)).sum) = read q i) :
    (fun q => masked_negList₂ terms M x u q) =ᵐ[μ] read := by
  have hEval (i : I) : (-(((terms i).map (M i)).sum)) x u =
      -(((terms i).map (fun a => M i a x u)).sum) := by
    let ev := (ContinuousLinearMap.apply ℝ (CoordLp I P μ) u).comp
      (ContinuousLinearMap.apply ℝ (U →L[ℝ] CoordLp I P μ) x)
    change ev (-(((terms i).map (M i)).sum)) = _
    rw [map_neg, map_list_sum, List.map_map]
    rfl
  simp only [masked_negList₂, _root_.sum_apply, post₂_apply, hEval]
  exact masked_negList_read terms (fun i a => M i a x u) v read hRead hValue

private theorem masked_negList₃_read (terms : I → List A)
    (M : I → A → X →L[ℝ] Y →L[ℝ] U →L[ℝ] CoordLp I P μ) (x : X) (y : Y) (u : U)
    (v : I → A → P → ℝ) (read : P → EuclideanSpace ℝ I)
    (hRead : ∀ i a, a ∈ terms i → (fun q => M i a x y u q i) =ᵐ[μ] v i a)
    (hValue : ∀ q i, -(((terms i).map (fun a => v i a q)).sum) = read q i) :
    (fun q => masked_negList₃ terms M x y u q) =ᵐ[μ] read := by
  have hEval (i : I) : (-(((terms i).map (M i)).sum)) x y u =
      -(((terms i).map (fun a => M i a x y u)).sum) := by
    let ev := (ContinuousLinearMap.apply ℝ (CoordLp I P μ) u).comp
      ((ContinuousLinearMap.apply ℝ (U →L[ℝ] CoordLp I P μ) y).comp
        (ContinuousLinearMap.apply ℝ (Y →L[ℝ] U →L[ℝ] CoordLp I P μ) x))
    change ev (-(((terms i).map (M i)).sum)) = _
    rw [map_neg, map_list_sum, List.map_map]
    rfl
  simp only [masked_negList₃, _root_.sum_apply, post₃_apply, hEval]
  exact masked_negList_read terms (fun i a => M i a x y u) v read hRead hValue

end MaskedSums

run_cmd recordBoundary "OPAQUE_FINITE_NEGATED_MEASURED_SLOT_ASSEMBLY"


set_option linter.style.haveILetI false in
private theorem native_delta_from_actual_diagonals :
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
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
  let Orb := fun (r : ℕ) (T : Tensor r) => ASDAdjoint.OrbifoldSmoothTensor E S.atlas r T;
  ∀ (a : Tensor 1), CovariantSobolev.SmoothTensor ad a → Orb 1 a →
    let A := ASDAdjoint.addToConnection E Aref a;
    ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A),
      ∀ (u : Tensor 0), CovariantSobolev.SmoothTensor ad u → Orb 0 u →
        ∀ (TU TV TW : Tensor 2),
          (∀ (q : P) (x : Tan q), TU q ![x,x] =
            Br q (CovariantSobolev.jetAt ad g Dref.val a 1 q ![x,x]) (u q noDirections)) →
          (∀ (q : P) (x : Tan q), TV q ![x,x] =
            Br q (a q ![x]) (CovariantSobolev.jetAt ad g Dref.val u 1 q ![x])) →
          (∀ (q : P) (x : Tan q), TW q ![x,x] =
            Br q (a q ![x]) (Br q (a q ![x]) (u q noDirections))) →
          ∀ invWeight : P → ℝ,
            let tr := fun (T : Tensor 2) (q : P) => invWeight q • originalScalarMetricTrace E g T q;
            tr TU + tr TV + tr TV + tr TW =
              fun q => invWeight q •
                (scalarNativeDeltaCore E J g A DA u q - scalarNativeDeltaCore E J g Aref Dref u q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  intro E J g Aref Dref ad hGeom Tan Tensor Br Orb a ha haOrb A DA u hu huOrb TU TV TW hTU hTV hTW invWeight tr
  have hUnweighted :
      scalarNativeDeltaCore E J g A DA u - scalarNativeDeltaCore E J g Aref Dref u =
        fun q => originalScalarMetricTrace E g TU q + originalScalarMetricTrace E g TV q +
          originalScalarMetricTrace E g TV q + originalScalarMetricTrace E g TW q := by
    obtain ⟨bb, U, V, W, _, _, _, _, _, _, _, _, hb, hUVW, _, _, _, hΔ⟩ :=
      OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors.the_actual_native_scalar_hessian_and_laplacian_differences_use_the_same_four_bracket_terms
        S hGeom a ha haOrb DA u hu huOrb
    let frame := CovariantSobolev.metricFrame g
    let H : Tensor 2 := fun x => U x + V x + (V x).domDomCongr (Equiv.swap (0 : Fin 2) 1) + W x
    rw [hΔ]
    funext q
    apply ContinuousMultilinearMap.ext
    intro z
    have he : z = (noDirections : Fin 0 → Tan q) := Subsingleton.elim _ _
    subst z
    let vv (i : Fin 4) : Fin 2 → Tan q := ![frame q i, frame q i]
    have hn : (0 : Fin 0 → Tan q) = noDirections := Subsingleton.elim _ _
    have hTU' (i : Fin 4) : TU q (vv i) = U q (vv i) := by
      have hU := (hUVW q (frame q i) (frame q i)).1
      rw [hn] at hU
      exact (hTU q (frame q i)).trans hU.symm
    have hTV' (i : Fin 4) : TV q (vv i) = V q (vv i) := by
      exact (hTV q (frame q i)).trans (hUVW q (frame q i) (frame q i)).2.1.symm
    have hTW' (i : Fin 4) : TW q (vv i) = W q (vv i) := by
      have hvb := hb q (frame q i)
      rw [hn] at hvb
      have hW := (hUVW q (frame q i) (frame q i)).2.2
      rw [hvb] at hW
      exact (hTW q (frame q i)).trans hW.symm
    have hSwap (i : Fin 4) : (fun j => vv i (Equiv.swap (0 : Fin 2) 1 j)) = vv i := by
      funext j
      fin_cases j <;> simp [vv]
    let Tr := originalScalarMetricTrace E g
    change Tr H q noDirections = (Tr TU q + Tr TV q + Tr TV q + Tr TW q) noDirections
    have htrace (T : Tensor 2) : Tr T q noDirections = -(∑ i : Fin 4, T q (vv i)) := rfl
    have hH (i : Fin 4) : H q (vv i) =
        U q (vv i) + V q (vv i) + V q (vv i) + W q (vv i) := by
      have hVdiag : ((V q).domDomCongr (Equiv.swap (0 : Fin 2) 1)) (vv i) = V q (vv i) :=
        congrArg (V q) (hSwap i)
      change U q (vv i) + V q (vv i) +
        ((V q).domDomCongr (Equiv.swap (0 : Fin 2) 1)) (vv i) + W q (vv i) = _
      exact congrArg (fun z => U q (vv i) + V q (vv i) + z + W q (vv i)) hVdiag
    simp only [add_apply, htrace, hTU', hTV', hTW', hH, Finset.sum_add_distrib, neg_add]
  funext q
  let trace := originalScalarMetricTrace E g
  change invWeight q • trace TU q + invWeight q • trace TV q +
    invWeight q • trace TV q + invWeight q • trace TW q =
      invWeight q • (scalarNativeDeltaCore E J g A DA u q - scalarNativeDeltaCore E J g Aref Dref u q)
  calc
    _ = invWeight q • (trace TU q + trace TV q + trace TV q + trace TW q) := by simp only [smul_add]
    _ = _ := congrArg (fun x : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q)
      (ASDAdjoint.Fiber E q) => invWeight q • x) (congrFun hUnweighted q).symm


run_cmd recordBoundary "ACTUAL_PARENT_B1491_DIAGONAL_TRACE_IN_SMALL_NATIVE_CONTEXT"

set_option maxHeartbeats 34000000 in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_weight_conjugated_native_connection_difference_has_the_same_closed_higher_action :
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
    let s := S.order;
    let k := s+1;
    let h := s-1;
    let wts := fun (p : ℕ) (a : Tensor p) (q : P) => S.weight q • a q;
    ∀ (q₀ : P) (XA : Submodule ℝ (Jets 1 s))
      (XU : Submodule ℝ (Jets 0 k)) (Y : Submodule ℝ (Jets 0 h)),
      (XA : Set (Jets 1 s)) = Native 1 s →
      (XU : Set (Jets 0 k)) = Native 0 k →
      (Y : Set (Jets 0 h)) = Native 0 h →
      ∃ (C : ℝ) (P₁ : XA →L[ℝ] XU →L[ℝ] Y) (P₂ : XA →L[ℝ] XA →L[ℝ] XU →L[ℝ] Y),
        0 < C ∧
        (∀ (a b : XA) (u : XU),
          ‖P₁ a u‖ ≤ C * ‖a‖ * ‖u‖ ∧ ‖P₂ a b u‖ ≤ C * ‖a‖ * ‖b‖ * ‖u‖) ∧
        ∀ (ac : Core 1 s) (uc : Core 0 k) (a : XA) (u : XU),
          a.val = jet 1 s ac → u.val = jet 0 k uc →
          let α := wts 1 ac.val.val;
          let v := wts 0 uc.val.val;
          let A := ASDAdjoint.addToConnection E Aref α;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J A,
            ∃ f : Core 0 h,
              f.val.val = (fun q : P => (S.weight q)⁻¹ •
                (scalarNativeDeltaCore E J g A DA v q - scalarNativeDeltaCore E J g Aref Dref v q)) ∧
              (P₁ a u + P₂ a a u).val = jet 0 h f := by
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
  have weightData :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hFrame reducible hWeight region hRegionOpen hRegion
  let hw := Classical.choose weightData
  have weightTail := Classical.choose_spec weightData
  let hwi := Classical.choose weightTail
  have hMeasured := Classical.choose_spec weightTail
  run_tac liftM (recordBoundary "PARENT_NORMALIZED_WEIGHT_BOUNDS")
  have hData : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible S.delta S.weight := hWeight
  have hRes : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) reducible S.delta S.weight := hData.1
  have hPos : ∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1 := hRes.2.1
  have hWorb : ASDDomains.OrbifoldScalar S.bundle S.atlas S.weight :=
    (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
      S hWeight).2
  have hIorb : ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q : P => (S.weight q)⁻¹) :=
    same_full_positive_lift_supplies_the_same_inverse_weight S hData.2
  run_tac liftM (recordBoundary "DIRECT_ORIGINAL_FULL_AXIS_WEIGHT_WITNESSES")
  intro E J g Aref Dref μ Tensor Jets Native Core jet s k h wts q₀ XA XU Y hXA hXU hY
  have hPairData :=
    OriginalASDNativeConnectionJetProductsIncludeTheirHighestOrderTerm.the_actual_higher_connection_and_scalar_jet_products_are_bounded_including_the_highest_connection_slot
      S hGeom q₀ XA XU hXA hXU
  have hjPair := (Classical.choose_spec hPairData).2
  run_tac liftM (recordBoundary "PARENT_NATIVE_MEASURED_PAIR")
  have hjTriple :=
    OriginalASDThreeNativeJetsHaveTheirActualBoundedCubicProduct.the_actual_two_connection_slots_and_scalar_slot_have_the_same_bounded_cubic_product
      S hGeom q₀ XA XU hXA hXU
  run_tac liftM (recordBoundary "PARENT_NATIVE_MEASURED_TRIPLE")
  have bracketData :=
    OriginalASDFixedCFCBracketContractionsActOnTheActualNativeSlots.the_original_native_bracket_has_its_fixed_bilinear_and_nested_trilinear_slot_contractions S
  have hCFBr := bracketData.1
  have hPairModel := bracketData.2.1
  have hTripleModel := bracketData.2.2
  run_tac liftM (recordBoundary "SAME_WEIGHT_READS_AND_BOUNDED_NATIVE_PRODUCTS")
  change ClosedAction (X := XA) (U := XU) (V := Y) (fun P₁ P₂ =>
    ∀ (ac : Core 1 s) (uc : Core 0 k) (a : XA) (u : XU),
      a.val = jet 1 s ac → u.val = jet 0 k uc →
      let α := wts 1 ac.val.val
      let v := wts 0 uc.val.val
      let A := ASDAdjoint.addToConnection E Aref α
      ∀ DA : ASDAdjoint.NativeAdjointConnection E J A,
        ∃ f : Core 0 h,
          f.val.val = (fun q : P => (S.weight q)⁻¹ •
            (scalarNativeDeltaCore E J g A DA v q - scalarNativeDeltaCore E J g Aref Dref v q)) ∧
          (P₁ a u + P₂ a a u).val = jet 0 h f)
  run_tac liftM (recordBoundary "PUBLIC_TYPE_AND_NATIVE_BINDERS")
  let ad := ASDAdjoint.AdjointModel
  let r := ASDDomains.coefficientDimension
  let basis := ASDDomains.coefficientBasis
  let Z (p j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p j
  let I (p j : ℕ) := CovariantSobolev.JetIndex (n := 4) (r := r) p j
  let weight := S.weight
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
      (hT : Smooth T) (hU : Smooth U) (hTo : Orb p T) (hUo : Orb m U) :
      ∃ C : Tensor (p+m), Smooth C ∧ Orb (p+m) C ∧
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
    refine ⟨C, hC, hCo hTo hUo, ?_, ?_⟩
    · intro q v w
      have hh := hJet q 0 noDirections v w
      change Jet C 0 q (pack (p+m) 0 noDirections (Fin.append v w)) =
        Br q (Jet T 0 q (pack p 0 noDirections v)) (Jet U 0 q (pack m 0 noDirections w)) + 0 at hh
      simpa only [add_zero, pack_zero, hJetZero] using hh
    · intro j q d v w
      exact (hJet q j d v w).trans (list_split_sum d (fun n m' da du =>
        Br q (Jet T n q (pack p n da v)) (Jet U m' q (pack m m' du w))))
  run_tac liftM (recordBoundary "ACTUAL_ORDERED_SCALAR_AND_BRACKET_LEIBNIZ")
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
  let LZ (j : ℕ) := Lp (Z 0 j) 2 μ
  have multiplier (j : ℕ) (c : BoundedCoefficient P) :
      ∃ L : LZ j →L[ℝ] LZ j, ∀ x : LZ j,
        (fun q => L x q) =ᵐ[μ] (fun q => c.fn q • x q) := by
    obtain ⟨C, hC, hb⟩ := c.bounded
    obtain ⟨L, _, hL⟩ := bounded_real_scalar_L2_multiplier μ (F := Z 0 j) c.fn c.measurable C hC hb
    exact ⟨L,hL⟩
  choose mulL mulLAE using multiplier
  have two_term (n a u : ℕ) (hord : a+u ≤ s)
      (va : DirectionWord (CovariantSobolev.tensorRank 1 a))
      (vu : DirectionWord (CovariantSobolev.tensorRank 0 u)) (c : BoundedCoefficient P) :
      ∃ L : XA →L[ℝ] XU →L[ℝ] LZ n, ∀ (x : XA) (y : XU) (i : I 0 n),
        (fun q => L x y q i) =ᵐ[μ]
          fun q => c.fn q * B (slot 1 a va (x.val.ofLp ⟨a,by omega⟩ q))
            (slot 0 u vu (y.val.ofLp ⟨u,by dsimp [k]; omega⟩ q)) i.2 := by
    obtain ⟨b, hb⟩ := hPairModel 1 a 0 u 0 n (fun _ => va) (fun _ => vu)
    obtain ⟨_, _, hP⟩ := hjPair a u n hord
    obtain ⟨L,_,hL⟩ := hP b
    refine ⟨post₂ (mulL n c) L, ?_⟩
    intro x y i
    filter_upwards [mulLAE n c (L x y), hL x y] with q hq hv
    rw [post₂_apply, hq, hv, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c.fn q * ·) (hb _ _ i.1 i.2)
  choose term₂ term₂_ae using two_term
  have three_term (n a b u : ℕ) (hord : a+b+u+1 ≤ s)
      (va : DirectionWord (CovariantSobolev.tensorRank 1 a))
      (vb : DirectionWord (CovariantSobolev.tensorRank 1 b))
      (vu : DirectionWord (CovariantSobolev.tensorRank 0 u)) (c : BoundedCoefficient P) :
      ∃ L : XA →L[ℝ] XA →L[ℝ] XU →L[ℝ] LZ n, ∀ (x y : XA) (z : XU) (i : I 0 n),
        (fun q => L x y z q i) =ᵐ[μ]
          fun q => c.fn q * B (slot 1 a va (x.val.ofLp ⟨a,by omega⟩ q))
            (B (slot 1 b vb (y.val.ofLp ⟨b,by omega⟩ q))
              (slot 0 u vu (z.val.ofLp ⟨u,by dsimp [k]; omega⟩ q))) i.2 := by
    obtain ⟨t, M, hM, hTN, ht⟩ := hTripleModel 1 a 1 b 0 u 0 n
      (fun _ => va) (fun _ => vb) (fun _ => vu)
    obtain ⟨_, _, hP⟩ := hjTriple a b u n hord
    obtain ⟨L,_,hL⟩ := hP t M hM hTN
    refine ⟨post₃ (mulL n c) L, ?_⟩
    intro x y z i
    filter_upwards [mulLAE n c (L x y z), hL x y z] with q hq hv
    rw [post₃_apply, hq, hv, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c.fn q * ·) (ht _ _ _ i.1 i.2)
  choose term₃ term₃_ae using three_term
  run_tac liftM (recordBoundary "ACTUAL_CFC_PAIR_AND_ORDERED_TRIPLE_MEASURED_ATOMS")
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
  have trace_smooth (T : Tensor 2) (hT : Smooth T) (hTo : Orb 2 T) :
      Smooth (conjTrace T) ∧ Orb 0 (conjTrace T) := by
    obtain ⟨ht, hto, _, _⟩ :=
      OriginalASDActualMetricTraceCommutesWithHigherCovariantJets.the_same_original_metric_trace_of_a_native_two_tensor_commutes_with_every_covariant_jet
        S hGeom T hT
    exact ⟨original_smooth_scalar_mul_tensor E J invWeight hwi 0 (Tr T) ht,
      original_orbifold_scalar_mul_tensor E S.atlas invWeight hIorb 0 (Tr T) (hto hTo)⟩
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
  let scale0 := hScaleRead 0 (fun T hT j q d v => weighted_product_0 weight hw T hT j q d v)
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
  let pairAtoms (j : Fin (h+1)) (d : DirectionWord j.val) (derivativeOnA : Bool) :
      List (PairAtom P s) :=
    (splits j.val).flatMap (fun o =>
      (List.finRange 4).flatMap (fun i =>
        (splits (OrderedSplit.right o)).flatMap (fun t =>
          let ab := binInputs derivativeOnA t (rightDirections o d) i
          (splits ab.1.1).flatMap (fun z =>
            (splits ab.2.1).map (fun y =>
              let a := splitInput 1 ab.1 z
              let u := splitInput 0 ab.2 y
              { a := a
                u := u
                order := by
                  have ho := split_rank o
                  have ht := bin_sum derivativeOnA t (rightDirections o d) i
                  have hz := split_rank z
                  have hy := split_rank y
                  have hj := j.isLt
                  dsimp [h] at hj
                  change OrderedSplit.right z + OrderedSplit.right y ≤ s
                  dsimp only [ab] at hz hy
                  omega
                coefficient := (((weightAtom.mul (minusAtom _ (leftDirections o d))).mul
                    (splitWeight 1 ab.1 z)).mul (splitWeight 0 ab.2 y)) })))))
  let tripleAtoms (j : Fin (h+1)) (d : DirectionWord j.val) : List (TripleAtom P s) :=
    (splits j.val).flatMap (fun o =>
      (List.finRange 4).flatMap (fun i =>
        (splits (OrderedSplit.right o)).flatMap (fun t =>
          (splits (OrderedSplit.right t)).flatMap (fun v =>
            let ab := cubicInputs t v (rightDirections o d) i
            (splits ab.1.1).flatMap (fun z =>
              (splits ab.2.1.1).flatMap (fun y =>
                (splits ab.2.2.1).map (fun l =>
                  { a := splitInput 1 ab.1 z
                    b := splitInput 1 ab.2.1 y
                    u := splitInput 0 ab.2.2 l
                    order := by
                      have ho := split_rank o
                      have ht := cubic_sum t v (rightDirections o d) i
                      have hz := split_rank z
                      have hy := split_rank y
                      have hl := split_rank l
                      have hj := j.isLt
                      dsimp [h] at hj
                      change OrderedSplit.right z + OrderedSplit.right y + OrderedSplit.right l + 1 ≤ s
                      dsimp only [ab] at hz hy hl
                      omega
                    coefficient := (((((weightAtom.mul weightAtom).mul
                        (minusAtom _ (leftDirections o d))).mul (splitWeight 1 ab.1 z)).mul
                        (splitWeight 1 ab.2.1 y)).mul (splitWeight 0 ab.2.2 l)) })))))))
  let pairOp (j : ℕ) (t : PairAtom P s) :=
    term₂ j t.a.1 t.u.1 t.order t.a.2 t.u.2 t.coefficient
  let tripleOp (j : ℕ) (t : TripleAtom P s) :=
    term₃ j t.a.1 t.b.1 t.u.1 t.order t.a.2 t.b.2 t.u.2 t.coefficient
  let pairValue (t : PairAtom P s) (a : Tensor 1) (u : Tensor 0) (q : P) :=
    t.coefficient.fn q • B (Read 1 t.a a q) (Read 0 t.u u q)
  let tripleValue (t : TripleAtom P s) (a b : Tensor 1) (u : Tensor 0) (q : P) :=
    t.coefficient.fn q • B (Read 1 t.a a q) (B (Read 1 t.b b q) (Read 0 t.u u q))
  letI (n : ℕ) : SeminormedAddCommGroup (XU →L[ℝ] LZ n) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  letI (n : ℕ) : NormedSpace ℝ (XU →L[ℝ] LZ n) := ContinuousLinearMap.toNormedSpace
  letI (n : ℕ) : SeminormedAddCommGroup (XA →L[ℝ] XU →L[ℝ] LZ n) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  letI (n : ℕ) : NormedSpace ℝ (XA →L[ℝ] XU →L[ℝ] LZ n) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (XU →L[ℝ] Jets 0 h) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (XU →L[ℝ] Jets 0 h) := ContinuousLinearMap.toNormedSpace
  letI : SeminormedAddCommGroup (XA →L[ℝ] XU →L[ℝ] Jets 0 h) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  letI : NormedSpace ℝ (XA →L[ℝ] XU →L[ℝ] Jets 0 h) := ContinuousLinearMap.toNormedSpace
  let pairTerms (j : Fin (h+1)) (b : Bool) (idx : I 0 j.val) :=
    pairAtoms j (derivativeDirections 0 j.val idx.1) b
  let tripleTerms (j : Fin (h+1)) (idx : I 0 j.val) :=
    tripleAtoms j (derivativeDirections 0 j.val idx.1)
  let pairSlot (j : Fin (h+1)) (b : Bool) : XA →L[ℝ] XU →L[ℝ] LZ j.val :=
    masked_negList₂ (pairTerms j b) (fun _ t => pairOp j.val t)
  let tripleSlot (j : Fin (h+1)) : XA →L[ℝ] XA →L[ℝ] XU →L[ℝ] LZ j.val :=
    masked_negList₃ (tripleTerms j) (fun _ t => tripleOp j.val t)
  let pairAll (b : Bool) : XA →L[ℝ] XU →L[ℝ] Jets 0 h :=
    ∑ j : Fin (h+1), post₂ (insertLpSlot j) (pairSlot j b)
  let tripleAll : XA →L[ℝ] XA →L[ℝ] XU →L[ℝ] Jets 0 h :=
    ∑ j : Fin (h+1), post₃ (insertLpSlot j) (tripleSlot j)
  run_tac liftM (recordBoundary "SEPARATE_BILINEAR_AND_ORDERED_TRILINEAR_FINITE_OPERATORS")
  have smooth_weighted {p : ℕ} (T : Tensor p) (hT : Smooth T) : Smooth (wts p T) :=
    original_smooth_scalar_mul_tensor E J weight hw p T hT
  have orbifold_weighted {p : ℕ} (T : Tensor p) (hT : Orb p T) : Orb p (wts p T) :=
    original_orbifold_scalar_mul_tensor E S.atlas weight hWorb p T hT
  let pairRaw (b : Bool) (j : ℕ) (d : DirectionWord j) (i : Fin 4)
      (A : Tensor 1) (U : Tensor 0) (q : P) :=
    ((splits j).map fun t =>
      let ab := binInputs b t d i
      B (Read 1 ab.1 (wts 1 A) q) (Read 0 ab.2 (wts 0 U) q)).sum
  let cubicRaw (j : ℕ) (d : DirectionWord j) (i : Fin 4)
      (A C : Tensor 1) (U : Tensor 0) (q : P) :=
    ((splits j).map fun t =>
      ((splits (OrderedSplit.right t)).map fun v =>
        let ab := cubicInputs t v d i
        B (Read 1 ab.1 (wts 1 A) q)
          (B (Read 1 ab.2.1 (wts 1 C) q) (Read 0 ab.2.2 (wts 0 U) q))).sum).sum
  let traceRead (T : Tensor 2) (j : ℕ) (d : DirectionWord j) (i : Fin 4) (q : P) :=
    CF q (Jet T j q (Frame q (pack 2 j d (fun _ => i))))
  have hPairCore (b : Bool) (A : Tensor 1) (U : Tensor 0)
      (hA : Smooth A) (hU : Smooth U) (hAo : Orb 1 A) (hUo : Orb 0 U) :
      ∃ T : Tensor 2, Smooth T ∧ Orb 2 T ∧
        (∀ (q : P) (x y : Tan q), T q ![x,y] =
          if b then Br q (Jet (wts 1 A) 1 q ![x,y]) (wts 0 U q noDirections)
          else Br q (wts 1 A q ![x]) (Jet (wts 0 U) 1 q ![y])) ∧
        ∀ (j : ℕ) (d : DirectionWord j) (i : Fin 4) (q : P),
          traceRead T j d i q = pairRaw b j d i A U q := by
    let AW := wts 1 A
    let UW := wts 0 U
    have hAw := smooth_weighted A hA
    have hUw := smooth_weighted U hU
    have hAwo := orbifold_weighted A hAo
    have hUwo := orbifold_weighted U hUo
    cases b
    · obtain ⟨T, ht, hto, hVal, hJet⟩ :=
        bracket_product 1 1 AW (derive UW hUw) hAw (derive_smooth UW hUw)
          hAwo (derive_orbifold UW hUw hUwo)
      refine ⟨T, ht, hto, ?_, ?_⟩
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
          (derive_orbifold AW hAw hAwo) hUwo
      refine ⟨T, ht, hto, ?_, ?_⟩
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
      (hA : Smooth A) (hC : Smooth C) (hU : Smooth U)
      (hAo : Orb 1 A) (hCo : Orb 1 C) (hUo : Orb 0 U) :
      ∃ T : Tensor 2, Smooth T ∧ Orb 2 T ∧
        (∀ (q : P) (x y : Tan q), T q ![x,y] =
          Br q (wts 1 A q ![x]) (Br q (wts 1 C q ![y]) (wts 0 U q noDirections))) ∧
        ∀ (j : ℕ) (d : DirectionWord j) (i : Fin 4) (q : P),
          traceRead T j d i q = cubicRaw j d i A C U q := by
    let AW := wts 1 A
    let CW := wts 1 C
    let UW := wts 0 U
    obtain ⟨V, hv, hvo, hVval, hVjet⟩ :=
      bracket_product 1 0 CW UW (smooth_weighted C hC) (smooth_weighted U hU)
        (orbifold_weighted C hCo) (orbifold_weighted U hUo)
    obtain ⟨T, ht, hto, hTval, hTjet⟩ :=
      bracket_product 1 1 AW V (smooth_weighted A hA) hv (orbifold_weighted A hAo) hvo
    refine ⟨T, ht, hto, ?_, ?_⟩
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
  have pair_formula (b : Bool) (A : Tensor 1) (U : Tensor 0)
      (hA : Smooth A) (hU : Smooth U) (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = pairRaw b j d i A U q)
      (j : Fin (h+1)) (d : DirectionWord j.val) (q : P) :
      CF q (Jet (conjTrace T) j.val q (Frame q (scalarWord d))) =
        -((pairAtoms j d b).map (fun t => pairValue t A U q)).sum := by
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
    rw [scale1 ab.1 A hA q, scale0 ab.2 U hU q]
    simp only [map_smul, smul_apply, ← mul_smul]
    simp only [scaleRead]
    rw [bilinear_lists, list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    simp only [map_smul, smul_apply, ← mul_smul]
    dsimp [pairValue, BoundedCoefficient.mul, weightAtom, minusAtom, minus]
    congr 1
    ring
  have triple_formula (A C : Tensor 1) (U : Tensor 0)
      (hA : Smooth A) (hC : Smooth C) (hU : Smooth U)
      (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = cubicRaw j d i A C U q)
      (j : Fin (h+1)) (d : DirectionWord j.val) (q : P) :
      CF q (Jet (conjTrace T) j.val q (Frame q (scalarWord d))) =
        -((tripleAtoms j d).map (fun t => tripleValue t A C U q)).sum := by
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
    rw [scale1 ab.1 A hA q, scale1 ab.2.1 C hC q, scale0 ab.2.2 U hU q]
    simp only [map_smul, smul_apply, scaleRead, ← mul_smul]
    rw [trilinear_lists, list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [list_smul_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l _
    simp only [map_smul, smul_apply, ← mul_smul]
    dsimp [tripleValue, BoundedCoefficient.mul, weightAtom, minusAtom, minus]
    congr 1
    ring
  run_tac liftM (recordBoundary "NORMALIZED_WEIGHT_AND_ITS_SQUARE_WITH_THE_SAME_SIGNED_JET_VALUES")
  have pair_atom_core (j : ℕ) (t : PairAtom P s) (ac : Core 1 s) (uc : Core 0 k)
      (a : XA) (u : XU) (ha : a.val = jet 1 s ac) (hu : u.val = jet 0 k uc) (i : I 0 j) :
      (fun q => pairOp j t a u q i) =ᵐ[μ] fun q => pairValue t ac.val.val uc.val.val q i.2 := by
    have hta : t.a.1 < s+1 := by have ht := t.order; omega
    have htu : t.u.1 < k+1 := by have ht := t.order; dsimp [k]; omega
    filter_upwards [term₂_ae j t.a.1 t.u.1 t.order t.a.2 t.u.2 t.coefficient a u i,
      core_read 1 s ac ⟨t.a.1,hta⟩, core_read 0 k uc ⟨t.u.1,htu⟩] with q h₀ h₁ h₂
    rw [h₀, ha, hu, h₁, h₂]
    rfl
  have triple_atom_core (j : ℕ) (t : TripleAtom P s) (ac bc : Core 1 s) (uc : Core 0 k)
      (a b : XA) (u : XU) (ha : a.val = jet 1 s ac) (hb : b.val = jet 1 s bc)
      (hu : u.val = jet 0 k uc) (i : I 0 j) :
      (fun q => tripleOp j t a b u q i) =ᵐ[μ] fun q =>
        tripleValue t ac.val.val bc.val.val uc.val.val q i.2 := by
    have hta : t.a.1 < s+1 := by have ht := t.order; omega
    have htb : t.b.1 < s+1 := by have ht := t.order; omega
    have htu : t.u.1 < k+1 := by have ht := t.order; dsimp [k]; omega
    filter_upwards [term₃_ae j t.a.1 t.b.1 t.u.1 t.order t.a.2 t.b.2 t.u.2
      t.coefficient a b u i, core_read 1 s ac ⟨t.a.1,hta⟩,
      core_read 1 s bc ⟨t.b.1,htb⟩, core_read 0 k uc ⟨t.u.1,htu⟩] with q h₀ h₁ h₂ h₃
    rw [h₀, ha, hb, hu, h₁, h₂, h₃]
    rfl
  run_tac liftM (recordBoundary "ACTUAL_CORE_ATOM_READS")
  have read_output_frame (T : Tensor 0) (j : ℕ) (i : I 0 j) (q : P) :
      read T j q i = (CF q (Jet T j q
        (Frame q (scalarWord (derivativeDirections 0 j i.1))))) i.2 := by
    have hd : scalarWord (derivativeDirections 0 j i.1) = i.1 :=
      (congrArg (pack 0 j (derivativeDirections 0 j i.1))
        (Subsingleton.elim _ (originalDirections 0 j i.1))).trans (pack_eta 0 j i.1)
    rw [hd]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin r) => v i.2) (read_slot T j q i.1)
  have pairSlot_core (b : Bool) (ac : Core 1 s) (uc : Core 0 k)
      (a : XA) (u : XU) (ha : a.val = jet 1 s ac) (hu : u.val = jet 0 k uc)
      (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = pairRaw b j d i ac.val.val uc.val.val q)
      (j : Fin (h+1)) :
      (fun q => pairSlot j b a u q) =ᵐ[μ] read (conjTrace T) j.val := by
    let terms : I 0 j.val → List (PairAtom P s) := pairTerms j b
    let M (_ : I 0 j.val) (t : PairAtom P s) := pairOp j.val t
    let v (i : I 0 j.val) (t : PairAtom P s) (q : P) := pairValue t ac.val.val uc.val.val q i.2
    have hAE (i : I 0 j.val) (t : PairAtom P s) (_ : t ∈ terms i) :
        (fun q => M i t a u q i) =ᵐ[μ] v i t :=
      pair_atom_core j.val t ac uc a u ha hu i
    have hValue (q : P) (i : I 0 j.val) :
        -(((terms i).map (fun t => v i t q)).sum) = read (conjTrace T) j.val q i := by
      let d : DirectionWord j.val := derivativeDirections 0 j.val i.1
      have hv := pair_formula b ac.val.val uc.val.val ac.val.property.1 uc.val.property.1
        T hT hRaw j d q
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin r) => x i.2) hv
      rw [eval_negative_list_sum] at hi
      exact hi.symm.trans (read_output_frame (conjTrace T) j.val i q).symm
    exact masked_negList₂_read terms M a u v (read (conjTrace T) j.val) hAE hValue
  run_tac liftM (recordBoundary "ACTUAL_MASKED_PAIR_OUTPUT_COORDINATE_SUM")
  have tripleSlot_core (ac bc : Core 1 s) (uc : Core 0 k)
      (a b : XA) (u : XU) (ha : a.val = jet 1 s ac) (hb : b.val = jet 1 s bc)
      (hu : u.val = jet 0 k uc) (T : Tensor 2) (hT : Smooth T)
      (hRaw : ∀ j d i q, traceRead T j d i q = cubicRaw j d i ac.val.val bc.val.val uc.val.val q)
      (j : Fin (h+1)) :
      (fun q => tripleSlot j a b u q) =ᵐ[μ] read (conjTrace T) j.val := by
    let terms : I 0 j.val → List (TripleAtom P s) := tripleTerms j
    let M (_ : I 0 j.val) (t : TripleAtom P s) := tripleOp j.val t
    let v (i : I 0 j.val) (t : TripleAtom P s) (q : P) :=
      tripleValue t ac.val.val bc.val.val uc.val.val q i.2
    have hAE (i : I 0 j.val) (t : TripleAtom P s) (_ : t ∈ terms i) :
        (fun q => M i t a b u q i) =ᵐ[μ] v i t :=
      triple_atom_core j.val t ac bc uc a b u ha hb hu i
    have hValue (q : P) (i : I 0 j.val) :
        -(((terms i).map (fun t => v i t q)).sum) = read (conjTrace T) j.val q i := by
      let d : DirectionWord j.val := derivativeDirections 0 j.val i.1
      have hv := triple_formula ac.val.val bc.val.val uc.val.val ac.val.property.1 bc.val.property.1
        uc.val.property.1 T hT hRaw j d q
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin r) => x i.2) hv
      rw [eval_negative_list_sum] at hi
      exact hi.symm.trans (read_output_frame (conjTrace T) j.val i q).symm
    exact masked_negList₃_read terms M a b u v (read (conjTrace T) j.val) hAE hValue
  run_tac liftM (recordBoundary "ACTUAL_MASKED_TRIPLE_OUTPUT_COORDINATE_SUM")
  let PairValue (b : Bool) (α : Tensor 1) (v : Tensor 0) (T : Tensor 2) : Prop :=
    ∀ (q : P) (x y : Tan q), T q ![x,y] =
      if b then Br q (Jet α 1 q ![x,y]) (v q noDirections)
      else Br q (α q ![x]) (Jet v 1 q ![y])
  let TripleValue (α β : Tensor 1) (v : Tensor 0) (T : Tensor 2) : Prop :=
    ∀ (q : P) (x y : Tan q), T q ![x,y] =
      Br q (α q ![x]) (Br q (β q ![y]) (v q noDirections))
  have pair_core (b : Bool) (ac : Core 1 s) (uc : Core 0 k)
      (a : XA) (u : XU) (ha : a.val = jet 1 s ac) (hu : u.val = jet 0 k uc) :
      ∃ (T : Tensor 2) (f : Core 0 h),
        PairValue b (wts 1 ac.val.val) (wts 0 uc.val.val) T ∧
        f.val.val = conjTrace T ∧ pairAll b a u = jet 0 h f := by
    obtain ⟨T, hT, hTo, hPoint, hRaw⟩ := hPairCore b ac.val.val uc.val.val
      ac.val.property.1 uc.val.property.1 ac.property uc.property
    have hSlots := pairSlot_core b ac uc a u ha hu T hT hRaw
    obtain ⟨hs, ho⟩ := trace_smooth T hT hTo
    let f : Core 0 h := ⟨⟨conjTrace T, hs,
      fun j => (memLp_congr_ae (hSlots j)).1 (MeasureTheory.Lp.memLp (pairSlot j b a u))⟩,ho⟩
    refine ⟨T,f,hPoint,rfl,?_⟩
    apply PiLp.ext
    intro j
    have hh : (pairAll b a u).ofLp j = pairSlot j b a u := by
      simp only [pairAll, _root_.sum_apply, post₂_apply]
      exact dependent_slots_sum (fun j => pairSlot j b a u) j
    rw [hh]
    exact Lp.ext ((hSlots j).trans ((core_read 0 h f j).symm))
  have triple_core (ac bc : Core 1 s) (uc : Core 0 k)
      (a b : XA) (u : XU) (ha : a.val = jet 1 s ac) (hb : b.val = jet 1 s bc)
      (hu : u.val = jet 0 k uc) :
      ∃ (T : Tensor 2) (f : Core 0 h),
        TripleValue (wts 1 ac.val.val) (wts 1 bc.val.val) (wts 0 uc.val.val) T ∧
        f.val.val = conjTrace T ∧ tripleAll a b u = jet 0 h f := by
    obtain ⟨T, hT, hTo, hPoint, hRaw⟩ := hTripleCore ac.val.val bc.val.val uc.val.val
      ac.val.property.1 bc.val.property.1 uc.val.property.1 ac.property bc.property uc.property
    have hSlots := tripleSlot_core ac bc uc a b u ha hb hu T hT hRaw
    obtain ⟨hs, ho⟩ := trace_smooth T hT hTo
    let f : Core 0 h := ⟨⟨conjTrace T, hs,
      fun j => (memLp_congr_ae (hSlots j)).1 (MeasureTheory.Lp.memLp (tripleSlot j a b u))⟩,ho⟩
    refine ⟨T,f,hPoint,rfl,?_⟩
    apply PiLp.ext
    intro j
    have hh : (tripleAll a b u).ofLp j = tripleSlot j a b u := by
      simp only [tripleAll, _root_.sum_apply, post₃_apply]
      exact dependent_slots_sum (fun j => tripleSlot j a b u) j
    rw [hh]
    exact Lp.ext ((hSlots j).trans ((core_read 0 h f j).symm))
  run_tac liftM (recordBoundary "SAME_TWO_AND_THREE_SLOT_OPERATORS_ON_THE_REAL_ORBIFOLD_CORES")
  let incA (a : Core 1 s) : XA := ⟨jet 1 s a, by
    change jet 1 s a ∈ (XA : Set (Jets 1 s))
    rw [hXA]
    exact subset_closure ⟨a,rfl⟩⟩
  let incU (u : Core 0 k) : XU := ⟨jet 0 k u, by
    change jet 0 k u ∈ (XU : Set (Jets 0 k))
    rw [hXU]
    exact subset_closure ⟨u,rfl⟩⟩
  have dense_core (p n : ℕ) (X : Submodule ℝ (Jets p n))
      (hX : (X : Set (Jets p n)) = Native p n)
      (ι : Core p n → X) (hι : ∀ a, (ι a).val = jet p n a) : DenseRange ι := by
    intro z
    rw [closure_subtype]
    have hRange : Subtype.val '' Set.range ι = Set.range (jet p n) := by
      ext v
      constructor
      · rintro ⟨_, ⟨a,rfl⟩,rfl⟩
        exact ⟨a,(hι a).symm⟩
      · rintro ⟨a,rfl⟩
        exact ⟨ι a,⟨a,rfl⟩,hι a⟩
    rw [hRange]
    change z.val ∈ Native p n
    rw [← hX]
    exact z.property
  have dA := dense_core 1 s XA hXA incA (fun _ => rfl)
  have dU := dense_core 0 k XU hXU incU (fun _ => rfl)
  have closedY : IsClosed (Y : Set (Jets 0 h)) := by
    rw [hY]
    exact isClosed_closure
  have jet_in_Y (f : Core 0 h) : jet 0 h f ∈ Y := by
    change jet 0 h f ∈ (Y : Set (Jets 0 h))
    rw [hY]
    exact subset_closure ⟨f,rfl⟩
  have incA_val (a : Core 1 s) : (incA a).val = jet 1 s a := rfl
  have incU_val (u : Core 0 k) : (incU u).val = jet 0 k u := rfl
  have native_member {x : Jets 0 h} (f : Core 0 h) (hf : x = jet 0 h f) : x ∈ Y :=
    hf.symm ▸ jet_in_Y f
  have pair_range (kind : Bool) (a : Core 1 s) (u : Core 0 k) :
      pairAll kind (incA a) (incU u) ∈ Y := by
    let result := pair_core kind a u (incA a) (incU u) (incA_val a) (incU_val u)
    let resultCore := Classical.choose_spec result
    exact native_member (Classical.choose resultCore) (Classical.choose_spec resultCore).2.2
  have triple_range (a b : Core 1 s) (u : Core 0 k) :
      tripleAll (incA a) (incA b) (incU u) ∈ Y := by
    let result := triple_core a b u (incA a) (incA b) (incU u)
      (incA_val a) (incA_val b) (incU_val u)
    let resultCore := Classical.choose_spec result
    exact native_member (Classical.choose resultCore) (Classical.choose_spec resultCore).2.2
  have pair_in (kind : Bool) : ∀ a u, pairAll kind a u ∈ Y :=
    range₂ Y closedY (pairAll kind) incA incU dA dU (pair_range kind)
  have triple_in : ∀ a b u, tripleAll a b u ∈ Y :=
    range₃ Y closedY tripleAll incA incU dA dU triple_range
  run_tac liftM (recordBoundary "NATIVE_CORE_CLOSED_RANGE_WITNESSES")
  refine finish_bounded_native_action (X := XA) (U := XU) (V := Jets 0 h)
    Y (pairAll true) (pairAll false) tripleAll (pair_in true) (pair_in false) triple_in ?_
  run_tac liftM (recordBoundary "NATIVE_BOUNDED_ACTION_TYPED_CAPTURE")
  intro P₁ P₂ hP₁ hP₂ ac uc a u ha hu α v A DA
  let readCore (f : Core 0 h) : Tensor 0 := f.val.val
  let plusCore := core_add E J S.atlas g μ Aref Dref 0 h
  let δ : Tensor 0 := fun q : P => (S.weight q)⁻¹ •
    (scalarNativeDeltaCore E J g A DA v q - scalarNativeDeltaCore E J g Aref Dref v q)
  have hPhysical (TU TV TW : Tensor 2)
      (hTU : PairValue true α v TU) (hTV : PairValue false α v TV)
      (hTW : TripleValue α α v TW) :
      conjTrace TU + conjTrace TV + conjTrace TV + conjTrace TW = δ :=
    native_delta_from_actual_diagonals S hGeom α
      (smooth_weighted ac.val.val ac.val.property.1) (orbifold_weighted ac.val.val ac.property)
      DA v (smooth_weighted uc.val.val uc.val.property.1) (orbifold_weighted uc.val.val uc.property)
      TU TV TW
      (fun q x => by simpa only [ite_true] using hTU q x x)
      (fun q x => by simpa only [Bool.false_eq_true, ite_false] using hTV q x x)
      (fun q x => hTW q x x) invWeight
  run_tac liftM (recordBoundary "ACTUAL_WEIGHTED_DIAGONALS_IN_SMALL_TYPED_CONTEXT")
  have hValAdd (x y : Core 0 h) : readCore (plusCore x y) = readCore x + readCore y := rfl
  have hJetAdd (x y : Core 0 h) : jet 0 h (plusCore x y) = jet 0 h x + jet 0 h y :=
    jetMap_add E J S.atlas g μ Aref Dref 0 h x y
  have hOp : (P₁ a u + P₂ a a u).val =
      pairAll true a u + pairAll false a u + pairAll false a u + tripleAll a a u :=
    congrArg₂ (fun x y : Jets 0 h => x+y) (hP₁ a u) (hP₂ a a u)
  run_tac liftM (recordBoundary "THREE_EXACT_NATIVE_CORES_PASSED_TO_TYPED_ASSEMBLER")
  exact combine_native_core_terms (T := Tensor 2) (F := Core 0 h) (A := Tensor 0) (Y := Jets 0 h)
    readCore (jet 0 h) conjTrace plusCore hValAdd hJetAdd
    (PairValue true α v) (PairValue false α v) (TripleValue α α v)
    (pairAll true a u) (pairAll false a u) (tripleAll a a u)
    (P₁ a u + P₂ a a u).val δ hPhysical hOp
    (pair_core true ac uc a u ha hu)
    (pair_core false ac uc a u ha hu)
    (triple_core ac ac uc a a u ha ha hu)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_weight_conjugated_native_connection_difference_has_the_same_closed_higher_action

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
