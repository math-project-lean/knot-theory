import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactMaskBoundsTheNativeFiberEnergy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces
open OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
open OriginalASDSmoothPhysicalRealizationIdentifiesItsNativeCore
open OriginalASDActualNativeReferenceGradientAndCodifferential

open private order_four shift_norm norm_last inner_split inner_last zero_inner norm_split_le from
  KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNativeProductBoundControlsBothGaugeEnergies

universe u

open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private orderRankShift from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential

set_option maxHeartbeats 3000000 in
private theorem slot_bound.{v,w} {A : Type u} {E : Type v} {H : Type w}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] E →L[ℝ] H) (x : A) (w : E) :
    ‖B x w‖ ≤ ‖B‖ * ‖w‖ * ‖x‖ :=
  (((B x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg w))).trans_eq
      (mul_right_comm ‖B‖ ‖x‖ ‖w‖)

set_option maxHeartbeats 3000000 in
private theorem slot_constant.{v,w} (A : Type u) (E : Type v) (H : Type w)
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : A →L[ℝ] E →L[ℝ] H) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : A) (w : E), ‖B x w‖ ≤ c * ‖w‖ * ‖x‖ :=
  ⟨‖B‖,norm_nonneg B,slot_bound B⟩

set_option maxHeartbeats 3000000 in
private theorem same_slot.{v} {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {V : Type v} [NormedAddCommGroup V] (x y : Lp V 2 μ)
    (f : P → V) (hx : f =ᵐ[μ] x) (hy : f =ᵐ[μ] y) : ‖x‖ = ‖y‖ :=
  congrArg (fun z : Lp V 2 μ => ‖z‖) (Lp.ext (f := x) (g := y) (hx.symm.trans hy))

set_option maxHeartbeats 3000000 in
private theorem combine_cost (C L x w : ℝ) :
    C * (L * w * x + w * x) = C * (1+L) * w * x := by
  ring

set_option maxHeartbeats 3000000 in
private theorem cons_eq_cast.{v} {T : Type v} [Zero T] {p : ℕ} (d : T) (v : Fin p → T) :
    Fin.cons d v = fun i =>
      Fin.append (Fin.cons d (0 : Fin 0 → T)) v (Fin.cast (Nat.add_comm 1 p).symm i) := by
  funext i
  cases i using Fin.cases with
  | zero =>
      have hi : Fin.cast (Nat.add_comm 1 p).symm (0 : Fin (p+1)) =
          Fin.castAdd p (0 : Fin 1) := Fin.ext rfl
      rw [hi,Fin.append_left,Fin.cons_zero,Fin.cons_zero]
  | succ i =>
      have hi : Fin.cast (Nat.add_comm 1 p).symm i.succ = Fin.natAdd 1 i := by
        apply Fin.ext
        change i.val+1 = 1+i.val
        omega
      rw [hi,Fin.append_right,Fin.cons_succ]

set_option maxHeartbeats 3000000 in
private theorem change_first_rank.{v} {P : Type u} (T : P → Type v)
    [∀ q, Zero (T q)] (p : ℕ)
    (R : ∀ r : ℕ, (∀ q : P, T q → (Fin p → T q) → Fin r → T q) → Prop)
    (h : R (1+p) (fun q d v => Fin.append (Fin.cons d (0 : Fin 0 → T q)) v)) :
    R (p+1) (fun _ d v => Fin.cons d v) := by
  have transport (r : ℕ) (e : 1+p = r) :
      R r (fun q d v i => Fin.append (Fin.cons d (0 : Fin 0 → T q)) v (Fin.cast e.symm i)) := by
    subst r
    exact h
  have eh : (fun (q : P) (d : T q) (v : Fin p → T q) => Fin.cons d v) =
      fun q d v i => Fin.append (Fin.cons d (0 : Fin 0 → T q)) v
        (Fin.cast (Nat.add_comm 1 p).symm i) := by
    funext q d v
    exact cons_eq_cast d v
  exact (congrArg (R (p+1)) eh).mpr (transport (p+1) (Nat.add_comm 1 p))

set_option maxHeartbeats 3000000 in
private theorem empty_slot.{v} {P : Type u} [MeasurableSpace P] {μ : Measure P}
    {V : Type v} [NormedAddCommGroup V] (h : ¬ Nonempty P) (x : Lp V 2 μ) :
    ‖x‖ = 0 := by
  have hx : x = 0 := Lp.ext (ae_of_all μ fun q => (h ⟨q⟩).elim)
  exact (congrArg (fun z : Lp V 2 μ => ‖z‖) hx).trans norm_zero

set_option maxHeartbeats 3000000 in
private theorem cons_all.{v} {T : Type v} {p : ℕ} (Q : (Fin (p+1) → T) → Prop)
    (h : ∀ (d : T) (v : Fin p → T), Q (Fin.cons d v)) (i : Fin (p+1) → T) : Q i := by
  have he : Fin.cons (i 0) (fun j : Fin p => i j.succ) = i := by
    funext j
    cases j using Fin.cases <;> simp
  exact (congrArg Q he).mp (h (i 0) (fun j : Fin p => i j.succ))

set_option maxHeartbeats 3000000 in
private theorem scalar_estimate.{v} (X : ℕ → ℕ → Type u)
    [∀ p k, NormedAddCommGroup (X p k)] [∀ p k, InnerProductSpace ℝ (X p k)]
    (D : ∀ p k : ℕ, X p (k+1) →L[ℝ] X (p+1) k)
    (hD : ∀ p k, ‖D p k‖ ≤ 1)
    (U : Type v) (W : X 0 4 → U → Prop)
    (R : ∀ p k, X 1 3 → U → X p k → X p k → Prop)
    (low : ∀ p k, X p k → ℝ)
    (mask : ∀ p k, X p k → U → ℝ → Prop)
    (right : ∀ p k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ (y : X 1 3) (u : U) (x z : X p k), R p k y u x z →
        ∀ w : X 0 4, W w u → low p k z ≤ c * ‖w‖ * ‖x‖)
    (small : ∀ (p k : ℕ) (y : X 1 3) (u : U) (x z : X p k) (s : ℝ),
      R p k y u x z → mask p k x u s → low p k z ≤ s)
    (drop : ∀ (p k : ℕ) (x : X p (k+1)) (u : U) (s : ℝ),
      mask p (k+1) x u s → mask (p+1) k (D p k x) u s)
    (last : ∀ (y : X 1 3) (u : U) (x z : X 5 0), R 5 0 y u x z →
      ⟪x,z⟫_ℝ = 0 ∧ ‖z‖ = low 5 0 z)
    (splitRow : ∀ (p k : ℕ) (y : X 1 3) (u : U) (x z : X p (k+1)),
      R p (k+1) y u x z → 0 ≤ low p (k+1) z ∧
        ‖z‖ ≤ low p (k+1) z + ‖D p k z‖ ∧ ⟪x,z⟫_ℝ = ⟪D p k x,D p k z⟫_ℝ)
    (advance : ∀ (p k : ℕ), 1 ≤ p → p + (k+1) = 5 →
      ∃ B : X 1 3 →L[ℝ] X p (k+1) →L[ℝ] X (p+1) k,
        ∀ (y : X 1 3) (u : U) (x z : X p (k+1)), R p (k+1) y u x z →
          R (p+1) k y u (D p k x) (D p k z + B y x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : U) (x z : X 1 4),
      (∀ w : X 0 4, W w u → R 1 4 (D 0 3 w) u x z → ‖z‖ ≤ C * ‖w‖ * ‖x‖) ∧
      ∀ y : X 1 3, R 1 4 y u x z → ∀ s : ℝ, 0 ≤ s → mask 1 4 x u s →
        |⟪x,z⟫_ℝ| ≤ C * ‖y‖ * ‖x‖^2 ∧ ‖z‖ ≤ C * (s + ‖y‖ * ‖x‖) := by
  classical
  choose cost hcost hright using right
  let L := ∑ p ∈ Finset.range 6, cost p (5-p)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hcost i (5-i)
  have hle (p k : ℕ) (hpk : p + k = 5) : cost p k ≤ L := by
    have h := Finset.single_le_sum (f := fun i => cost i (5-i))
      (fun i _ => hcost i (5-i)) (show p ∈ Finset.range 6 from Finset.mem_range.mpr (by omega))
    rwa [show 5-p = k by omega] at h
  let Budget (p k : ℕ) (x : X p k) (u : U) (s : ℝ) : Prop :=
    (∃ w : X 0 4, W w u ∧ L * ‖w‖ * ‖x‖ ≤ s) ∨
    mask p k x u s
  let Data (p k : ℕ) (y : X 1 3) (s : ℝ) (x z : X p k) : Prop :=
    ∃ u : U, R p k y u x z ∧ Budget p k x u s
  have bottom {p k : ℕ} (hpk : p+k = 5) {y : X 1 3} {s : ℝ} {x z : X p k}
      {u : U} (hr : R p k y u x z) (hb : Budget p k x u s) : low p k z ≤ s := by
    rcases hb with ⟨w,hw,hs⟩ | hm
    · exact (hright p k y u x z hr w hw).trans
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hle p k hpk) (norm_nonneg w)) (norm_nonneg x)).trans hs)
    · exact small p k y u x z s hr hm
  have descend (p k : ℕ) (x : X p (k+1)) (u : U) (s : ℝ)
      (hb : Budget p (k+1) x u s) : Budget (p+1) k (D p k x) u s := by
    as_aux_lemma =>
      rcases hb with ⟨w,hw,hs⟩ | hm
      · have hx : ‖D p k x‖ ≤ ‖x‖ := ((D p k).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_right (hD p k) (norm_nonneg _)).trans_eq (one_mul _))
        exact Or.inl ⟨w,hw,(mul_le_mul_of_nonneg_left hx (mul_nonneg hL (norm_nonneg w))).trans hs⟩
      · exact Or.inr (drop p k x u s hm)
  have h0 (y : X 1 3) (s : ℝ) (x z : X 5 0) (h : Data 5 0 y s x z) :
      ⟪x,z⟫_ℝ = 0 ∧ ‖z‖ ≤ s := by
    obtain ⟨u,hr,hb⟩ := h
    obtain ⟨ho,he⟩ := last y u x z hr
    exact ⟨ho,he.trans_le (bottom rfl hr hb)⟩
  have hstep (p k : ℕ) (hp : 1 ≤ p) (hpk : p + (k+1) = 5) :
      ∃ (d : X p (k+1) →L[ℝ] X (p+1) k)
        (B : X 1 3 →L[ℝ] X p (k+1) →L[ℝ] X (p+1) k), ‖d‖ ≤ 1 ∧
        ∀ (y : X 1 3) (s : ℝ) (x z : X p (k+1)), Data p (k+1) y s x z →
          0 ≤ s ∧ ‖z‖ ≤ s + ‖d z‖ ∧ ⟪x,z⟫_ℝ = ⟪d x,d z⟫_ℝ ∧
          ∃ w, d z = w - B y x ∧ Data (p+1) k y s (d x) w := by
    as_aux_lemma =>
      obtain ⟨B,hB⟩ := advance p k hp hpk
      refine ⟨D p k,B,hD p k,?_⟩
      intro y s x z h
      obtain ⟨u,hr,hb⟩ := h
      have hs := bottom hpk hr hb
      obtain ⟨hn,hz,hi⟩ := splitRow p k y u x z hr
      exact ⟨hn.trans hs,hz.trans (add_le_add_left hs _),hi,D p k z + B y x,
        (add_sub_cancel_right _ _).symm,u,hB y u x z hr,descend p k x u s hb⟩
  obtain ⟨C,hC,hall⟩ := order_four (U := X 1 3) X Data h0 hstep
  refine ⟨C * (1+L),mul_nonneg hC (add_nonneg zero_le_one hL),?_⟩
  intro u x z
  constructor
  · intro w hw hr
    have hy : ‖D 0 3 w‖ ≤ ‖w‖ := ((D 0 3).le_opNorm w).trans
      ((mul_le_mul_of_nonneg_right (hD 0 3) (norm_nonneg _)).trans_eq (one_mul _))
    have h := hall (D 0 3 w) (L * ‖w‖ * ‖x‖) x z ⟨u,hr,Or.inl ⟨w,hw,le_rfl⟩⟩
    calc
      ‖z‖ ≤ C * (L * ‖w‖ * ‖x‖ + ‖D 0 3 w‖ * ‖x‖) := h.2
      _ ≤ C * (L * ‖w‖ * ‖x‖ + ‖w‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) _) hC
      _ = _ := combine_cost C L ‖x‖ ‖w‖
  intro y hr s hs hm
  have h := hall y s x z ⟨u,hr,Or.inr hm⟩
  have he : C ≤ C * (1+L) :=
    le_mul_of_one_le_right hC (le_add_of_nonneg_right hL)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (sq_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right he
      (add_nonneg hs (mul_nonneg (norm_nonneg y) (norm_nonneg x))))⟩

set_option maxHeartbeats 3000000 in
private theorem jet_estimate.{v} {P : Type u} [MeasurableSpace P] (μ : Measure P) (d : ℕ)
    (X : ∀ p k : ℕ, Submodule ℝ (CovariantSobolev.JetL2 (n := 4) (r := d) μ p k))
    (D : ∀ p k : ℕ, X p (k+1) →L[ℝ] X (p+1) k)
    (hD : ∀ p k, ‖D p k‖ ≤ 1)
    (shift : ∀ p j, CovariantSobolev.tensorRank p (j+1) = CovariantSobolev.tensorRank (p+1) j)
    (hd : ∀ (p k : ℕ) (x : X p (k+1)) (j : Fin (k+1)), ∀ᵐ q ∂μ,
      ∀ a : CovariantSobolev.JetIndex (n := 4) (r := d) (p+1) j.val,
        (D p k x).val.ofLp j q a =
          x.val.ofLp j.succ q ((fun z => a.1 (Fin.cast (shift p j.val) z)),a.2))
    (U : Type v) (W : X 0 4 → U → Prop) (F : U → P → ℝ)
    (R : ∀ p k, X 1 3 → U → X p k → X p k → Prop)
    (right : ∀ p k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ (y : X 1 3) (u : U) (x z : X p k), R p k y u x z →
        ∀ w : X 0 4, W w u → ‖z.val.ofLp 0‖ ≤ c * ‖w‖ * ‖x‖)
    (fiber : ∀ (p k : ℕ) (y : X 1 3) (u : U) (x z : X p k), R p k y u x z →
      ∀ᵐ q ∂μ, ⟪x.val.ofLp 0 q,z.val.ofLp 0 q⟫_ℝ = 0 ∧
        ‖z.val.ofLp 0 q‖ ≤ F u q * ‖x.val.ofLp 0 q‖)
    (advance : ∀ (p k : ℕ), 1 ≤ p → p + (k+1) = 5 →
      ∃ B : X 1 3 →L[ℝ] X p (k+1) →L[ℝ] X (p+1) k,
        ∀ (y : X 1 3) (u : U) (x z : X p (k+1)), R p (k+1) y u x z →
          R (p+1) k y u (D p k x) (D p k z + B y x)) :
    let Z := CovariantSobolev.JetValue (n := 4) (r := d) 0 0;
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : U) (x z : X 1 4),
      (∀ w : X 0 4, W w u → R 1 4 (D 0 3 w) u x z → ‖z‖ ≤ C * ‖w‖ * ‖x‖) ∧
      ∀ y : X 1 3, R 1 4 y u x z → ∀ (A : ℝ) (f : Lp Z 2 μ), 0 ≤ A →
        (∀ j : Fin 5, ∀ᵐ q ∂μ, F u q * ‖x.val.ofLp j q‖ ≤ A * ‖f q‖) →
        |⟪x,z⟫_ℝ| ≤ C * ‖y‖ * ‖x‖^2 ∧
        ‖z‖ ≤ C * (A * ‖f‖ + ‖y‖ * ‖x‖) := by
  classical
  intro Z
  let low (p k : ℕ) (z : X p k) := ‖z.val.ofLp 0‖
  let mask (p k : ℕ) (x : X p k) (u : U) (s : ℝ) : Prop :=
    ∃ (A : ℝ) (f : Lp Z 2 μ), A * ‖f‖ = s ∧
      ∀ j : Fin (k+1), ∀ᵐ q ∂μ, F u q * ‖x.val.ofLp j q‖ ≤ A * ‖f q‖
  have small (p k : ℕ) (y : X 1 3) (u : U) (x z : X p k) (s : ℝ)
      (hr : R p k y u x z) (hm : mask p k x u s) : low p k z ≤ s := by
    obtain ⟨A,f,he,hf⟩ := hm
    refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul
      (f := z.val.ofLp 0) (g := f) (c := A) ?_) he.le
    filter_upwards [fiber p k y u x z hr,hf 0] with q hq hq'
    exact hq.2.trans hq'
  have drop (p k : ℕ) (x : X p (k+1)) (u : U) (s : ℝ)
      (hm : mask p (k+1) x u s) : mask (p+1) k (D p k x) u s := by
    obtain ⟨A,f,he,hf⟩ := hm
    refine ⟨A,f,he,?_⟩
    intro j
    have hshift := shift_norm (μ := μ) (d := d) (p := p) (k := k) (X p (k+1)) (X (p+1) k)
      (D p k) (shift p) (hd p k) x j
    filter_upwards [hshift,hf j.succ] with q hq hq'
    exact (congrArg (F u q * ·) hq).trans_le hq'
  have ortho (p k : ℕ) (y : X 1 3) (u : U) (x z : X p k) (hr : R p k y u x z) :
      ⟪x.val.ofLp 0,z.val.ofLp 0⟫_ℝ = 0 :=
    zero_inner (μ := μ) (x.val.ofLp 0) (z.val.ofLp 0)
      ((fiber p k y u x z hr).mono fun _ h => h.1)
  have last (y : X 1 3) (u : U) (x z : X 5 0) (hr : R 5 0 y u x z) :
      ⟪x,z⟫_ℝ = 0 ∧ ‖z‖ = low 5 0 z :=
    ⟨(inner_last (μ := μ) (d := d) (p := 5) (X 5 0) x z).trans (ortho 5 0 y u x z hr),
      norm_last (μ := μ) (d := d) (p := 5) (X 5 0) z⟩
  have splitRow (p k : ℕ) (y : X 1 3) (u : U) (x z : X p (k+1))
      (hr : R p (k+1) y u x z) :
      0 ≤ low p (k+1) z ∧ ‖z‖ ≤ low p (k+1) z + ‖D p k z‖ ∧
      ⟪x,z⟫_ℝ = ⟪D p k x,D p k z⟫_ℝ := by
    have hsplit := inner_split (μ := μ) (d := d) (p := p) (k := k)
      (X p (k+1)) (X (p+1) k) (D p k) (shift p) (hd p k)
    refine ⟨norm_nonneg (z.val.ofLp 0),norm_split_le z (z.val.ofLp 0) (D p k z) (hsplit z z),?_⟩
    exact (hsplit x z).trans ((congrArg (· + ⟪D p k x,D p k z⟫_ℝ)
      (ortho p (k+1) y u x z hr)).trans (zero_add _))
  obtain ⟨C,hC,h⟩ := scalar_estimate (fun p k => ↥(X p k)) D hD U W R low mask
    right small drop last splitRow advance
  refine ⟨C,hC,?_⟩
  intro u x z
  refine ⟨(h u x z).1,?_⟩
  intro y hr A f hA hm
  exact (h u x z).2 y hr (A * ‖f‖) (mul_nonneg hA (norm_nonneg f)) ⟨A,f,rfl,hm⟩

set_option maxHeartbeats 3000000 in
theorem native_product_bound :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
    let first := fun (p : ℕ) (a : Tensor p) (ha : CovariantSobolev.SmoothTensor ad a) (q : P) =>
      AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Core 1 4) (x z : X 1 4) (u : Tensor 0)
        (hu : CovariantSobolev.SmoothTensor ad u),
        x.val = coreJet 1 4 a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u →
        (∃ t : Tensor 1, Phys 1 4 z t ∧ ∀ (q : P) (v : Fin 1 → Tan q),
          t q v = Br q (a.val.val q v) (u q 0)) →
        (∀ w : X 0 4, Phys 0 4 w u → ‖z‖ ≤ C * ‖w‖ * ‖x‖) ∧
        ∀ y : X 1 3, Phys 1 3 y (first 0 u hu) → ∀ (A : ℝ) (f : Lp Z 2 μ), 0 ≤ A →
          (∀ j : Fin 5, ∀ᵐ q ∂μ,
            ‖originalModelCommutatorBilinear‖ * ‖u q 0‖ * ‖x.val.ofLp j q‖ ≤ A * ‖f q‖) →
          |⟪x,z⟫_ℝ| ≤ C * ‖y‖ * ‖x‖^2 ∧
          ‖z‖ ≤ C * (A * ‖f‖ + ‖y‖ * ‖x‖) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad Tan hGeom Tensor Jet Native Core coreJet X hX enc Phys
    Br first Z
  let b := ASDDomains.coefficientBasis
  let jread {p : ℕ} (a : Tensor p) :=
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a
  let reads (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q b
  have cfc_read {p : ℕ} (t : Tensor p) (q : P) : jread t q = reads p q (t q) :=
    unweighted_tensor_readout (V := ASDAdjoint.Fiber E) (p := p) b g t q
  have zero_read {p : ℕ} (t : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) t 0 q = jread t q := by
    have hj : CovariantSobolev.jetAt ad g Dref.val t 0 q = fun v => t q v := by
      funext v
      change t q (fun i => FiberBundle.extend (Model 4) (v i) q) = t q v
      exact congrArg (t q) (funext fun i => FiberBundle.extend_apply_self _ _)
    exact (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      (n := 4) (V := ASDAdjoint.Fiber E) (p := p) ad g Dref.val b
      (fun _ => 1) t 0 q (t q) hj).trans
        ((one_smul ℝ (reads p q (t q))).trans (cfc_read t q).symm)
  have phys_read {p k : ℕ} (x : X p k) (t : Tensor p) :
      Phys p k x t ↔ jread t =ᵐ[μ] fun q => x.val.ofLp 0 q := by
    change (jread t =ᵐ[μ] fun q => (1 : ℝ) • x.val.ofLp 0 q) ↔ _
    simp only [one_smul]
  have core_phys (p k : ℕ) (a : Core p k) (x : X p k) (hx : x.val = coreJet p k a) :
      Phys p k x a.val.val := by
    apply (phys_read x a.val.val).mpr
    have hr : (fun q => coreJet p k a 0 q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a.val.val 0 :=
      (a.val.property.2 0).coeFn_toLp
    rewrite [hx]
    exact (hr.trans (Eventually.of_forall (zero_read a.val.val))).symm
  have phys_add {p k : ℕ} (x w : X p k) (t r : Tensor p)
      (ht : Phys p k x t) (hr : Phys p k w r) : Phys p k (x+w) (t+r) := by
    apply (phys_read (x+w) (t+r)).mpr
    refine EventuallyEq.trans ?_ (Lp.coeFn_add (x.val.ofLp 0) (w.val.ofLp 0)).symm
    filter_upwards [(phys_read x t).mp ht,(phys_read w r).mp hr] with q h₁ h₂
    exact (cfc_read (t+r) q).trans ((map_add (reads p q) (t q) (r q)).trans
      (congrArg₂ (· + ·) ((cfc_read t q).symm.trans h₁) ((cfc_read r q).symm.trans h₂)))
  obtain ⟨D,_,hder⟩ :=
    the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hGeom X hX
  have hcD := hder.2.2.1
  have smooth_D {p k : ℕ} (x : X p (k+1)) (t : Tensor p)
      (ht : CovariantSobolev.SmoothTensor ad t)
      (ho : ASDAdjoint.OrbifoldSmoothTensor E S.atlas p t) (hr : Phys p (k+1) x t) :
      Phys (p+1) k (D p k x) (first p t ht) := by
    as_aux_lemma =>
      obtain ⟨a,ha,hc⟩ :=
        the_same_smooth_physical_realization_identifies_the_actual_native_core
          S hGeom p (k+1) (enc p (k+1) x) t ht ho hr
      have hx : x.val = coreJet p (k+1) a := congrArg Subtype.val hc.symm
      subst t
      obtain ⟨r,he,hv⟩ := hcD p k a x hx
      have he' : r.val.val = first p a.val.val ht := he
      rewrite [← he']
      exact core_phys (p+1) k r (D p k x) hv
  let F := fun (u : Tensor 0) (q : P) => ‖originalModelCommutatorBilinear‖ * ‖u q 0‖
  let R (p k : ℕ) (y : X 1 3) (u : Tensor 0) (x z : X p k) : Prop :=
    ∀ Q : Prop, (∀ (a : Core p k) (hu : CovariantSobolev.SmoothTensor ad u),
      x.val = coreJet p k a → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u →
      Phys 1 3 y (first 0 u hu) →
      ∀ t : Tensor p, Phys p k z t →
        (∀ (q : P) (v : Fin p → Tan q), t q v = Br q (a.val.val q v) (u q 0)) → Q) → Q
  have right_cost (p k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ (y : X 1 3) (u : Tensor 0) (x z : X p k), R p k y u x z →
        ∀ w : X 0 4, Phys 0 4 w u → ‖z.val.ofLp 0‖ ≤ c * ‖w‖ * ‖x‖ := by
    as_aux_lemma =>
      by_cases hP : Nonempty P
      swap
      · refine ⟨0,le_rfl,?_⟩
        intro y u x z _ w _
        exact (empty_slot hP (z.val.ofLp 0)).trans_le
          (mul_nonneg (mul_nonneg le_rfl (norm_nonneg w)) (norm_nonneg x))
      obtain ⟨rawB,rawT,spec⟩ :=
        the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
          S hGeom (Classical.choice hP) X hX p 0 k 4 0 (Nat.zero_le k) (by decide) le_rfl
      let B : X p k →L[ℝ] X 0 4 →L[ℝ] X p 0 := rawB
      let T : Tensor p → Tensor 0 → Tensor p := rawT
      obtain ⟨c,hc,hbound⟩ := slot_constant ↥(X p k) ↥(X 0 4) ↥(X p 0) B
      refine ⟨c,hc,?_⟩
      intro y u x z hr w hw
      refine hr _ ?_
      intro a _ hx _ _ t ht hv
      have hu : Phys p 0 (B x w) (T a.val.val u) :=
        spec.2.2 x w a.val.val u (core_phys p k a x hx) hw
      have he : t = T a.val.val u := by
        funext q
        apply ContinuousMultilinearMap.ext
        intro v
        have heq : Fin.append v (0 : Fin 0 → Tan q) = v :=
          funext fun i => Fin.append_left v (0 : Fin 0 → Tan q) i
        have hb : T a.val.val u q (Fin.append v (0 : Fin 0 → Tan q)) =
            Br q (a.val.val q v) (u q 0) := spec.1 a.val.val u q v 0
        rewrite [heq] at hb
        exact (hv q v).trans hb.symm
      have hslot := same_slot (μ := μ) (z.val.ofLp 0) ((B x w).val.ofLp 0)
        (jread (T a.val.val u)) ((phys_read z (T a.val.val u)).mp (he ▸ ht))
        ((phys_read (B x w) (T a.val.val u)).mp hu)
      exact (hslot.trans (norm_last (μ := μ) (d := ASDDomains.coefficientDimension)
        (p := p) (X p 0) (B x w)).symm).trans_le (hbound x w)
  have fiber (p k : ℕ) (y : X 1 3) (u : Tensor 0) (x z : X p k) (hr : R p k y u x z) :
      ∀ᵐ q ∂μ, ⟪x.val.ofLp 0 q,z.val.ofLp 0 q⟫_ℝ = 0 ∧
        ‖z.val.ofLp 0 q‖ ≤ F u q * ‖x.val.ofLp 0 q‖ := by
    refine hr _ ?_
    intro a _ hx _ _ t ht hv
    have ha := core_phys p k a x hx
    filter_upwards [(phys_read x a.val.val).mp ha,(phys_read z t).mp ht] with q hq hq'
    change jread a.val.val q = x.val.ofLp 0 q at hq
    change jread t q = z.val.ofLp 0 q at hq'
    rewrite [← hq,← hq']
    exact OriginalTheSameCompactMaskBoundsTheNativeFiberEnergy.native_fiber S p a.val.val u t q (hv q)
  have advance (p k : ℕ) (hp : 1 ≤ p) (hpk : p + (k+1) = 5) :
      ∃ B : X 1 3 →L[ℝ] X p (k+1) →L[ℝ] X (p+1) k,
        ∀ (y : X 1 3) (u : Tensor 0) (x z : X p (k+1)), R p (k+1) y u x z →
          R (p+1) k y u (D p k x) (D p k z + B y x) := by
    as_aux_lemma =>
      let Left (r : ℕ) (pack : ∀ q : P, Tan q → (Fin p → Tan q) → Fin r → Tan q) : Prop :=
        ∃ (B : X 1 3 →L[ℝ] X p (k+1) →L[ℝ] X r k)
          (block : Tensor 1 → Tensor p → Tensor r),
          (∀ (y : X 1 3) (x : X p (k+1)) (a : Tensor 1) (b : Tensor p),
            Phys 1 3 y a → Phys p (k+1) x b → Phys r k (B y x) (block a b)) ∧
          ∀ (a : Tensor 1) (b : Tensor p) (q : P) (d : Tan q) (v : Fin p → Tan q),
            block a b q (pack q d v) = Br q (a q (Fin.cons d (0 : Fin 0 → Tan q))) (b q v)
      have raw : Left (1+p) (fun q d v => Fin.append (Fin.cons d (0 : Fin 0 → Tan q)) v) := by
        by_cases h : k < 3
        · obtain ⟨B,t,hs⟩ :=
            the_same_original_unweighted_bracket_has_its_core_and_physical_values
              S hGeom X hX 1 p 3 (k+1) k h (Nat.lt_succ_self k)
          exact ⟨B,t,hs.2.2,fun a b q d v => hs.1 a b q (Fin.cons d (0 : Fin 0 → Tan q)) v⟩
        · by_cases hP : Nonempty P
          · obtain ⟨B,t,hs⟩ :=
              the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
                S hGeom (Classical.choice hP) X hX 1 p 3 (k+1) k (by omega)
                  (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_of_not_lt h))
            exact ⟨B,t,hs.2.2,fun a b q d v => hs.1 a b q (Fin.cons d (0 : Fin 0 → Tan q)) v⟩
          · refine ⟨0,fun _ _ => 0,?_,?_⟩
            · intro _ _ _ _ _ _
              exact ae_of_all μ fun q => (hP ⟨q⟩).elim
            · intro _ _ q
              exact (hP ⟨q⟩).elim
      obtain ⟨B,t,hB,ht⟩ := change_first_rank Tan p Left raw
      refine ⟨B,?_⟩
      intro y u x z h
      refine h _ ?_
      intro a hu hx hou hy r hr hrv
      obtain ⟨v,hv,hvo,hval,hfirst⟩ :=
        OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps.first_right_product
          S hGeom p a.val.val u a.val.property.1 hu
      have he : r = v := by
        funext q
        apply ContinuousMultilinearMap.ext
        intro i
        exact (hrv q i).trans (hval q i).symm
      have hz := smooth_D z v hv (hvo a.property hou) (he ▸ hr)
      have hx' := hB y x (first 0 u hu) a.val.val hy (core_phys p (k+1) a x hx)
      obtain ⟨c,hc,hcx⟩ := hcD p k a x hx
      intro Q useRow
      refine useRow c hu hcx hou hy _ (phys_add (D p k z) (B y x)
        (first p v hv) (t (first 0 u hu) a.val.val) hz hx') ?_
      intro q i
      rewrite [hc]
      refine cons_all (p := p) (T := Tan q)
        (fun j => first p v hv q j + t (first 0 u hu) a.val.val q j =
          Br q (first p a.val.val a.val.property.1 q j) (u q 0)) ?_ i
      intro d w
      exact (congrArg₂ (· + ·) (hfirst q d w) (ht (first 0 u hu) a.val.val q d w)).trans
        (sub_add_cancel _ _)
  obtain ⟨C,hC,hall⟩ := jet_estimate μ ASDDomains.coefficientDimension X D hder.1
    orderRankShift hder.2.2.2.2.1 (Tensor 0) (Phys 0 4) F R right_cost fiber advance
  refine ⟨C,hC,?_⟩
  intro a x z u hu hx ho ht
  obtain ⟨t,hz,hv⟩ := ht
  have row (y : X 1 3) (hy : Phys 1 3 y (first 0 u hu)) : R 1 4 y u x z :=
    fun _ useRow => useRow a hu hx ho hy t hz hv
  constructor
  · intro w hw
    exact (hall u x z).1 w hw (row (D 0 3 w) (smooth_D w u hu ho hw))
  · intro y hy
    exact (hall u x z).2 y (row y hy)

private theorem checkedExpected :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let Br := fun q : P => originalAdjointCommutator (E.Fiber q);
    let first := fun (p : ℕ) (a : Tensor p) (ha : CovariantSobolev.SmoothTensor ad a) (q : P) =>
      AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Core 1 4) (x z : X 1 4) (u : Tensor 0)
        (hu : CovariantSobolev.SmoothTensor ad u),
        x.val = coreJet 1 4 a →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 u →
        (∃ t : Tensor 1, Phys 1 4 z t ∧ ∀ (q : P) (v : Fin 1 → Tan q),
          t q v = Br q (a.val.val q v) (u q 0)) →
        (∀ w : X 0 4, Phys 0 4 w u → ‖z‖ ≤ C * ‖w‖ * ‖x‖) ∧
        ∀ y : X 1 3, Phys 1 3 y (first 0 u hu) → ∀ (A : ℝ) (f : Lp Z 2 μ), 0 ≤ A →
          (∀ j : Fin 5, ∀ᵐ q ∂μ,
            ‖originalModelCommutatorBilinear‖ * ‖u q 0‖ * ‖x.val.ofLp j q‖ ≤ A * ‖f q‖) →
          |⟪x,z⟫_ℝ| ≤ C * ‖y‖ * ‖x‖^2 ∧
          ‖z‖ ≤ C * (A * ‖f‖ + ‖y‖ * ‖x‖) := native_product_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneNativeProductBoundControlsBothGaugeEnergies
