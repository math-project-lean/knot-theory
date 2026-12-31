import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation (axisOrdered)
set_option maxHeartbeats 1650000000
set_option maxRecDepth 153000
def KnotHolonomy.ProofExecution20261113.OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient.StrongOrderedOn
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O K : Set V) (k : ℕ) (A : ℕ → V → E) : Prop :=
  (∀ n, ContDiffOn ℝ ∞ (A n) O) ∧
  ∀ l : List (Fin 4), l.length ≤ k →
    let μ := (volume : Measure V).restrict K
    ∃ u : V → E, MemLp u 2 μ ∧ (∀ n, MemLp (axisOrdered l (A n)) 2 μ) ∧
      Tendsto (fun n => eLpNorm (fun z => axisOrdered l (A n) z - u z) 2 μ)
        atTop (𝓝 0)

namespace KnotHolonomy.ProofExecution20261113.OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient

section
variable {O K : Set V} {k : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℕ → V → E}

private def lim2 (K : Set V) (f : ℕ → V → E) : Prop :=
  let μ := (volume : Measure V).restrict K
  ∃ u : V → E, MemLp u 2 μ ∧ (∀ n, MemLp (f n) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun z => f n z - u z) 2 μ) atTop (𝓝 0)

private theorem baseIff : StrongOrderedOn O K 0 f ↔
    (∀ n, ContDiffOn ℝ ∞ (f n) O) ∧ lim2 K f := by
  constructor
  · intro h
    exact ⟨h.1, h.2 [] le_rfl⟩
  · rintro ⟨hs, ht⟩
    refine ⟨hs, fun l hl => ?_⟩
    have h : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact ht

private theorem downOrd (h : StrongOrderedOn O K k f) (j : ℕ) (hj : j ≤ k) :
    StrongOrderedOn O K j f := ⟨h.1, fun l hl => h.2 l (hl.trans hj)⟩

private def rowD (i : Fin 4) (f : ℕ → V → E) (n : ℕ) (z : V) : E :=
  fderiv ℝ (f n) z (EuclideanSpace.single i (1 : ℝ))

private theorem rowSmooth (ho : IsOpen O) (i : Fin 4)
    (hs : ∀ n, ContDiffOn ℝ ∞ (f n) O) :
    ∀ n, ContDiffOn ℝ ∞ (rowD i f n) O :=
  fun n => ((hs n).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem snocD (l : List (Fin 4)) (i : Fin 4) (n : ℕ) :
    axisOrdered (l ++ [i]) (f n) = axisOrdered l (rowD i f n) := by
  unfold axisOrdered
  rw [List.foldr_append]
  rfl

private theorem takeRow (ho : IsOpen O) (h : StrongOrderedOn O K (k+1) f)
    (i : Fin 4) : StrongOrderedOn O K k (rowD i f) := by
  refine ⟨rowSmooth ho i h.1, fun l hl => ?_⟩
  have ht := h.2 (l ++ [i]) (by simp [hl])
  simp only [snocD] at ht
  exact ht

private theorem liftRows (h : StrongOrderedOn O K 0 f)
    (hr : ∀ i, StrongOrderedOn O K k (rowD i f)) :
    StrongOrderedOn O K (k+1) f := by
  refine ⟨h.1, ?_⟩
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => h.2 [] le_rfl
  | append_singleton l i _ =>
    intro hl
    simp only [snocD]
    exact (hr i).2 l (by simpa using hl)

private theorem ordCongr (ho : IsOpen O) (hc : IsCompact K) (hk : K ⊆ O)
    (h : StrongOrderedOn O K k f) (he : ∀ n, EqOn (g n) (f n) O) :
    StrongOrderedOn O K k g := by
  have same (l : List (Fin 4)) (n : ℕ) :
      EqOn (axisOrdered l (g n)) (axisOrdered l (f n)) O := by
    induction l with
    | nil => exact he n
    | cons i l ih =>
      intro x hx
      have heq : axisOrdered l (g n) =ᶠ[𝓝 x] axisOrdered l (f n) :=
        Filter.eventually_of_mem (ho.mem_nhds hx) (fun _ hy => ih hy)
      exact congrArg (fun A : V →L[ℝ] E => A (EuclideanSpace.single i (1 : ℝ)))
        (heq.fderiv_eq (𝕜 := ℝ))
  refine ⟨fun n => (h.1 n).congr (he n), fun l hl => ?_⟩
  obtain ⟨u, hu, hm, ht⟩ := h.2 l hl
  have ha (n : ℕ) : axisOrdered l (f n) =ᵐ[(volume : Measure V).restrict K]
      axisOrdered l (g n) :=
    (ae_restrict_mem hc.measurableSet).mono fun _ hx => (same l n (hk hx)).symm
  refine ⟨u, hu, fun n => (memLp_congr_ae (ha n)).mp (hm n), ht.congr ?_⟩
  exact fun n =>
    eLpNorm_congr_ae ((ha n).mono fun x hx => congrArg (fun y => y - u x) hx)

omit [NormedSpace ℝ E] in
private theorem limAdd (hf : lim2 K f) (hg : lim2 K g) :
    lim2 K (fun n z => f n z + g n z) := by
  obtain ⟨u, hu, hm, ht⟩ := hf
  obtain ⟨v, hv, hn, hs⟩ := hg
  refine ⟨u + v, hu.add hv, fun n => (hm n).add (hn n), ?_⟩
  have hh := ht.add hs
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (fun n => ?_)
  have eq : (fun z => f n z + g n z - (u + v) z) =
      (fun z => f n z - u z) + (fun z => g n z - v z) := by
    funext z
    simp only [Pi.add_apply, sub_eq_add_neg, neg_add]
    ac_rfl
  rw [eq]
  exact eLpNorm_add_le (by norm_num)

private theorem difHere (ho : IsOpen O) {a : V → E} (h : ContDiffOn ℝ ∞ a O)
    {x : V} (hx : x ∈ O) : HasFDerivAt a (fderiv ℝ a x) x :=
  ((h.differentiableOn (by simp) x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt

private theorem ordAdd (ho : IsOpen O) (hc : IsCompact K) (hk : K ⊆ O)
    (hf : StrongOrderedOn O K k f) (hg : StrongOrderedOn O K k g) :
    StrongOrderedOn O K k (fun n z => f n z + g n z) := by
  induction k generalizing f g with
  | zero =>
    exact baseIff.mpr ⟨fun n => (hf.1 n).add (hg.1 n),
      limAdd (baseIff.mp hf).2 (baseIff.mp hg).2⟩
  | succ k ih =>
    apply liftRows (baseIff.mpr ⟨fun n => (hf.1 n).add (hg.1 n),
      limAdd (baseIff.mp (downOrd hf 0 (Nat.zero_le _))).2
        (baseIff.mp (downOrd hg 0 (Nat.zero_le _))).2⟩)
    intro i
    apply ordCongr ho hc hk (ih (takeRow ho hf i) (takeRow ho hg i))
    intro n x hx
    unfold rowD
    exact congrArg (fun A : V →L[ℝ] E => A (EuclideanSpace.single i (1 : ℝ)))
      ((difHere ho (hf.1 n) hx).add (difHere ho (hg.1 n) hx)).fderiv

private theorem baseLin (hc : IsCompact K) (hk : K ⊆ O)
    (L : V → E →L[ℝ] F) (hL : ContDiffOn ℝ ∞ L O)
    (hf : StrongOrderedOn O K 0 f) :
    StrongOrderedOn O K 0 (fun n z => L z (f n z)) := by
  let μ := (volume : Measure V).restrict K
  have hLK := hL.continuousOn.mono hk
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hLK
  have bound (a : V → E) : ∀ᵐ z ∂μ, ‖L z (a z)‖ ≤ C * ‖a z‖ :=
    (ae_restrict_mem hc.measurableSet).mono fun z hz =>
      (L z).le_of_opNorm_le (hC z hz) (a z)
  have mem (a : V → E) (ha : MemLp a 2 μ) :
      MemLp (fun z => L z (a z)) 2 μ := by
    have he : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ha.of_le_mul (he.comp_aestronglyMeasurable
      ((hLK.aestronglyMeasurable hc.measurableSet).prodMk ha.aestronglyMeasurable)) (bound a)
  obtain ⟨u, hu, hm, ht⟩ := (baseIff.mp hf).2
  refine baseIff.mpr ⟨fun n => hL.clm_apply (hf.1 n), fun z => L z (u z),
    mem u hu, fun n => mem _ (hm n), ?_⟩
  have hh := ENNReal.Tendsto.const_mul ht (a := ENNReal.ofReal C)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (fun n => ?_)
  simp only [← map_sub]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (mem (fun z => f n z - u z) ((hm n).sub hu)).aestronglyMeasurable
    (bound (fun z => f n z - u z)) 2

private theorem ordLin (ho : IsOpen O) (hc : IsCompact K) (hk : K ⊆ O)
    (L : V → E →L[ℝ] F) (hL : ContDiffOn ℝ ∞ L O)
    (hf : StrongOrderedOn O K k f) :
    StrongOrderedOn O K k (fun n z => L z (f n z)) := by
  induction k generalizing L f with
  | zero => exact baseLin hc hk L hL hf
  | succ k ih =>
    apply liftRows (baseLin hc hk L hL (downOrd hf 0 (Nat.zero_le _)))
    intro i
    let D : V → E →L[ℝ] F := fun x => fderiv ℝ L x (EuclideanSpace.single i (1 : ℝ))
    have hD : ContDiffOn ℝ ∞ D O :=
      (hL.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const
    have ha := ih L hL (takeRow ho hf i)
    have hb := ih D hD (downOrd hf k (Nat.le_succ k))
    apply ordCongr ho hc hk (ordAdd ho hc hk ha hb)
    intro n x hx
    exact congrArg (fun A : V →L[ℝ] F => A (EuclideanSpace.single i (1 : ℝ)))
      ((difHere ho hL hx).clm_apply (difHere ho (hf.1 n) hx)).fderiv

private theorem ordZero : StrongOrderedOn O K k (fun _ _ => (0 : E)) := by
  have h0 : StrongOrderedOn O K 0 (fun _ _ => (0 : E)) := by
    refine baseIff.mpr ⟨fun _ => contDiffOn_const, 0, MemLp.zero, fun _ => MemLp.zero, ?_⟩
    simp
  induction k with
  | zero => exact h0
  | succ k ih =>
    apply liftRows h0
    intro i
    have h : rowD i (fun _ _ => (0 : E)) = fun _ _ => (0 : E) := by
      funext n z
      simp [rowD]
    rw [h]
    exact ih

private theorem ordSum (ho : IsOpen O) (hc : IsCompact K) (hk : K ⊆ O)
    {ι : Type} (a : ι → ℕ → V → E) (ha : ∀ i, StrongOrderedOn O K k (a i))
    (s : Finset ι) : StrongOrderedOn O K k (fun n z => ∑ i ∈ s, a i n z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (ordZero (O := O) (K := K) (k := k) (E := E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ordAdd ho hc hk (ha i) ih

end

theorem the_same_compact_ordered_limits_allow_all_smooth_coefficients_sums_differences_and_real_directions :
  ∀ (O K : Set V), IsOpen O → IsCompact K → K ⊆ O →
    ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      (∀ (f : ℕ → V → E), StrongOrderedOn O K k f →
        (∀ j ≤ k, StrongOrderedOn O K j f) ∧
        (∀ (g : ℕ → V → E), (∀ n, EqOn (g n) (f n) O) → StrongOrderedOn O K k g) ∧
        (∀ g, StrongOrderedOn O K k g → StrongOrderedOn O K k (fun n z => f n z - g n z))) ∧
      (∀ {ι : Type} [Fintype ι] (f : ι → ℕ → V → E),
        (∀ i, StrongOrderedOn O K k (f i)) →
          StrongOrderedOn O K k (fun n z => ∑ i, f i n z)) ∧
      (∀ (f : ℕ → V → E), StrongOrderedOn O K (k+1) f →
        ∀ v : V, StrongOrderedOn O K k (fun n z => fderiv ℝ (f n) z v)) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (L : V → E →L[ℝ] F) (f : ℕ → V → E),
        ContDiffOn ℝ ∞ L O → StrongOrderedOn O K k f →
          StrongOrderedOn O K k (fun n z => L z (f n z)) := by
  intro O K ho hc hk k E _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨downOrd hf, fun _ => ordCongr ho hc hk hf, ?_⟩
    intro g hg
    have hn := ordLin ho hc hk (fun _ => -(ContinuousLinearMap.id ℝ E))
      contDiffOn_const hg
    simpa only [neg_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg]
      using ordAdd ho hc hk hf hn
  · intro ι _ f hf
    exact ordSum ho hc hk f hf Finset.univ
  · intro f hf v
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let a : Fin 4 → ℕ → V → E := fun i n z => b.repr v i • rowD i f n z
    have ha (i : Fin 4) : StrongOrderedOn O K k (a i) :=
      ordLin ho hc hk (fun _ => (b.repr v i) • ContinuousLinearMap.id ℝ E)
        contDiffOn_const (takeRow ho hf i)
    apply ordCongr ho hc hk (ordSum ho hc hk a ha Finset.univ)
    intro n x _
    have he := congrArg (fun w : V => fderiv ℝ (f n) x w) (b.sum_repr v).symm
    simpa only [a, rowD, b, map_sum, map_smul, EuclideanSpace.basisFun_apply] using he
  · intro F _ _ L f hL hf
    exact ordLin ho hc hk L hL hf

end KnotHolonomy.ProofExecution20261113.OriginalAllOrderedStrongSmoothApproximationsAreStableUnderEveryLocalLinearCoefficient
