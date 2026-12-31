import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

noncomputable section
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryStrongSubsequenceSuppliesOneEventualPhysicalWindow

open private threeRows from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

/- The failing indices k j need not themselves be monotone. Keep the index j
of the test ball distinct from k j, the index of the physical data. -/
private theorem failingTests {Y : Type} [MetricSpace Y] (p : Y)
    (P : Set Y → ℝ → ℕ → Prop)
    (h : ¬ ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, P U K n) :
    ∃ k : ℕ → ℕ, (∀ j, j ≤ k j) ∧
      ∀ j : ℕ, ¬ P (Metric.ball p (1 / ((j : ℝ) + 1))) j (k j) := by
  have hfail (j : ℕ) :
      ∃ n : ℕ, j ≤ n ∧ ¬ P (Metric.ball p (1 / ((j : ℝ) + 1))) j n := by
    by_contra hall
    have hr : 0 < 1 / ((j : ℝ) + 1) := by positivity
    apply h
    refine ⟨Metric.ball p (1 / ((j : ℝ) + 1)), Metric.isOpen_ball,
      Metric.mem_ball_self hr, j, Nat.cast_nonneg _, ?_⟩
    refine eventually_atTop.2 ⟨j, ?_⟩
    intro n hn
    by_contra hbad
    exact hall ⟨n, hn, hbad⟩
  choose k hk hbad using hfail
  exact ⟨k, hk, hbad⟩

/- Both tests are evaluated at the same index, even after a second
extraction. No control of the rate of either extraction is required. -/
private theorem testsRefine {Y : Type} [MetricSpace Y] (p : Y)
    {U : Set Y} (hU : IsOpen U) (hp : p ∈ U) (K : ℝ)
    {t : ℕ → ℕ} (ht : StrictMono t) :
    ∀ᶠ n in atTop, Metric.ball p (1 / ((t n : ℝ) + 1)) ⊆ U ∧ K ≤ (t n : ℝ) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  have hr : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcast : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n in atTop, 1 / ((t n : ℝ) + 1) < ε :=
    (hr.comp ht.tendsto_atTop).eventually (Iio_mem_nhds hε)
  have hlarge : ∀ᶠ n in atTop, K ≤ (t n : ℝ) :=
    (hcast.comp ht.tendsto_atTop).eventually (eventually_ge_atTop K)
  filter_upwards [hsmall, hlarge] with n hn hK
  exact ⟨(Metric.ball_subset_ball hn.le).trans hsub, hK⟩

private theorem eventualFromSubsequences {Y : Type} [MetricSpace Y] (p : Y)
    (P : Set Y → ℝ → ℕ → Prop)
    (hmono : ∀ (U V : Set Y) (K J : ℝ) (n : ℕ),
      V ⊆ U → K ≤ J → P U K n → P V J n)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (v : ℕ → ℕ) (U : Set Y) (K : ℝ),
        StrictMono v ∧ IsOpen U ∧ p ∈ U ∧ 0 ≤ K ∧
        ∀ᶠ n in atTop, P U K (s (v n))) :
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, P U K n := by
  by_contra h
  obtain ⟨k, hk, hbad⟩ := failingTests p P h
  obtain ⟨τ, hτ, hs⟩ := strictMono_subseq_of_id_le hk
  obtain ⟨v, U, K, hv, hU, hp, _, hgood⟩ := hsub (k ∘ τ) hs
  have hrefine := testsRefine p hU hp K (hτ.comp hv)
  obtain ⟨n, hn, hV, hJ⟩ := (hgood.and hrefine).exists
  exact hbad (τ (v n)) (hmono U _ K _ _ hV hJ hn)

/- The background B has no scaled bound. Use the T row twice in threeRows
so that the resulting estimate only asks for the two given strong reads. -/
private theorem commonBall (l : ℕ → ℕ) (c : E4) (O : Set E4)
    (T A : Fin 4 → ℕ → E4 → Quat)
    (hO : IsOpen O) (hc : c ∈ O)
    (hread : ∀ i,
      StrongReadAt 3 c (fun n z => ((l n : ℝ) ^ 2) • T i n z) ∧
      StrongReadAt 3 c (fun n z => ((l n : ℝ) ^ 2) • A i n z)) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ 0 ≤ K ∧
      ∀ z ∈ Metric.closedBall c ρ, ∀ n i,
        ‖((l n : ℝ) ^ 2) • T i n z‖ ≤ K ∧
        ‖((l n : ℝ) ^ 2) • A i n z‖ ≤ K := by
  let t : Fin 4 → ℕ → E4 → Quat :=
    fun i n z => ((l n : ℝ) ^ 2) • T i n z
  let a : Fin 4 → ℕ → E4 → Quat :=
    fun i n z => ((l n : ℝ) ^ 2) • A i n z
  have ht : ∀ i, StrongReadAt 3 c (t i) := fun i => (hread i).1
  have ha : ∀ i, StrongReadAt 3 c (a i) := fun i => (hread i).2
  obtain ⟨K, hK, hb⟩ := threeRows (B := t) (C := a) (T := t) ht ha ht
  have hnear : ∀ᶠ z in 𝓝 c, z ∈ O ∧ ∀ n i,
      ‖t i n z‖ ≤ K ∧ ‖a i n z‖ ≤ K := by
    filter_upwards [hO.mem_nhds hc, hb] with z hz h
    refine ⟨hz, ?_⟩
    intro n i
    obtain ⟨_, _, _, h₁, h₂, _⟩ := h n i
    exact ⟨h₁, h₂⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hnear
  have hinc : Metric.closedBall c (min r 1) ⊆ Metric.closedBall c r :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨min r 1, K, lt_min hr zero_lt_one, min_le_right _ _, ?_, hK, ?_⟩
  · exact fun _ hz => (hball (hinc hz)).1
  · exact fun _ hz => (hball (hinc hz)).2

/- At one index preserve every field, including the unscaled background.
Only the bounds and the domain of the last universal quantifier change. -/
private def physicalWindow {X Y : Type} (ι : X → Y) (L : ℕ → ℕ)
    (f : ℕ → X → ℝ) (U : Set Y) (K : ℝ) (n : ℕ) : Prop :=
    ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X, ι x ∈ U → ∃ z ∈ Metric.closedBall c ρ, f n x = (W z).re)

private theorem restrictWindow {X Y : Type} (ι : X → Y) (L : ℕ → ℕ)
    (f : ℕ → X → ℝ) (U V : Set Y) (K J : ℝ) (n : ℕ)
    (hV : V ⊆ U) (hJ : K ≤ J)
    (h : physicalWindow ι L f U K n) :
    physicalWindow ι L f V J n := by
  obtain ⟨c, ρ, O, W, B, T, A, hO, hρ, hball, hW, hrows, hlift⟩ := h
  refine ⟨c, ρ, O, W, B, T, A, hO, hρ, hball, hW, ?_, ?_⟩
  · intro z hz
    obtain ⟨hw, hdiff⟩ := hrows z hz
    refine ⟨hw, ?_⟩
    intro i
    obtain ⟨ht, ha, heq⟩ := hdiff i
    exact ⟨ht.trans hJ, ha.trans hJ, heq⟩
  · intro x hx
    exact hlift x (hV hx)

/- Specialize the derivative identity to one index without any extension
or replacement of the values on the boundary of the closed ball. -/
private theorem readWindow {X Y : Type} (ι : X → Y) (L : ℕ → ℕ)
    (f : ℕ → X → ℝ) (U : Set Y) (K : ℝ) (m : ℕ)
    (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
    (B T A : Fin 4 → E4 → Quat)
    (hO : IsOpen O) (hρ : ρ ≤ 1) (hball : Metric.closedBall c ρ ⊆ O)
    (hW : ContDiffOn ℝ 1 W O)
    (hdiff : ∀ z ∈ O, ‖W z‖ ≤ 2 ∧ ∀ i,
      fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ)) =
        T i z - B i z * W z + W z * (B i z + A i z))
    (hb : ∀ z ∈ Metric.closedBall c ρ, ∀ i,
      ‖((L m : ℝ) ^ 2) • T i z‖ ≤ K ∧ ‖((L m : ℝ) ^ 2) • A i z‖ ≤ K)
    (hlift : ∀ x : X, ι x ∈ U → ∃ z ∈ Metric.closedBall c ρ,
      f m x = (W z).re) :
    physicalWindow ι L f U K m := by
  refine ⟨c, ρ, O, W, B, T, A, hO, hρ, hball, hW, ?_, hlift⟩
  intro z hz
  obtain ⟨hw, heq⟩ := hdiff z (hball hz)
  refine ⟨hw, ?_⟩
  intro i
  obtain ⟨ht, ha⟩ := hb z hz i
  exact ⟨ht, ha, heq i⟩

/- First choose a common positive radius from the reads. Only then
specialize the lifting hypothesis, whose neighbourhood depends on ρ. -/
private theorem windowsAlong {X Y : Type} [MetricSpace Y]
    (ι : X → Y) (L : ℕ → ℕ) (f : ℕ → X → ℝ) (p : Y)
    (t : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
    (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat)
    (hO : IsOpen O) (hc : c ∈ O)
    (hread : ∀ i,
      StrongReadAt 3 c (fun n z => ((L (t n) : ℝ) ^ 2) • T i n z) ∧
      StrongReadAt 3 c (fun n z => ((L (t n) : ℝ) ^ 2) • A i n z))
    (hdata : ∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
      ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
        fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
          T i n z - B i z * W n z + W n z * (B i z + A i n z))
    (hlift : ∀ ρ : ℝ, 0 < ρ → ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ U →
        ∃ z ∈ Metric.closedBall c ρ, f (t n) x = (W n z).re) :
    ∃ (U : Set Y) (K : ℝ), IsOpen U ∧ p ∈ U ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, physicalWindow ι L f U K (t n) := by
  obtain ⟨ρ, K, hr, hρ, hball, hK, hb⟩ :=
    commonBall (L ∘ t) c O T A hO hc hread
  obtain ⟨U, hU, hp, hUread⟩ := hlift ρ hr
  refine ⟨U, K, hU, hp, hK, ?_⟩
  filter_upwards [hdata, hUread] with n hn hx
  exact readWindow ι L f U K (t n) c ρ O (W n) B
    (fun i => T i n) (fun i => A i n) hO hρ hball hn.1 hn.2
    (fun z hz => hb z hz n) hx

theorem every_strong_subsequence_supplies_one_eventual_physical_window :
    ∀ (X Y : Type) [MetricSpace Y] (ι : X → Y) (L : ℕ → ℕ)
      (f : ℕ → X → ℝ) (p : Y),
    (∀ s : ℕ → ℕ, StrictMono s →
      ∃ (v : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
        (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat),
        StrictMono v ∧ IsOpen O ∧ c ∈ O ∧
        (∀ i, StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • T i n z) ∧
          StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • A i n z)) ∧
        (∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
          ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
            fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i n z - B i z * W n z + W n z * (B i z + A i n z)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
          ∀ᶠ n in atTop, ∀ x : X, ι x ∈ U →
            ∃ z ∈ Metric.closedBall c ρ, f (s (v n)) x = (W n z).re)) →
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X, ι x ∈ U → ∃ z ∈ Metric.closedBall c ρ, f n x = (W z).re) := by
  intro X Y _ ι L f p h
  refine eventualFromSubsequences p (physicalWindow ι L f)
    (restrictWindow ι L f) ?_
  intro s hs
  obtain ⟨v, c, O, W, B, T, A, hv, hO, hc, hread, hdata, hlift⟩ := h s hs
  obtain ⟨U, K, hU, hp, hK, hgood⟩ :=
    windowsAlong ι L f p (s ∘ v) c O W B T A hO hc hread hdata hlift
  exact ⟨v, U, K, hv, hU, hp, hK, hgood⟩

private theorem checkedExpected :
  ∀ (X Y : Type) [MetricSpace Y] (ι : X → Y) (L : ℕ → ℕ)
      (f : ℕ → X → ℝ) (p : Y),
    (∀ s : ℕ → ℕ, StrictMono s →
      ∃ (v : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
        (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat),
        StrictMono v ∧ IsOpen O ∧ c ∈ O ∧
        (∀ i, StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • T i n z) ∧
          StrongReadAt 3 c (fun n z => ((L (s (v n)) : ℝ) ^ 2) • A i n z)) ∧
        (∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
          ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
            fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i n z - B i z * W n z + W n z * (B i z + A i n z)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
          ∀ᶠ n in atTop, ∀ x : X, ι x ∈ U →
            ∃ z ∈ Metric.closedBall c ρ, f (s (v n)) x = (W n z).re)) →
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X, ι x ∈ U → ∃ z ∈ Metric.closedBall c ρ, f n x = (W z).re) := every_strong_subsequence_supplies_one_eventual_physical_window

end KnotHolonomy.ProofExecution20261113.OriginalEveryStrongSubsequenceSuppliesOneEventualPhysicalWindow
