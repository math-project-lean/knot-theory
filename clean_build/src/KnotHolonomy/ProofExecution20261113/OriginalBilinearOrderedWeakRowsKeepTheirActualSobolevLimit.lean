import KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalLeibnizJetsHaveTheirActualNorm
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalBilinearOrderedWeakRowsKeepTheirActualSobolevLimit

universe u v w

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)

def ExpectedActualBilinearOrderedWeakRowsKeepTheirSameSobolevLimit : Prop :=
  ∀ (X : Type u) (Y : Type v) (Z : Type w)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [FiniteDimensional ℝ Z]
    (m : ℕ) (L : X →L[ℝ] Y →L[ℝ] Z) (F : ℕ → E4 → X) (G : ℕ → E4 → Y)
    (A : List (Fin 4) → E4 → X) (B : List (Fin 4) → E4 → Y),
    let δX := fun (s : List (Fin 4)) (f : E4 → X) =>
      s.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    let δY := fun (s : List (Fin 4)) (f : E4 → Y) =>
      s.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    let δZ := fun (s : List (Fin 4)) (f : E4 → Z) =>
      s.foldr (fun i g x => fderiv ℝ g x (S4StereographicMetric.basis i)) f
    let splits := fun (s : List (Fin 4)) =>
      s.foldr (fun i (ps : List (List (Fin 4) × List (Fin 4))) =>
        (ps.map (fun p => (i :: p.1, p.2))) ++ (ps.map (fun p => (p.1, i :: p.2)))) [([], [])]
    let H := fun s x => ((splits s).map (fun p => L (A p.1 x) (B p.2 x))).sum
    let Q := fun n x => L (F n x) (G n x)
    3 ≤ m →
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ Ball) →
    (∀ n, ContDiff ℝ ∞ (G n) ∧ HasCompactSupport (G n) ∧ tsupport (G n) ⊆ Ball) →
    (∀ s, s.length ≤ m → MemLp (A s) 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => δX s (F n) x - A s x) 2 volume) atTop (𝓝 0)) →
    (∀ s, s.length ≤ m → MemLp (B s) 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => δY s (G n) x - B s x) 2 volume) atTop (𝓝 0)) →
    (∀ s, s.length ≤ m → MemLp (H s) 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => δZ s (Q n) x - H s x) 2 volume) atTop (𝓝 0)) ∧
    (∀ s i, s.length < m → weakSixLocalDirection Set.univ (H s) (H (i :: s)) i)


set_option maxHeartbeats 18000000

open OriginalCompactFourDimensionalLeibnizJetsHaveTheirActualNorm
  (ExpectedActualCompactFourDimensionalLeibnizJetsHaveTheirSameNorm
    the_actual_compact_four_dimensional_leibniz_jets_have_their_same_norm)
open private orderedDerivative orderedSplits orderedNorm order_smooth order_support split_lengths from
  KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalLeibnizJetsHaveTheirActualNorm

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Word := List (Fin 4)

private theorem derivative_mem {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) (s : Word) :
    MemLp (orderedDerivative s f) 2 volume :=
  (order_smooth hf s).continuous.memLp_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) (order_support f s))

private theorem derivative_add {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : E4 → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : Word) :
    orderedDerivative s (f + g) = orderedDerivative s f + orderedDerivative s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change fderiv ℝ (orderedDerivative s (f + g)) x (S4StereographicMetric.basis i) = _
    rw [ih, fderiv_add ((order_smooth hf s).differentiable (by simp) x)
      ((order_smooth hg s).differentiable (by simp) x)]
    rfl

private theorem derivative_sub {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : E4 → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : Word) :
    orderedDerivative s (f - g) = orderedDerivative s f - orderedDerivative s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change fderiv ℝ (orderedDerivative s (f - g)) x (S4StereographicMetric.basis i) = _
    rw [ih, fderiv_sub ((order_smooth hf s).differentiable (by simp) x)
      ((order_smooth hg s).differentiable (by simp) x)]
    rfl

private theorem subtraction_support {V : Type u} [NormedAddCommGroup V]
    {f g : E4 → V} {K : Set E4} (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) :
    tsupport (f - g) ⊆ K := by
  rw [sub_eq_add_neg]
  exact (tsupport_add f (-g)).trans (union_subset hf (by simpa using hg))

private theorem ordered_norm_limit {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {l : Filter ι} (m : ℕ) (f : ι → E4 → V) (T : Word → ℝ)
    (h : ∀ s : Word, s.length ≤ m → Tendsto
      (fun n => (eLpNorm (orderedDerivative s (f n)) 2 volume).toReal) l (𝓝 (T s))) :
    Tendsto (fun n => orderedNorm m (f n)) l
      (𝓝 (∑ k : Fin (m + 1), ∑ a : Fin k.val → Fin 4, T (List.ofFn a))) := by
  unfold orderedNorm
  exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun a _ =>
    h (List.ofFn a) (by simpa only [List.length_ofFn] using Nat.lt_succ_iff.mp k.isLt)

private theorem ordered_norm_convergence {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (f : ℕ → E4 → V) (a : Word → E4 → V)
    (hSf : ∀ n, ContDiff ℝ ∞ (f n)) (hCf : ∀ n, HasCompactSupport (f n))
    (h : ∀ s : Word, s.length ≤ m → MemLp (a s) 2 volume ∧
      Tendsto (fun n => eLpNorm (orderedDerivative s (f n) - a s) 2 volume) atTop (𝓝 0)) :
    (∃ L : ℝ, Tendsto (fun n => orderedNorm m (f n)) atTop (𝓝 L)) ∧
    Tendsto (fun nk : ℕ × ℕ => orderedNorm m (f nk.1 - f nk.2)) atTop (𝓝 0) := by
  have hLp (s : Word) (n : ℕ) := derivative_mem (hSf n) (hCf n) s
  have hT (s : Word) (hs : s.length ≤ m) :
      Tendsto (fun n => (hLp s n).toLp (orderedDerivative s (f n))) atTop
        (𝓝 ((h s hs).1.toLp (a s))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hLp s) _ (h s hs).1).mpr (h s hs).2
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  refine ⟨⟨_, ordered_norm_limit m f (fun s => (eLpNorm (a s) 2 volume).toReal) ?_⟩, ?_⟩
  · intro s hs
    simpa only [Lp.norm_toLp] using (hT s hs).norm
  · suffices hzero : Tendsto
        (fun nk : ℕ × ℕ => orderedNorm m (f nk.1 - f nk.2)) atTop
        (𝓝 (∑ k : Fin (m + 1), ∑ _ : Fin k.val → Fin 4, (0 : ℝ))) by
      simpa only [Finset.sum_const_zero] using hzero
    apply ordered_norm_limit m _ (fun _ => 0)
    intro s hs
    have hDiff := ((hT s hs).comp hfst).sub ((hT s hs).comp hsnd)
    have hEq (nk : ℕ × ℕ) :
        (eLpNorm (orderedDerivative s (f nk.1 - f nk.2)) 2 volume).toReal =
          ‖(hLp s nk.1).toLp (orderedDerivative s (f nk.1)) -
            (hLp s nk.2).toLp (orderedDerivative s (f nk.2))‖ := by
      rw [derivative_sub (hSf nk.1) (hSf nk.2), ← (hLp s nk.1).toLp_sub (hLp s nk.2),
        Lp.norm_toLp]
    simpa only [Function.comp_def, sub_self, norm_zero, hEq] using hDiff.norm

private theorem subsequence_for_list {V : Type u} [NormedAddCommGroup V]
    {ι : Type*} (S : List ι) (f : ι → ℕ → E4 → V) (a : ι → E4 → V)
    (h : ∀ j ∈ S, TendstoInMeasure volume (f j) atTop (a j)) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᵐ x ∂volume, ∀ j ∈ S, Tendsto (fun n => f j (σ (τ n)) x) atTop (𝓝 (a j x)) := by
  induction S generalizing σ with
  | nil =>
    exact ⟨id, strictMono_id, ae_of_all _ (by simp)⟩
  | cons j S ih =>
    obtain ⟨k, hk, hj⟩ := ((h j (by simp)).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨l, hl, hS⟩ := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
      (σ ∘ k) (hσ.comp hk)
    refine ⟨k ∘ l, hk.comp hl, ?_⟩
    filter_upwards [hj, hS] with x hxj hxS
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact hxj.comp hl.tendsto_atTop
    · exact hxS i hmem

private theorem literal_sum_limit {V : Type u} [NormedAddCommGroup V]
    {ι : Type*} (S : List ι) (f : ι → ℕ → V) (a : ι → V)
    (h : ∀ j ∈ S, Tendsto (f j) atTop (𝓝 (a j))) :
    Tendsto (fun n => (S.map (fun j => f j n)).sum) atTop (𝓝 ((S.map a).sum)) := by
  induction S with
  | nil => simpa only [List.map_nil, List.sum_nil] using tendsto_const_nhds (x := (0 : V))
  | cons j S ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h j List.mem_cons_self).add (ih (fun i hi => h i (List.mem_cons_of_mem j hi)))

private theorem toLp_limit_is_literal {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : X →L[ℝ] Y →L[ℝ] Z) (S : List (Word × Word))
    (U : Word → ℕ → E4 → X) (V : Word → ℕ → E4 → Y) (a : Word → E4 → X) (b : Word → E4 → Y)
    (Q : ℕ → E4 → Z) (hQ : ∀ n, MemLp (Q n) 2 volume) (q : Lp Z 2 volume)
    (hq : Tendsto (fun n => (hQ n).toLp (Q n)) atTop (𝓝 q))
    (hFormula : ∀ n x, Q n x = (S.map (fun p => L (U p.1 n x) (V p.2 n x))).sum)
    (hU : ∀ p ∈ S, TendstoInMeasure volume (U p.1) atTop (a p.1))
    (hV : ∀ p ∈ S, TendstoInMeasure volume (V p.2) atTop (b p.2)) :
    (q : E4 → Z) =ᵐ[volume] (fun x => (S.map (fun p => L (a p.1 x) (b p.2 x))).sum) := by
  have hQstrong : Tendsto (fun n => eLpNorm (Q n - (q : E4 → Z)) 2 volume) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Q hQ _ (Lp.memLp q)).mp
      (by simpa only [Lp.toLp_coeFn] using hq)
    exact h
  obtain ⟨σ, hσ, hz⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hQstrong).exists_seq_tendsto_ae
  -- Keep the same subsequence for the complete limit and both sides of every split.
  obtain ⟨τ, hτ, hu⟩ :=
    subsequence_for_list S (fun p => U p.1) (fun p => a p.1) hU σ hσ
  obtain ⟨ρ, hρ, hv⟩ :=
    subsequence_for_list S (fun p => V p.2) (fun p => b p.2) hV (σ ∘ τ) (hσ.comp hτ)
  filter_upwards [hz, hu, hv] with x hx huX hvX
  have hProducts (p) (hp : p ∈ S) : Tendsto
      (fun n => L (U p.1 (σ (τ (ρ n))) x) (V p.2 (σ (τ (ρ n))) x))
      atTop (𝓝 (L (a p.1 x) (b p.2 x))) := by
    have hc : Continuous (fun y : X × Y => L y.1 y.2) :=
      (L.continuous.comp continuous_fst).clm_apply continuous_snd
    exact (hc.tendsto _).comp (((huX p hp).comp hρ.tendsto_atTop).prodMk_nhds (hvX p hp))
  have hsum := literal_sum_limit S _ _ hProducts
  have hsame := hx.comp ((hτ.comp hρ).tendsto_atTop)
  exact tendsto_nhds_unique hsame (by simpa only [Function.comp_def, hFormula] using hsum)

private theorem scalar_pair_limit {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (ψ : E4 → ℝ) (hψ : MemLp ψ 2 volume)
    (f : ℕ → E4 → V) (g : E4 → V) (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ψ x • f n x) atTop (𝓝 (∫ x, ψ x • g x)) := by
  let bil : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  let test := bil.lpPairing volume 2 2 (hψ.toLp ψ)
  have hPair (a : E4 → V) (ha : MemLp a 2 volume) :
      test (ha.toLp a) = ∫ x, ψ x • a x := by
    rw [show test (ha.toLp a) = bil.lpPairing volume 2 2 (hψ.toLp ψ) (ha.toLp a) from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp, ha.coeFn_toLp] with x hx hx'
    simp only [hx, hx', bil, ContinuousLinearMap.lsmul_apply]
  have hto := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf g hg).mpr ht
  simpa only [Function.comp_def, hPair] using (test.continuous.tendsto _).comp hto

private theorem smooth_pair {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f : E4 → V} (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) (i : Fin 4) :
    weakSixLocalDirection Set.univ f
      (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) i := by
  intro ψ hψ hC _
  let d := S4StereographicMetric.basis i
  let ψ' := fun x => fderiv ℝ ψ x d
  have hψLp : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hC
  have hψ'Lp : MemLp ψ' 2 volume :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hC.fderiv_apply _ _)
  have hfLp : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hK
  have hf'Lp : MemLp (fun x => fderiv ℝ f x d) 2 volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hK.fderiv_apply _ _)
  simp only [Measure.restrict_univ]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (memLp_one_iff_integrable.mp (hψ'Lp.smul hfLp))
    (memLp_one_iff_integrable.mp (hψLp.smul hf'Lp))
    (memLp_one_iff_integrable.mp (hψLp.smul hfLp))
    (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)

private theorem bilinear_limit
    (product : ExpectedActualCompactFourDimensionalLeibnizJetsHaveTheirSameNorm.{u,v,w}) :
    ExpectedActualBilinearOrderedWeakRowsKeepTheirSameSobolevLimit.{u,v,w} := by
  intro X Y Z _ _ _ _ _ _ _ _ _ _ _ _ m L F G A B δX δY δZ splits H Q hm hF hG hA hB
  obtain ⟨C, _, hProd⟩ := product X Y Z m hm
  obtain ⟨⟨Kf, hFNorm⟩, hDiffF⟩ := ordered_norm_convergence m F A
    (fun n => (hF n).1) (fun n => (hF n).2.1) hA
  obtain ⟨⟨Kg, hGNorm⟩, hDiffG⟩ := ordered_norm_convergence m G B
    (fun n => (hG n).1) (fun n => (hG n).2.1) hB
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hQC (n : ℕ) : ContDiff ℝ ∞ (Q n) := (L.contDiff.comp (hF n).1).clm_apply (hG n).1
  have hQK (n : ℕ) : HasCompactSupport (Q n) := by
    apply (hF n).2.1.mono
    intro x hx hzero
    exact hx (by change L (F n x) (G n x) = 0; rw [hzero, map_zero, zero_apply])
  have hQL (s : Word) (n : ℕ) := derivative_mem (hQC n) (hQK n) s
  have rows (s : Word) (hs : s.length ≤ m) :
      MemLp (H s) 2 volume ∧
      Tendsto (fun n => eLpNorm (orderedDerivative s (Q n) - H s) 2 volume) atTop (𝓝 0) := by
    let P := fun n => (hQL s n).toLp (orderedDerivative s (Q n))
    have hCau : CauchySeq P := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      have hbound (nk : ℕ × ℕ) :
          dist (P nk.1) (P nk.2) ≤
            C * ‖L‖ * orderedNorm m (F nk.1 - F nk.2) * orderedNorm m (G nk.1) +
              C * ‖L‖ * orderedNorm m (F nk.2) * orderedNorm m (G nk.1 - G nk.2) := by
        let f := F nk.1 - F nk.2
        let g := G nk.1 - G nk.2
        let a := fun x => L (f x) (G nk.1 x)
        let b := fun x => L (F nk.2 x) (g x)
        have hfs : ContDiff ℝ ∞ f := (hF nk.1).1.sub (hF nk.2).1
        have hgs : ContDiff ℝ ∞ g := (hG nk.1).1.sub (hG nk.2).1
        have hfK : HasCompactSupport f := (hF nk.1).2.1.sub (hF nk.2).2.1
        have hgK : HasCompactSupport g := (hG nk.1).2.1.sub (hG nk.2).2.1
        have ha := (hProd L f (G nk.1) hfs hfK (subtraction_support (hF nk.1).2.2 (hF nk.2).2.2)
          (hG nk.1).1 (hG nk.1).2.1 (hG nk.1).2.2 s hs).2
        have hb := (hProd L (F nk.2) g (hF nk.2).1 (hF nk.2).2.1 (hF nk.2).2.2
          hgs hgK (subtraction_support (hG nk.1).2.2 (hG nk.2).2.2) s hs).2
        have haS : ContDiff ℝ ∞ a := (L.contDiff.comp hfs).clm_apply (hG nk.1).1
        have hbS : ContDiff ℝ ∞ b := (L.contDiff.comp (hF nk.2).1).clm_apply hgs
        have haK : HasCompactSupport a := hfK.mono fun x hx h0 =>
          hx (by change L (f x) (G nk.1 x) = 0; rw [h0, map_zero, zero_apply])
        have hbK : HasCompactSupport b := (hF nk.2).2.1.mono fun x hx h0 =>
          hx (by change L (F nk.2 x) (g x) = 0; rw [h0, map_zero, zero_apply])
        have haL := derivative_mem haS haK s
        have hbL := derivative_mem hbS hbK s
        have haBound : ‖haL.toLp (orderedDerivative s a)‖ ≤
            C * ‖L‖ * orderedNorm m f * orderedNorm m (G nk.1) := by
          rw [Lp.norm_toLp (orderedDerivative s a) haL]
          exact ha
        have hbBound : ‖hbL.toLp (orderedDerivative s b)‖ ≤
            C * ‖L‖ * orderedNorm m (F nk.2) * orderedNorm m g := by
          rw [Lp.norm_toLp (orderedDerivative s b) hbL]
          exact hb
        have hQeq : Q nk.1 - Q nk.2 = a + b := by
          funext x
          change L (F nk.1 x) (G nk.1 x) - L (F nk.2 x) (G nk.2 x) =
            L (F nk.1 x - F nk.2 x) (G nk.1 x) + L (F nk.2 x) (G nk.1 x - G nk.2 x)
          simp only [map_sub, sub_apply]
          abel
        have hJetEq : orderedDerivative s (Q nk.1) - orderedDerivative s (Q nk.2) =
            orderedDerivative s a + orderedDerivative s b := by
          rw [← derivative_sub (hQC nk.1) (hQC nk.2), hQeq, derivative_add haS hbS]
        calc
          _ = (eLpNorm (orderedDerivative s (Q nk.1) - orderedDerivative s (Q nk.2)) 2 volume).toReal := by
            rw [dist_eq_norm, ← (hQL s nk.1).toLp_sub (hQL s nk.2), Lp.norm_toLp]
          _ = ‖(haL.add hbL).toLp (orderedDerivative s a + orderedDerivative s b)‖ := by
            rw [hJetEq, Lp.norm_toLp]
          _ = ‖haL.toLp (orderedDerivative s a) + hbL.toLp (orderedDerivative s b)‖ :=
            congrArg norm (haL.toLp_add hbL)
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add haBound hbBound)
      apply squeeze_zero (fun _ => dist_nonneg) hbound
      have hleft := ((tendsto_const_nhds (x := (C * ‖L‖))).mul hDiffF).mul (hGNorm.comp hfst)
      have hright := ((tendsto_const_nhds (x := (C * ‖L‖))).mul (hFNorm.comp hsnd)).mul hDiffG
      simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using hleft.add hright
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hCau
    have formula (n : ℕ) (x : E4) : orderedDerivative s (Q n) x =
        ((orderedSplits s).map (fun p =>
          L (orderedDerivative p.1 (F n) x) (orderedDerivative p.2 (G n) x))).sum :=
      congrFun (hProd L (F n) (G n) (hF n).1 (hF n).2.1 (hF n).2.2
        (hG n).1 (hG n).2.1 (hG n).2.2 s hs).1 x
    have hp (p : Word × Word) (hp : p ∈ orderedSplits s) : p.1.length ≤ m ∧ p.2.length ≤ m := by
      have h := split_lengths hp
      omega
    have literal : (q : E4 → Z) =ᵐ[volume] H s :=
      toLp_limit_is_literal L (orderedSplits s) (fun t n => orderedDerivative t (F n))
        (fun t n => orderedDerivative t (G n)) A B (fun n => orderedDerivative s (Q n)) (hQL s) q hq
        formula
        (fun p h => tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hA p.1 (hp p h).1).2)
        (fun p h => tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hB p.2 (hp p h).2).2)
    have hHL : MemLp (H s) 2 volume := (Lp.memLp q).ae_eq literal
    have hIdent : hHL.toLp (H s) = q := Lp.ext (hHL.coeFn_toLp.trans literal.symm)
    exact ⟨hHL, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (hQL s) _ hHL).mp (hIdent ▸ hq)⟩
  refine ⟨rows, ?_⟩
  intro s i hs ψ hψ hC _
  have hsi : (i :: s).length ≤ m := by simp only [List.length_cons]; omega
  have hs' : s.length ≤ m := hs.le
  let d := S4StereographicMetric.basis i
  let ψ' := fun x => fderiv ℝ ψ x d
  have hψL : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hC
  have hψ'L : MemLp ψ' 2 volume :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hC.fderiv_apply _ _)
  have hLeft := scalar_pair_limit ψ hψL (fun n => orderedDerivative (i :: s) (Q n))
    (H (i :: s)) (hQL (i :: s)) (rows (i :: s) hsi).1 (rows (i :: s) hsi).2
  have hRight := scalar_pair_limit ψ' hψ'L (fun n => orderedDerivative s (Q n))
    (H s) (hQL s) (rows s hs').1 (rows s hs').2
  have hSame (n : ℕ) :
      (∫ x, ψ x • orderedDerivative (i :: s) (Q n) x) =
        -(∫ x, ψ' x • orderedDerivative s (Q n) x) := by
    have h := smooth_pair (order_smooth (hQC n) s)
      ((hQK n).of_isClosed_subset (isClosed_tsupport _) (order_support _ s)) i
    have step := h ψ hψ hC (Set.subset_univ _)
    rw [Measure.restrict_univ] at step
    exact step
  simp only [Measure.restrict_univ]
  exact tendsto_nhds_unique hLeft (hRight.neg.congr (fun n => (hSame n).symm))

theorem the_actual_bilinear_ordered_weak_rows_keep_their_same_sobolev_limit :
    ExpectedActualBilinearOrderedWeakRowsKeepTheirSameSobolevLimit.{u,v,w} :=
  bilinear_limit the_actual_compact_four_dimensional_leibniz_jets_have_their_same_norm.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalBilinearOrderedWeakRowsKeepTheirActualSobolevLimit
