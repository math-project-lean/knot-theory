import KnotHolonomy.ProofExecution20261113.OriginalCompactLocalScalarApproximationsGiveAllTestsOnTheWholePhysicalGaugeChart
import KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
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
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open PositiveWeakJetLimits
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalCompactLocalScalarApproximationsGiveAllTestsOnTheWholePhysicalGaugeChart EndHigherCovariantJets EndTensorChartWeakGreen

namespace KnotHolonomy.ProofExecution20261113.OriginalLocallyApproximatedFullEndPairsHaveTheActualNativeWeakDerivativeAtEveryRank

universe u

private def LL (K : Set (Model 4)) (a : ℕ → Model 4 → ℝ) (f : Model 4 → ℝ) : Prop :=
  (∀ n, MemLp (a n) 2 (volume.restrict K)) ∧ MemLp f 2 (volume.restrict K) ∧
    Tendsto (fun n => eLpNorm (fun z => a n z - f z) 2 (volume.restrict K)) atTop (𝓝 0)

section
variable {K : Set (Model 4)} {a b : ℕ → Model 4 → ℝ} {f g : Model 4 → ℝ}

set_option maxHeartbeats 1800000 in
private theorem zeroLL (C : Set (Model 4)) :
    LL C (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => MemLp.zero', MemLp.zero', ?_⟩
  have hz : (fun _ : Model 4 => (0 : ℝ) - 0) = 0 := by funext z; simp
  simp only [hz, eLpNorm_zero]
  exact tendsto_const_nhds

set_option maxHeartbeats 1800000 in
private theorem addLL (ha : LL K a f) (hb : LL K b g) :
    LL K (fun n z => a n z + b n z) (fun z => f z + g z) := by
  refine ⟨fun n => (ha.1 n).add (hb.1 n), ha.2.1.add hb.2.1, ?_⟩
  have ht := ha.2.2.add hb.2.2
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  have e : (fun z => a n z + b n z - (f z + g z)) =
      (fun z => a n z - f z) + (fun z => b n z - g z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  change eLpNorm (fun z => a n z + b n z - (f z + g z)) 2 (volume.restrict K) ≤ _
  rw [e]
  exact eLpNorm_add_le (f := fun z => a n z - f z) (g := fun z => b n z - g z)
    (p := 2) (μ := volume.restrict K) (by norm_num)

set_option maxHeartbeats 1800000 in
private theorem subLL (ha : LL K a f) (hb : LL K b g) :
    LL K (fun n z => a n z - b n z) (fun z => f z - g z) := by
  refine ⟨fun n => (ha.1 n).sub (hb.1 n), ha.2.1.sub hb.2.1, ?_⟩
  have ht := ha.2.2.add hb.2.2
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  have e : (fun z => a n z - b n z - (f z - g z)) =
      (fun z => a n z - f z) - (fun z => b n z - g z) := by
    funext z
    simp only [Pi.sub_apply]
    ring
  change eLpNorm (fun z => a n z - b n z - (f z - g z)) 2 (volume.restrict K) ≤ _
  rw [e]
  exact eLpNorm_sub_le (f := fun z => a n z - f z) (g := fun z => b n z - g z)
    (p := 2) (μ := volume.restrict K) (by norm_num)

set_option maxHeartbeats 1800000 in
private theorem sumLL {ι : Type} (s : Finset ι)
    (v : ι → ℕ → Model 4 → ℝ) (w : ι → Model 4 → ℝ)
    (h : ∀ i, LL K (v i) (w i)) :
    LL K (fun n z => ∑ i ∈ s, v i n z) (fun z => ∑ i ∈ s, w i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zeroLL K
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using addLL (h i) ih

set_option maxHeartbeats 1800000 in
private theorem mulLL (hc : IsCompact K) (c : Model 4 → ℝ)
    (h : ContinuousOn c K) (ha : LL K a f) :
    LL K (fun n z => c z * a n z) (fun z => c z * f z) := by
  obtain ⟨B, hB⟩ := hc.bddAbove_image (continuous_norm.comp_continuousOn h)
  have hm := h.aestronglyMeasurable hc.measurableSet (μ := volume)
  have bound (w : Model 4 → ℝ) :
      ∀ᵐ z ∂(volume.restrict K), ‖c z * w z‖ ≤ B * ‖w z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB ⟨z, hz, rfl⟩) (norm_nonneg _)
  have prod (w : Model 4 → ℝ) (hw : MemLp w 2 (volume.restrict K)) :
      MemLp (fun z => c z * w z) 2 (volume.restrict K) :=
    hw.of_le_mul (hm.mul hw.aestronglyMeasurable) (bound w)
  refine ⟨fun n => prod _ (ha.1 n), prod _ ha.2.1, ?_⟩
  have ht := ENNReal.Tendsto.const_mul ha.2.2 (a := ENNReal.ofReal B)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  have e : (fun z => c z * a n z - c z * f z) =
      (fun z => c z * (a n z - f z)) := funext fun z => (mul_sub _ _ _).symm
  change eLpNorm (fun z => c z * a n z - c z * f z) 2 (volume.restrict K) ≤ _
  rw [e]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun z => c z * (a n z - f z)) (g := fun z => a n z - f z) (c := B)
    (μ := volume.restrict K)
    (hm.mul ((ha.1 n).sub ha.2.1).aestronglyMeasurable) (bound (fun z => a n z - f z)) 2

set_option maxHeartbeats 1800000 in
private theorem correctionLL {p r : ℕ} (hc : IsCompact K)
    (C : Fin r → Model 4 → ℝ) (Γ : Fin p → Fin 4 → Model 4 → ℝ)
    (hC : ∀ j, ContinuousOn (C j) K) (hΓ : ∀ s j, ContinuousOn (Γ s j) K)
    (d : ℕ → Model 4 → ℝ) (d₀ : Model 4 → ℝ)
    (v : Fin r → ℕ → Model 4 → ℝ) (v₀ : Fin r → Model 4 → ℝ)
    (w : Fin p → Fin 4 → ℕ → Model 4 → ℝ) (w₀ : Fin p → Fin 4 → Model 4 → ℝ)
    (hd : LL K d d₀) (hv : ∀ j, LL K (v j) (v₀ j))
    (hw : ∀ s j, LL K (w s j) (w₀ s j)) :
    LL K (fun n x => d n x - (∑ j, C j x * v j n x) +
        ∑ s, ∑ j, Γ s j x * w s j n x)
      (fun x => d₀ x - (∑ j, C j x * v₀ j x) +
        ∑ s, ∑ j, Γ s j x * w₀ s j x) := by
  have hconn := sumLL (K := K) (Finset.univ : Finset (Fin r))
    (fun j n x => C j x * v j n x)
    (fun j x => C j x * v₀ j x)
    (fun j => mulLL hc (C j) (hC j) (hv j))
  have hslot (s : Fin p) := sumLL (K := K) (Finset.univ : Finset (Fin 4))
    (fun j n x => Γ s j x * w s j n x)
    (fun j x => Γ s j x * w₀ s j x)
    (fun j => mulLL hc (Γ s j) (hΓ s j) (hw s j))
  have hslots := sumLL (K := K) (Finset.univ : Finset (Fin p))
    (fun s n x => ∑ j, Γ s j x * w s j n x)
    (fun s x => ∑ j, Γ s j x * w₀ s j x) hslot
  exact addLL (subLL hd hconn) hslots

set_option maxHeartbeats 1800000 in
private theorem localOnly (U : Set (Model 4)) (w : Model 4 → ℝ)
    (h : ∀ z ∈ U, ∃ C : Set (Model 4), IsCompact C ∧ z ∈ interior C ∧ C ⊆ U ∧
      ∃ v, LL C v w) : CovariantWeakSobolev.LocallyL2 U w := by
  refine (local_l2_limits_with_the_same_partial_integration_by_parts_give_the_whole_original_chart_identity
    U 0 w (fun _ => 0) ?_).1
  intro z hz
  obtain ⟨C, hc, hi, hs, v, hv⟩ := h z hz
  refine ⟨C, hc, hi, hs, v, fun _ _ => 0, hv, zeroLL C, ?_⟩
  intro n φ _ _ _
  simp only [zero_mul, map_zero, mul_zero, integral_zero, neg_zero]

end

set_option maxHeartbeats 1800000 in
theorem one_smooth_end_pair_on_each_regular_neighbourhood_suffices_for_every_original_covariant_test :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let U := fun q : P => CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let X := Model 4
    let m := fun K : Set X => (volume : Measure X).restrict K
    let Local := fun (K : Set X) (u : ℕ → X → ℝ) (f : X → ℝ) =>
      (∀ n, MemLp (u n) 2 (m K)) ∧ MemLp f 2 (m K) ∧
        Tendsto (fun n => eLpNorm (fun z => u n z - f z) 2 (m K)) atTop (𝓝 0)
    ∀ (g : ASDGeometry.Metric G) (A₀ : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A₀)
      {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (p : ℕ) (a : T p) (da : T (p+1)),
      let read := fun (p : ℕ) (A : T p) (q : P) (β : Fin p → Fin 4) (j : Fin r) =>
        CovariantWeakSobolev.tensorCoefficient F b A q β j
      (∀ (q : P) (z : X), z ∈ U q →
        ∃ K : Set X, IsCompact K ∧ z ∈ interior K ∧ K ⊆ U q ∧
          ∃ (A : ℕ → T p) (hA : ∀ n, CovariantSobolev.SmoothTensor F (A n)),
            (∀ β j, Local K (fun n => read p (A n) q β j) (read p a q β j)) ∧
            (∀ β j, Local K
              (fun n => read (p+1) (endFirstTensor E H g D.val (A n) (hA n)) q β j)
              (read (p+1) da q β j))) →
      CovariantWeakSobolev.WeakCovariantDerivative F g D.val b a da := by
  intro Knot disk G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P F V U T X m Local g A₀ D r b p a da read h
  refine ⟨?_, ?_, ?_⟩
  · intro q β l
    apply localOnly (U q) (read p a q β l)
    intro z hz
    obtain ⟨K, hc, hi, hs, A, hA, ha, hd⟩ := h q z hz
    exact ⟨K, hc, hi, hs, fun n => read p (A n) q β l, ha β l⟩
  · intro q β l
    apply localOnly (U q) (read (p+1) da q β l)
    intro z hz
    obtain ⟨K, hc, hi, hs, A, hA, ha, hd⟩ := h q z hz
    exact ⟨K, hc, hi, hs,
      fun n => read (p+1) (endFirstTensor E H g D.val (A n) (hA n)) q β l, hd β l⟩
  · intro q i β l
    let partialRead := fun (t : T p) (dt : T (p+1)) =>
      CovariantWeakSobolev.weakPartialCoefficient F g D.val b t dt q i β l
    refine (local_l2_limits_with_the_same_partial_integration_by_parts_give_the_whole_original_chart_identity
      (U q) (EuclideanSpace.basisFun (Fin 4) ℝ i) (read p a q β l) (partialRead a da) ?_).2.2
    intro z hz
    obtain ⟨K, hc, hi, hs, A, hA, ha, hd⟩ := h q z hz
    let dA := fun n => endFirstTensor E H g D.val (A n) (hA n)
    refine ⟨K, hc, hi, hs, fun n => read p (A n) q β l,
      fun n => partialRead (A n) (dA n), ha β l, ?_, ?_⟩
    · let C := fun j : Fin r => CovariantWeakSobolev.connectionCoefficient F D.val b q i l j
      let Γ := fun (s : Fin p) (j : Fin 4) (x : X) =>
        CovariantSobolev.christoffel g q x j i (β s)
      have hC (j : Fin r) : ContinuousOn (C j) K :=
        (nativeConnection_chartCoefficient_contDiffOn E H A₀ D q b i l j).continuousOn.mono hs
      have hΓ (s : Fin p) (j : Fin 4) : ContinuousOn (Γ s j) K :=
        (christoffel_contDiffOn_chartDomain E H g q j i (β s)).continuousOn.mono hs
      let γ : Fin (p+1) → Fin 4 := fun k => Fin.cases (motive := fun _ => Fin 4) i β k
      change ∀ (δ : Fin p → Fin 4) (j : Fin r),
        LL K (fun n => read p (A n) q δ j) (read p a q δ j) at ha
      change ∀ (δ : Fin (p+1) → Fin 4) (j : Fin r),
        LL K (fun n => read (p+1) (endFirstTensor E H g D.val (A n) (hA n)) q δ j)
          (read (p+1) da q δ j) at hd
      have htop := hd γ l
      have hbase := ha β
      have hslot (s : Fin p) (j : Fin 4) := ha (Function.update β s j) l
      change LL K (fun n => partialRead (A n) (dA n)) (partialRead a da)
      have corrected := correctionLL (K := K) (p := p) (r := r) hc C Γ hC hΓ
        (fun n => read (p+1) (endFirstTensor E H g D.val (A n) (hA n)) q γ l)
        (read (p+1) da q γ l)
        (fun j n => read p (A n) q β j) (fun j => read p a q β j)
        (fun s j n => read p (A n) q (Function.update β s j) l)
        (fun s j => read p a q (Function.update β s j) l)
        htop hbase hslot
      exact corrected
    · intro n test ht hct hst
      exact smoothEndTensor_native_weakPartial_ibp E H g A₀ D b (A n) (hA n) q i β l test
        ht hct (hst.trans hs)

end KnotHolonomy.ProofExecution20261113.OriginalLocallyApproximatedFullEndPairsHaveTheActualNativeWeakDerivativeAtEveryRank
