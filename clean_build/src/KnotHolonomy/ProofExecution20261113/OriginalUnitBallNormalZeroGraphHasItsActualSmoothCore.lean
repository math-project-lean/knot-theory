import KnotHolonomy.ProofExecution20261113.OriginalUnitBallFirstJetsHaveTheirActualForwardGreenTrace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallCapHasItsActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallCapReturnHasItsActualBoundedGraph

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore

def ExpectedActualNormalZeroBallSmoothCore : Prop :=
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
      (∀ (a : X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → ∀ i : Fin 4,
        Integrable (fun x : E4 => ψ x • a.val.2 i x) μ ∧
        Integrable (fun x : E4 => fderiv ℝ ψ x (b i) • a.val.1 x) μ ∧
        Integrable (fun θ : S => (ψ (θ : E4) * (θ : E4) i) • tr a θ) σ ∧
        (∫ x : E4, ψ x • a.val.2 i x ∂μ) +
          (∫ x : E4, fderiv ℝ ψ x (b i) • a.val.1 x ∂μ) =
          ∫ θ : S, (ψ (θ : E4) * (θ : E4) i) • tr a θ ∂σ) ∧
      let div := fun (a : Fin 4 → X) (x : E4) => ∑ i : Fin 4, (a i).val.2 i x
      let normal := fun (a : Fin 4 → X) (θ : S) => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ
      (∀ (a : Fin 4 → X) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • div a x ∂μ) +
          (∫ x : E4, ∑ i : Fin 4, fderiv ℝ ψ x (b i) • (a i).val.1 x ∂μ) =
          ∫ θ : S, ψ (θ : E4) • normal a θ ∂σ) ∧
      (∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        (∫ x : E4, div a x ∂μ) = 0 ∧
        ∀ i : Fin 4, (∫ x : E4, (a i).val.1 x ∂μ) =
          -(∫ x : E4, x i • div a x ∂μ)) ∧
      ∀ a : Fin 4 → X, normal a =ᵐ[σ] (0 : S → V) →
        ∃ (F : ℕ → Fin 4 → E4 → V) (v : ℕ → Fin 4 → X),
          (∀ n i, ContDiff ℝ ∞ (F n i) ∧ HasCompactSupport (F n i) ∧
            agrees (v n i).val (F n i)) ∧
          (∀ n x, x ∈ Metric.sphere (0 : E4) 1 → (∑ i : Fin 4, x i • F n i x) = 0) ∧
          Tendsto v atTop (nhds a)


open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half reflect reflectedSlot reflectionSign atBoundary flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V flatCollar extendedStrip)
open OriginalReflectedJetsHaveTheirActualSymmetricMollification (radius)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap interior collar piece ExpectedActualClosedBallCutoffPartition)
open OriginalUnitBallCapHasItsActualPaddedReturn (actualFlatCut reflectedFootprint ExpectedActualSupportedFlatCut)
open OriginalUnitBallCapReturnCarriesItsActualLpValues (flatInnerVolume)
open OriginalUnitBallCapReturnsItsActualCovariantSlots (returnValue returnJet forwardValue forwardJet ExpectedActualSmoothCapSlotReturn ExpectedSameActualCutSlotsCancelInverse)
open OriginalUnitBallCapReturnHasItsActualBoundedGraph (ballVolume ExpectedActualBoundedReturnGraph)
open scoped Pointwise

open private derivative_ibp from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension
open private mulLp mulLp_read from KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
open private radius_tendsto_zero from KnotHolonomy.ProofExecution20261113.OriginalReflectedJetsHaveTheirActualSymmetricMollification

private abbrev ballSet := Metric.ball (0 : E4) 1
private abbrev U (p : ℝ≥0∞) := Lp V p ballVolume
private abbrev Jets (p : ℝ≥0∞) := U p × (Fin 4 → U p)
private abbrev dslot {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : E4 → W) (k : Fin 4) (x : E4) := fderiv ℝ F x (S4StereographicMetric.basis k)

private abbrev agrees {p : ℝ≥0∞} (a : Jets p) (u : E4 → V) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[ballVolume] u ∧
    ∀ k, (fun x : E4 => a.2 k x) =ᵐ[ballVolume] dslot u k

private abbrev weakJets (p : ℝ≥0∞) : Set (Jets p) := {a |
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂ballVolume) =
      -(∫ x : E4, dslot ψ i x • a.1 x ∂ballVolume)}

private abbrev SmoothDensity {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (Jets p)) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (v n).val (F n)) ∧
    Tendsto v atTop (nhds a)

private structure PieceApproximation (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : Fin 4 → Jets p) (χ : E4 → ℝ) where
  smoothValue : ℕ → Fin 4 → E4 → V
  jets : ℕ → Fin 4 → Jets p
  limit : Fin 4 → Jets p
  smooth : ∀ n i, ContDiff ℝ ∞ (smoothValue n i) ∧ HasCompactSupport (smoothValue n i)
  reads : ∀ n i, agrees (jets n i) (smoothValue n i)
  normal : ∀ n x, x ∈ Metric.sphere (0 : E4) 1 → (∑ i : Fin 4, x i • smoothValue n i x) = 0
  limitValue : ∀ i, (fun x : E4 => (limit i).1 x) =ᵐ[ballVolume] fun x => χ x • (a i).1 x
  limitJet : ∀ k i, (fun x : E4 => (limit i).2 k x) =ᵐ[ballVolume]
    fun x => dslot χ k x • (a i).1 x + χ x • (a i).2 k x
  strong : Tendsto jets atTop (nhds limit)

set_option backward.isDefEq.respectTransparency false in
private theorem compact_smooth_jet_mem {p : ℝ≥0∞} (z : Jets p) (F : E4 → V)
    (hF : ContDiff ℝ ∞ F) (hReads : agrees z F) : z ∈ weakJets p := by
  intro ψ hψ hcψ hsψ i
  calc
    _ = ∫ x : E4, ψ x • dslot F i x ∂ballVolume :=
      integral_congr_ae ((hReads.2 i).mono fun x hx => congrArg (fun v : V => ψ x • v) hx)
    _ = -(∫ x : E4, dslot ψ i x • F x ∂ballVolume) := derivative_ibp F hF ψ hψ hcψ hsψ i
    _ = _ := congrArg Neg.neg (integral_congr_ae
      (hReads.1.symm.mono fun x hx => congrArg (fun v : V => dslot ψ i x • v) hx))

local instance : IsFiniteMeasureOnCompacts ballVolume := by
  unfold ballVolume
  infer_instance

private theorem scalar_weight_mem {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f ⊤ ballVolume := hf.continuous.memLp_of_hasCompactSupport hc

private theorem scalar_derivative_mem {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : Fin 4) : MemLp (dslot f k) ⊤ ballVolume :=
  ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) (S4StereographicMetric.basis k))

private def weightRow {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : E4 → ℝ}
    (hχ : MemLp χ ⊤ ballVolume) (hD : ∀ k, MemLp (dslot χ k) ⊤ ballVolume) (z : Jets p) : Jets p :=
  (mulLp hχ z.1, fun k => mulLp (hD k) z.1 + mulLp hχ (z.2 k))

private theorem weight_row_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : E4 → ℝ}
    (hχ : MemLp χ ⊤ ballVolume) (hD : ∀ k, MemLp (dslot χ k) ⊤ ballVolume) :
    Continuous (weightRow (p := p) hχ hD) :=
  ((mulLp hχ).continuous.comp continuous_fst).prodMk
    (continuous_pi fun k => ((mulLp (hD k)).continuous.comp continuous_fst).add
      ((mulLp hχ).continuous.comp ((continuous_apply k).comp continuous_snd)))

private theorem weight_row_reads {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : E4 → ℝ}
    (hχ : MemLp χ ⊤ ballVolume) (hD : ∀ k, MemLp (dslot χ k) ⊤ ballVolume)
    (z : Jets p) :
    ((fun x : E4 => (weightRow hχ hD z).1 x) =ᵐ[ballVolume] fun x => χ x • z.1 x) ∧
    ∀ k, (fun x : E4 => (weightRow hχ hD z).2 k x) =ᵐ[ballVolume]
      fun x => dslot χ k x • z.1 x + χ x • z.2 k x := by
  refine ⟨mulLp_read hχ z.1, fun k => ?_⟩
  exact (Lp.coeFn_add (mulLp (hD k) z.1) (mulLp hχ (z.2 k))).trans
    ((mulLp_read (hD k) z.1).add (mulLp_read hχ (z.2 k)))

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_weight_derivative (χ : E4 → ℝ) (F : E4 → V)
    (hχ : ContDiff ℝ ∞ χ) (hF : ContDiff ℝ ∞ F) (k : Fin 4) (x : E4) :
    dslot (fun y => χ y • F y) k x = dslot χ k x • F x + χ x • dslot F k x := by
  let _ : NormedSpace ℝ V := inferInstance
  change fderiv ℝ (fun y => χ y • F y) x (S4StereographicMetric.basis k) = _
  rw [fderiv_fun_smul (𝕜' := ℝ) (hχ.differentiable (by simp) x) (hF.differentiable (by simp) x)]
  exact add_comm _ _

set_option maxHeartbeats 1200000 in
private theorem interior_approximation {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (Jets p))
    (hDense : SmoothDensity X) (a : Fin 4 → X)
    (hPartition : ExpectedActualClosedBallCutoffPartition) :
    Nonempty (PieceApproximation p (fun i => (a i).val) interior) := by
  choose F v hv hvlim using fun i => hDense (a i)
  have hI : ContDiff ℝ ∞ interior := (hPartition.1 none).1
  have hIc : HasCompactSupport interior := (hPartition.1 none).2.1
  let hM := scalar_weight_mem hI hIc
  let hDM := scalar_derivative_mem hI hIc
  let Z := weightRow (p := p) hM hDM
  refine ⟨{
    smoothValue := fun n i x => interior x • F i n x
    jets := fun n i => Z (v i n).val
    limit := fun i => Z (a i).val
    smooth := ?_
    reads := ?_
    normal := ?_
    limitValue := fun i => (weight_row_reads hM hDM (a i).val).1
    limitJet := fun k i => (weight_row_reads hM hDM (a i).val).2 k
    strong := ?_ }⟩
  · intro n i
    exact ⟨hI.smul (hv i n).1, (hv i n).2.1.smul_left (f := interior)⟩
  · intro n i
    have h := weight_row_reads hM hDM (v i n).val
    refine ⟨h.1.trans ((hv i n).2.2.1.mono fun x hx =>
      congrArg (fun u : V => interior x • u) hx), fun k => h.2 k |>.trans ?_⟩
    filter_upwards [(hv i n).2.2.1, (hv i n).2.2.2 k] with x hf hd
    rw [hf, hd, smooth_weight_derivative interior (F i n) hI (hv i n).1]
  · intro n x hx
    have hNorm : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have hZero : interior x = 0 := by
      apply Function.notMem_support.mp
      intro h
      have hClose := hPartition.2.2.2.1 (subset_closure h)
      rw [Metric.mem_closedBall, dist_zero_right, hNorm] at hClose
      norm_num at hClose
    simp [hZero]
  · exact tendsto_pi_nhds.mpr fun i =>
      ((weight_row_continuous hM hDM).tendsto _).comp
        (continuous_subtype_val.tendsto (a i) |>.comp (hvlim i))

private abbrev FlatSlots (p : ℝ≥0∞) :=
  (Fin 4 → Lp V p (volume : Measure E)) × (Fin 4 → Fin 4 → Lp V p (volume : Measure E))

private abbrev BallSlots (p : ℝ≥0∞) := (Fin 4 → U p) × (Fin 4 → Fin 4 → U p)

private def rows {p : ℝ≥0∞} (z : BallSlots p) : Fin 4 → Jets p :=
  fun i => (z.1 i, fun k => z.2 k i)

private theorem continuous_rows {p : ℝ≥0∞} [Fact (1 ≤ p)] : Continuous (rows (p := p)) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
    (continuous_pi fun k => (continuous_apply_apply k i).comp continuous_snd)

private abbrev actualValue {p : ℝ≥0∞} (a : Fin 4 → Jets p) : Fin 4 → E4 → V :=
  fun i x => (a i).1 x

private abbrev actualJet {p : ℝ≥0∞} (a : Fin 4 → Jets p) : Fin 4 → Fin 4 → E4 → V :=
  fun k i x => (a i).2 k x

set_option maxHeartbeats 1600000 in
private theorem return_cap_approximation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 2 ∨ p = 3)
    (hReturn : ExpectedActualSmoothCapSlotReturn) (hCancel : ExpectedSameActualCutSlotsCancelInverse)
    (hBounded : ExpectedActualBoundedReturnGraph) (cap : Cap) (a : Fin 4 → Jets p)
    (K : Set E) (hK : IsCompact K) (hKS : K ⊆ extendedStrip)
    (u : ℕ → Fin 4 → E → V) (J : ℕ → Fin 4 → Fin 4 → E → V)
    (zₙ : ℕ → FlatSlots p) (z : FlatSlots p)
    (hu : ∀ n m, ContDiff ℝ ∞ (u n m) ∧ tsupport (u n m) ⊆ K)
    (hJ : ∀ n k i x, J n k i x = fderiv ℝ (u n i) x (flatBasis k))
    (hZero : ∀ n (y : E3), u n 0 (atBoundary y) = 0)
    (hReads : ∀ n, (∀ i, (fun x : E => (zₙ n).1 i x) =ᵐ[flatInnerVolume] u n i) ∧
      ∀ k i, (fun x : E => (zₙ n).2 k i x) =ᵐ[flatInnerVolume] J n k i)
    (hReadValue : ∀ i, (fun x : E => z.1 i x) =ᵐ[flatInnerVolume] forwardValue cap (actualValue a) i)
    (hReadJet : ∀ k i, (fun x : E => z.2 k i x) =ᵐ[flatInnerVolume]
      forwardJet cap (actualValue a) (actualJet a) k i)
    (hStrong : Tendsto zₙ atTop (nhds z)) :
    Nonempty (PieceApproximation p a (collar cap)) := by
  obtain ⟨P, hRead, hLim⟩ := hBounded cap p hp
  have hSmooth (n : ℕ) := hReturn cap K (u n) (J n) hK hKS (hu n) (hJ n) (hZero n)
  have hLimRead := hRead z (forwardValue cap (actualValue a))
    (forwardJet cap (actualValue a) (actualJet a)) hReadValue hReadJet
  have hIdentity := hCancel cap (actualValue a) (actualJet a)
  refine ⟨{
    smoothValue := fun n => returnValue cap (u n)
    jets := fun n => rows (P (zₙ n))
    limit := rows (P z)
    smooth := fun n i => ⟨((hSmooth n).1 i).1, ((hSmooth n).1 i).2.1⟩
    reads := ?_
    normal := fun n => (hSmooth n).2.2
    limitValue := fun i => (hLimRead.1 i).trans (ae_of_all _ (hIdentity.1 i))
    limitJet := fun k i => (hLimRead.2 k i).trans (ae_of_all _ (hIdentity.2 k i))
    strong := (continuous_rows.tendsto _).comp (hLim z zₙ hStrong) }⟩
  intro n i
  have h := hRead (zₙ n) (u n) (J n) (hReads n).1 (hReads n).2
  exact ⟨h.1 i, fun k => (h.2 k i).trans (ae_of_all _ fun x => ((hSmooth n).2.1 k i x).symm)⟩

private theorem inner_volume_le_half : flatInnerVolume ≤ (volume : Measure E).restrict half :=
  Measure.restrict_mono_set _ Set.inter_subset_left

private theorem padded_support_tail (hCuts : ExpectedActualSupportedFlatCut) :
    ∃ (K : Set E) (N : ℕ), IsCompact K ∧ K ⊆ extendedStrip ∧
      ∀ (cap : Cap) (n : ℕ),
        (tsupport (actualFlatCut cap) ∪ reflect '' tsupport (actualFlatCut cap)) +
          Metric.closedBall (0 : E) (radius (n + N)) ⊆ K := by
  obtain ⟨r, _, hr, hPadding, _, _, _, _⟩ := hCuts.2.2.2.2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp radius_tendsto_zero r hr
  refine ⟨reflectedFootprint + Metric.closedBall (0 : E) r, N,
    hCuts.1.add (isCompact_closedBall _ _), hPadding, ?_⟩
  intro cap n
  have hCap := (hCuts.2.2.2.1 cap).2.2.1
  have hrN : radius (n + N) ≤ r := by
    have h : dist (radius (n + N)) 0 < r := hN (n + N) (Nat.le_add_left N n)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  apply add_subset_add
  · apply union_subset hCap
    rintro _ ⟨x, hx, rfl⟩
    exact hCuts.2.2.1 (hCap hx)
  · exact Metric.closedBall_subset_closedBall hrN

private theorem read_sum {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    {z : ι → U p} {F : ι → E4 → V} (h : ∀ j, (fun x : E4 => z j x) =ᵐ[ballVolume] F j) :
    (fun x : E4 => (∑ j, z j) x) =ᵐ[ballVolume] fun x => ∑ j, F j x := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ z).trans ?_
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j

set_option maxHeartbeats 1600000 in
private theorem sum_partition_approximations {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (Jets p)) (hX : (X : Set (Jets p)) = weakJets p) (a : Fin 4 → X)
    (hPartition : ExpectedActualClosedBallCutoffPartition)
    (A : ∀ j : Option Cap, PieceApproximation p (fun i => (a i).val) (piece j)) :
    ∃ (F : ℕ → Fin 4 → E4 → V) (v : ℕ → Fin 4 → X),
      (∀ n i, ContDiff ℝ ∞ (F n i) ∧ HasCompactSupport (F n i) ∧ agrees (v n i).val (F n i)) ∧
      (∀ n x, x ∈ Metric.sphere (0 : E4) 1 → (∑ i : Fin 4, x i • F n i x) = 0) ∧
      Tendsto v atTop (nhds a) := by
  let F (n : ℕ) (i : Fin 4) (x : E4) : V := ∑ j : Option Cap, (A j).smoothValue n i x
  let Z (n : ℕ) (i : Fin 4) : Jets p := ∑ j : Option Cap, (A j).jets n i
  let limit (i : Fin 4) : Jets p := ∑ j : Option Cap, (A j).limit i
  have hSmooth (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (F n i) :=
    ContDiff.sum fun j _ => ((A j).smooth n i).1
  have hSupport (n : ℕ) (i : Fin 4) : HasCompactSupport (F n i) := by
    have hF : F n i = ∑ j : Option Cap, (A j).smoothValue n i := by
      funext x
      simp only [F, Finset.sum_apply]
    rw [hF]
    exact HasCompactSupport.finset_sum (s := Finset.univ) (fun j _ => ((A j).smooth n i).2)
  have hDer (n : ℕ) (k i : Fin 4) (x : E4) :
      dslot (F n i) k x = ∑ j : Option Cap, dslot ((A j).smoothValue n i) k x := by
    change fderiv ℝ (fun y => ∑ j : Option Cap, (A j).smoothValue n i y) x
      (S4StereographicMetric.basis k) = _
    rw [fderiv_fun_sum (fun j _ => (((A j).smooth n i).1.differentiable (by simp) x)), sum_apply]
  have hRead (n : ℕ) (i : Fin 4) : agrees (Z n i) (F n i) := by
    refine ⟨?_, fun k => ?_⟩
    · simpa only [Z, Prod.fst_sum, F] using read_sum (fun j => ((A j).reads n i).1)
    · have hDF : dslot (F n i) k = (fun x => ∑ j : Option Cap, dslot ((A j).smoothValue n i) k x) :=
        funext (hDer n k i)
      simpa only [Z, Prod.snd_sum, Finset.sum_apply, hDF] using
        read_sum (fun j => ((A j).reads n i).2 k)
  have hNormal (n : ℕ) (x : E4) (hx : x ∈ Metric.sphere (0 : E4) 1) :
      (∑ i : Fin 4, x i • F n i x) = 0 := by
    simp only [F, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => (A j).normal n x hx
  have hBall : ∀ᵐ x ∂ballVolume, x ∈ ballSet :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hBig (x : E4) (hx : x ∈ ballSet) : x ∈ Metric.ball (0 : E4) (17 / 16) :=
    Metric.ball_subset_ball (by norm_num) hx
  have hLimit (i : Fin 4) : limit i = (a i).val := by
    apply Prod.ext
    · apply Lp.ext
      change (fun x : E4 => (limit i).1 x) =ᵐ[ballVolume] fun x => (a i).val.1 x
      have hFrom := read_sum (fun j => (A j).limitValue i)
      simp only [limit, Prod.fst_sum]
      refine hFrom.trans ?_
      filter_upwards [hBall] with x hx
      rw [← Finset.sum_smul, hPartition.2.1 x (hBig x hx), one_smul]
    · funext k
      apply Lp.ext
      change (fun x : E4 => (limit i).2 k x) =ᵐ[ballVolume] fun x => (a i).val.2 k x
      have hFrom := read_sum (fun j => (A j).limitJet k i)
      simp only [limit, Prod.snd_sum, Finset.sum_apply]
      refine hFrom.trans ?_
      filter_upwards [hBall] with x hx
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
        hPartition.2.2.1 x (hBig x hx) k, hPartition.2.1 x (hBig x hx), zero_smul, one_smul, zero_add]
  let v (n : ℕ) (i : Fin 4) : X := ⟨Z n i, by
    have h : Z n i ∈ (X : Set (Jets p)) := by
      rw [hX]
      exact compact_smooth_jet_mem (Z n i) (F n i) (hSmooth n i) (hRead n i)
    exact h⟩
  refine ⟨F, v, fun n i => ⟨hSmooth n i, hSupport n i, hRead n i⟩, hNormal, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => Z n i) atTop (nhds (a i).val)
  rw [← hLimit i]
  exact tendsto_finsetSum _ fun j _ => ((continuous_apply i).tendsto _).comp (A j).strong

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
private theorem normal_zero_ball_impl (hBounded : ExpectedActualBoundedReturnGraph) :
    ExpectedActualNormalZeroBallSmoothCore := by
  dsimp only [ExpectedActualNormalZeroBallSmoothCore]
  intro p _ hp
  obtain ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, hGreen, hFlux, hMean⟩ :=
    OriginalUnitBallFirstJetsHaveTheirActualForwardGreenTrace.the_same_unit_ball_first_jets_have_their_actual_forward_green_trace p hp
  refine ⟨X, tr, hX, hClosed, hComplete, hUnique, hTrace, hDense, hGreen, hFlux, hMean, ?_⟩
  intro a hZero
  have hPartition := OriginalUnitBallHasItsActualInteriorAndCapPartition.the_original_unit_ball_has_its_actual_interior_and_cap_partition
  have hCuts := OriginalUnitBallCapHasItsActualPaddedReturn.the_same_partition_cap_has_its_flat_cut_and_padded_support
  have hReturn := OriginalUnitBallCapReturnsItsActualCovariantSlots.the_same_smooth_cap_returns_its_actual_covariant_slots
  have hCancel := OriginalUnitBallCapReturnsItsActualCovariantSlots.the_actual_forward_and_return_cut_slots_cancel_on_the_same_ball
  obtain ⟨η, _, hMollify⟩ :=
    OriginalNormalZeroBallCapHasItsActualSmoothCore.the_same_normal_zero_ball_cap_has_its_actual_smooth_core
  obtain ⟨K, N, hK, hKS, hSupport⟩ := padded_support_tail hCuts
  have hCaps (cap : Cap) : Nonempty (PieceApproximation p (fun i => (a i).val) (collar cap)) := by
    let χ := actualFlatCut cap
    let base : Fin 4 → Jets p := fun i => (a i).val
    let u₀ := forwardValue cap (actualValue base)
    let j₀ := forwardJet cap (actualValue base) (actualJet base)
    let U₀ := fun i => reflectedSlot (reflectionSign i) (u₀ i)
    let J₀ := fun k i => reflectedSlot (reflectionSign k * reflectionSign i) (j₀ k i)
    let u (n : ℕ) (i : Fin 4) (x : E) : V := ∫ y : E, η (n + N) y • U₀ i (x - y)
    let J (n : ℕ) (k i : Fin 4) (x : E) : V := ∫ y : E, η (n + N) y • J₀ k i (x - y)
    obtain ⟨hχ, hχc, hχs, _⟩ := hCuts.2.2.2.1 cap
    obtain ⟨hU, hJ, _, hHalfU, hHalfJ, hSmooth, hSlope, hZeroFlat,
      f, g, hf, hg, hfLim, hgLim⟩ :=
      hMollify p hp X tr hTrace hDense a hZero cap.1 cap.2 χ hχ hχc (hχs.trans hCuts.2.1)
    let zₙ (n : ℕ) : FlatSlots p := (f (n + N), g (n + N))
    let z : FlatSlots p := (fun i => (hU i).toLp (U₀ i), fun k i => (hJ k i).toLp (J₀ k i))
    refine return_cap_approximation hp hReturn hCancel hBounded cap base K hK hKS u J zₙ z
      (fun n i => ⟨(hSmooth (n + N) i).1, (hSmooth (n + N) i).2.2.1.trans (hSupport cap n)⟩)
      (fun n k i x => ((hSlope (n + N) k i).2.2.2 x).symm)
      (fun n => hZeroFlat (n + N))
      (fun n => ⟨fun i => ae_mono Measure.restrict_le_self (hf (n + N) i),
        fun k i => ae_mono Measure.restrict_le_self (hg (n + N) k i)⟩)
      (fun i => ?_) (fun k i => ?_) ?_
    · have hRead : (fun x : E => z.1 i x) =ᵐ[(volume : Measure E).restrict half] U₀ i :=
        ae_mono Measure.restrict_le_self (hU i).coeFn_toLp
      exact ae_mono inner_volume_le_half (hRead.trans (hHalfU i))
    · have hRead : (fun x : E => z.2 k i x) =ᵐ[(volume : Measure E).restrict half] J₀ k i :=
        ae_mono Measure.restrict_le_self (hJ k i).coeFn_toLp
      exact ae_mono inner_volume_le_half (hRead.trans (hHalfJ k i))
    · exact (hfLim.prodMk_nhds hgLim).comp (tendsto_add_atTop_nat N)
  have hAll : ∀ j : Option Cap, Nonempty (PieceApproximation p (fun i => (a i).val) (piece j))
    | none => interior_approximation X hDense a hPartition
    | some cap => hCaps cap
  exact sum_partition_approximations X hX a hPartition fun j => Classical.choice (hAll j)

theorem the_same_unit_ball_normal_zero_graph_has_its_actual_smooth_core :
    ExpectedActualNormalZeroBallSmoothCore :=
  normal_zero_ball_impl
    OriginalUnitBallCapReturnHasItsActualBoundedGraph.the_same_cap_return_is_bounded_on_the_actual_whole_ball_graph

#print axioms the_same_unit_ball_normal_zero_graph_has_its_actual_smooth_core


end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNormalZeroGraphHasItsActualSmoothCore
