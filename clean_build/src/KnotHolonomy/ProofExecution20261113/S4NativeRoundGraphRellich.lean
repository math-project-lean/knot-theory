import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeSobolevGraphHilbert
import KnotHolonomy.ProofExecution20261113.S4NativeRegularityBallSquaredPartition
import KnotHolonomy.ProofExecution20261113.ComplexFiniteChartCompactAssembly
import KnotHolonomy.ProofExecution20261113.S4SmoothCutoffRoundEnergy
import KnotHolonomy.ProofExecution20261113.S4CompactRoundEnergyChartImage
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeRoundGraphRellich

universe u v

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory ENNReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B402:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0c1096bd2ded_B402_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B402" then
    IO.FS.withFile "B402_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev μ := S4RoundVolume.roundVolume
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev X (p : S4) (k : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single k (1 : ℝ))
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev ChartL2 := Lp Coordinates 2 (volume : Measure E4)

private abbrev CommonBase (E : NativeSU2Bundle.{u} S4) (a : S4) : Set S4 :=
  plusBase E a a ∩ minusBase E a a

private theorem common_base_open (E : NativeSU2Bundle.{u} S4) (a : S4) :
    IsOpen (CommonBase E a) := by
  exact ((plusChart a).open_baseSet.inter (fundamentalChart E a).open_baseSet).inter
    ((minusChart a).open_baseSet.inter (fundamentalChart E a).open_baseSet)

private theorem has_closed_ball (E : NativeSU2Bundle.{u} S4) (a : S4) (c : Bool) (x₀ : E4)
    (hx₀ : sphereMap c x₀ ∈ CommonBase E a) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ sphereMap c ⁻¹' CommonBase E a ∧ True := by
  have hO := (common_base_open E a).preimage (sphereMap_smooth c ∞).continuous
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  refine ⟨r / 2, by positivity, ?_, trivial⟩
  intro y hy
  have hy' : dist y x₀ ≤ r / 2 := Metric.mem_closedBall.mp hy
  exact hBall (Metric.mem_ball.mpr (hy'.trans_lt (by linarith)))

private theorem tsupport_square_subset (ψ : S4 → ℝ) :
    tsupport (fun p => ψ p ^ 2) ⊆ tsupport ψ := by
  apply closure_mono
  intro p hp hzero
  exact hp (by simp [hzero])

section SectionAlgebra

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]

private abbrev NativeSection (V : S4 → Type u) := (p : S4) → V p
private abbrev NativeSec (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev qS (s : RoundL2Raw V) : NativeSec V :=
  Quotient.mk (roundL2SectionSetoid V) s

variable [NormedAddCommGroup (NativeSec V)]

private theorem raw_finset_sum {m : ℕ}
    (hZero : ∃ z : RoundL2Raw V, qS z = (0 : NativeSec V) ∧ ∀ᵐ p ∂μ, z.1 p = 0)
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qS r = qS s + qS t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    (f : Fin m → RoundL2Raw V) (K : Finset (Fin m)) :
    ∃ z : RoundL2Raw V, qS z = (∑ k ∈ K, qS (f k)) ∧
      ∀ᵐ p ∂μ, z.1 p = ∑ k ∈ K, (f k).1 p := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using hZero
  | insert k K hk ih =>
      obtain ⟨t, htQ, ht⟩ := ih
      obtain ⟨z, hzQ, hz⟩ := hAdd (f k) t
      refine ⟨z, ?_, ?_⟩
      · rw [hzQ, htQ, Finset.sum_insert hk]
      · filter_upwards [hz, ht] with p hzp htp
        rw [hzp, htp, Finset.sum_insert hk]

variable [∀ p, NormedSpace ℂ (V p)] [NormedSpace ℂ (NativeSec V)]

private theorem raw_difference_norm_sq
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qS r = qS s + qS t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    (hSmul : ∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      qS r = a • qS s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p)
    (hNorm : ∀ s : RoundL2Raw V, ‖qS s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ)
    (s t : RoundL2Raw V) :
    ‖qS s - qS t‖ ^ 2 = ∫ p : S4, ‖s.1 p - t.1 p‖ ^ 2 ∂μ := by
  obtain ⟨t', ht'Q, ht'⟩ := hSmul (-1 : ℂ) t
  obtain ⟨r, hrQ, hr⟩ := hAdd s t'
  have hDiff : qS r = qS s - qS t := by rw [hrQ, ht'Q, neg_one_smul, sub_eq_add_neg]
  calc
    ‖qS s - qS t‖ ^ 2 = ‖qS r‖ ^ 2 := congrArg (fun z : NativeSec V => ‖z‖ ^ 2) hDiff.symm
    _ = ∫ p : S4, ‖r.1 p‖ ^ 2 ∂μ := hNorm r
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hr, ht'] with p hrp htp
      simp only [hrp, htp, neg_one_smul, sub_eq_add_neg]

end SectionAlgebra

run_cmd recordBoundary "ORIGINAL_PARTITION_BALLS_AND_QUOTIENT_ALGEBRA_READY"

section Patches

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
variable [VectorBundle ℝ TensorModel V]

private abbrev SmoothSection (s : NativeSection V) :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p))

private abbrev RoundEnergy (D : CovariantDerivative (𝓡 4) TensorModel V) (s : NativeSection V) :=
  (∫ p : S4, ‖s p‖ ^ 2 ∂μ) + (∫ p : S4, ∑ i : Fin 5, ‖D s p (X p i)‖ ^ 2 ∂μ)

private abbrev Supported (D : CovariantDerivative (𝓡 4) TensorModel V)
    (c : Bool) (K : Set E4) (s : NativeSection V) :=
  ∀ p : S4, p ∉ sphereMap c '' K → s p = 0 ∧ ∀ v : Tangent p, D s p v = 0

private abbrev CutoffEstimates (D : CovariantDerivative (𝓡 4) TensorModel V)
    (χ : S4 → ℝ) (N : ℝ) :=
  ∀ σ : NativeSection V, SmoothSection σ →
    let τ := fun p : S4 => χ p • σ p;
    SmoothSection τ ∧
    (∀ (p : S4) (v : Tangent p), D τ p v = χ p • D σ p v + mvfderiv (𝓡 4) χ p v • σ p) ∧
    (∀ p : S4, p ∉ tsupport χ → τ p = 0 ∧ ∀ v : Tangent p, D τ p v = 0) ∧
    ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
      (∀ p : S4, s.1 p = τ p ∧ j.1 p = D τ p) ∧
      (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) + (∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ≤
        N * RoundEnergy D σ

private abbrev ChartEstimates (D : CovariantDerivative (𝓡 4) TensorModel V)
    (supported : NativeSection V → Prop) (rep : NativeSection V → ChartL2 → Prop) :=
  (∀ σ : NativeSection V, SmoothSection σ → supported σ → ∃! z : ChartL2, rep σ z) ∧
  (∀ R : ℝ, 0 ≤ R → IsCompact (closure {z : ChartL2 | ∃ σ : NativeSection V,
    SmoothSection σ ∧ supported σ ∧ RoundEnergy D σ ≤ R ∧ rep σ z})) ∧
  (∀ (σ τ : NativeSection V) (z z' : ChartL2), SmoothSection σ → SmoothSection τ →
    supported σ → supported τ → rep σ z → rep τ z' →
    (∫ p : S4, ‖σ p - τ p‖ ^ 2 ∂μ) ≤ 16 * ‖z - z'‖ ^ 2)

private structure Patch (D : CovariantDerivative (𝓡 4) TensorModel V) where
  cutoff : S4 → ℝ
  bound : ℝ
  bound_pos : 0 < bound
  supported : NativeSection V → Prop
  rep : NativeSection V → ChartL2 → Prop
  cutoff_raw : ∀ σ : NativeSection V, SmoothSection σ →
    ∃ t : RoundL2Raw V, (∀ p, t.1 p = cutoff p • σ p) ∧ SmoothSection t.1 ∧
      supported t.1 ∧ RoundEnergy D t.1 ≤ bound * RoundEnergy D σ
  chart : ChartEstimates D supported rep

private def makePatch (D : CovariantDerivative (𝓡 4) TensorModel V)
    (χ : S4 → ℝ) (N : ℝ) (hN : 0 < N)
    (c : Bool) (K : Set E4) (hχSupport : tsupport χ ⊆ sphereMap c '' K)
    (hCutoff : CutoffEstimates D χ N)
    (rep : NativeSection V → ChartL2 → Prop)
    (hChart : ChartEstimates D (Supported D c K) rep) : Patch D where
  cutoff := χ
  bound := N
  bound_pos := hN
  supported := Supported D c K
  rep := rep
  cutoff_raw := by
    intro σ hσ
    obtain ⟨hsmooth, _, hsupp, t, j, hp, henergy⟩ := hCutoff σ hσ
    have hPoint : t.1 = (fun p : S4 => χ p • σ p) := funext fun p => (hp p).1
    refine ⟨t, fun p => (hp p).1, hPoint.symm ▸ hsmooth, ?_, ?_⟩
    · rw [hPoint]
      exact fun p hp' => hsupp p (fun h => hp' (hχSupport h))
    · have hJets : (∫ p : S4, ∑ i : Fin 5, ‖D t.1 p (X p i)‖ ^ 2 ∂μ) =
          ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun p => ?_
        have heq : j.1 p = D t.1 p := by simpa only [hPoint] using (hp p).2
        simp only [heq]
      exact (show (∫ p : S4, ‖t.1 p‖ ^ 2 ∂μ) +
        (∫ p : S4, ∑ i : Fin 5, ‖D t.1 p (X p i)‖ ^ 2 ∂μ) ≤ N * RoundEnergy D σ by
          rw [hJets]
          exact henergy)
  chart := hChart

run_cmd recordBoundary "ACTUAL_CUTOFF_AND_LOCAL_CHART_PATCH_INTERFACE_READY"

variable [∀ p, NormedSpace ℂ (V p)]
variable [gS : NormedAddCommGroup (NativeSec V)] [NormedSpace ℂ (NativeSec V)]

local instance b402NativeSecTopology : TopologicalSpace (NativeSec V) :=
  gS.toMetricSpace.toUniformSpace.toTopologicalSpace

variable [CompleteSpace (NativeSec V)]

private theorem rellich_from_native_patches {H : Type v} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (hZero : ∃ z : RoundL2Raw V, qS z = (0 : NativeSec V) ∧ ∀ᵐ p ∂μ, z.1 p = 0)
    (hAdd : ∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
      qS r = qS s + qS t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p)
    (hSmul : ∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
      qS r = a • qS s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p)
    (hNorm : ∀ s : RoundL2Raw V, ‖qS s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ)
    (core : Set H) (hDense : Dense core) (incl : H →L[ℂ] NativeSec V)
    (hCore : ∀ x ∈ core, ∃ s : RoundL2Raw V,
      SmoothSection s.1 ∧ incl x = qS s ∧ RoundEnergy D s.1 = ‖x‖ ^ 2)
    {m : ℕ} (patch : Fin m → Patch D)
    (hUnity : ∀ p : S4, (∑ k : Fin m, (patch k).cutoff p) = 1) :
    ∀ x : ℕ → H, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : NativeSec V) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => incl (x (φ n))) atTop (𝓝 y) := by
  classical
  have hCoreRaw (x : core) : ∃ s : RoundL2Raw V,
      SmoothSection s.1 ∧ incl x.1 = qS s ∧ RoundEnergy D s.1 = ‖x.1‖ ^ 2 :=
    hCore x.1 x.2
  choose s hs hi he using hCoreRaw
  have hCutRaw (k : Fin m) (x : core) := (patch k).cutoff_raw (s x).1 (hs x)
  choose t ht hts htp hte using hCutRaw
  have hReadout (k : Fin m) (x : core) : ∃ z : ChartL2, (patch k).rep (t k x).1 z :=
    ((patch k).chart.1 (t k x).1 (hts k x) (htp k x)).exists
  choose z hz using hReadout
  let read (k : Fin m) (x : H) : ChartL2 := if hx : x ∈ core then z k ⟨x, hx⟩ else 0
  have hRecon (x : core) : incl x.1 = ∑ k, qS (t k x) := by
    obtain ⟨sumRaw, hsumQ, hsum⟩ := raw_finset_sum hZero hAdd (fun k => t k x) Finset.univ
    have hEq : ∀ᵐ p ∂μ, sumRaw.1 p = (s x).1 p := by
      filter_upwards [hsum] with p hp
      calc
        sumRaw.1 p = ∑ k : Fin m, (t k x).1 p := hp
        _ = ∑ k : Fin m, (patch k).cutoff p • (s x).1 p :=
          Finset.sum_congr rfl fun k _ => ht k x p
        _ = (∑ k : Fin m, (patch k).cutoff p) • (s x).1 p := Finset.sum_smul.symm
        _ = (s x).1 p := by rw [hUnity p, one_smul]
    have hSame : qS sumRaw = qS (s x) :=
      Quotient.sound ((roundL2SectionSetoid_value V sumRaw (s x)).mpr hEq)
    exact (hi x).trans (hSame.symm.trans hsumQ)
  have hLocalBound (k : Fin m) (x y : core) :
      ‖qS (t k x) - qS (t k y)‖ ≤ 4 * ‖z k x - z k y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    rw [raw_difference_norm_sq hAdd hSmul hNorm]
    have hInv := (patch k).chart.2.2 (t k x).1 (t k y).1 (z k x) (z k y)
      (hts k x) (hts k y) (htp k x) (htp k y) (hz k x) (hz k y)
    calc
      _ ≤ 16 * ‖z k x - z k y‖ ^ 2 := hInv
      _ = _ := by ring
  have hGlobalBound (x : H) (hx : x ∈ core) (y : H) (hy : y ∈ core) :
      ‖incl x - incl y‖ ≤ 4 * (∑ k : Fin m, ‖read k x - read k y‖) := by
    have hRx : incl x = ∑ k, qS (t k ⟨x, hx⟩) := hRecon ⟨x, hx⟩
    have hRy : incl y = ∑ k, qS (t k ⟨y, hy⟩) := hRecon ⟨y, hy⟩
    rw [hRx, hRy, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k : Fin m, ‖qS (t k ⟨x, hx⟩) - qS (t k ⟨y, hy⟩)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin m, 4 * ‖read k x - read k y‖ := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [read, dif_pos hx, dif_pos hy] using hLocalBound k ⟨x, hx⟩ ⟨y, hy⟩
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hCompact (k : Fin m) :
      IsCompact (closure (read k '' (core ∩ Metric.closedBall (0 : H) 2))) := by
    let R := 4 * (patch k).bound
    have hR : 0 ≤ R := mul_nonneg (by norm_num) (patch k).bound_pos.le
    have hEnvelope := (patch k).chart.2.1 R hR
    apply hEnvelope.of_isClosed_subset isClosed_closure
    apply closure_mono
    rintro _ ⟨x, ⟨hx, hxB⟩, rfl⟩
    let x' : core := ⟨x, hx⟩
    have hxNorm : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hxB
    have hxSq : ‖x‖ ^ 2 ≤ 4 := by
      calc
        ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxNorm 2
        _ = 4 := by norm_num
    have hEnergy : RoundEnergy D (t k x').1 ≤ R := by
      calc
        _ ≤ (patch k).bound * RoundEnergy D (s x').1 := hte k x'
        _ = (patch k).bound * ‖x‖ ^ 2 := by rw [he x']
        _ ≤ (patch k).bound * 4 := mul_le_mul_of_nonneg_left hxSq (patch k).bound_pos.le
        _ = R := mul_comm _ _
    refine ⟨(t k x').1, hts k x', htp k x', hEnergy, ?_⟩
    simpa only [read, dif_pos hx, x'] using hz k x'
  exact ComplexFiniteChartCompactAssembly.compact_embedding_from_dense_finite_chart_readouts
    H (NativeSec V) ChartL2 incl core hDense m read 4 (by norm_num) hGlobalBound hCompact

end Patches

run_cmd recordBoundary "EXACT_NATIVE_FINITE_ASSEMBLY_READY"

private theorem actual_plus_patch_family :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let V := TwistedPlus E;
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  ∃ (m : ℕ) (patch : Fin m → Patch D),
    ∀ p : S4, (∑ k : Fin m, (patch k).cutoff p) = 1 := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian _V D
  classical
  let V := TwistedPlus E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  obtain ⟨m, a, c, center, radius, ψ, hBall, _, hUnity, _⟩ :=
    S4NativeRegularityBallSquaredPartition.exists_native_regular_ball_squared_partition
      E (fun _ _ _ _ => True) (has_closed_ball E)
  have hPatches (k : Fin m) : ∃ patch : Patch D,
      patch.cutoff = (fun p : S4 => ψ k p ^ 2) := by
    obtain ⟨_, hSub, _, hψ, hψSupp, _, _, _⟩ := hBall k
    let χ : S4 → ℝ := fun p => ψ k p ^ 2
    have hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ := hψ.pow 2
    let K := Metric.closedBall (center k) (radius k)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hSub' : K ⊆ sphereMap (c k) ⁻¹' S4LocalTwistedCharts.plusBase E (a k) (a k) :=
      fun _ hx => (hSub hx).1
    have hχSupp : tsupport χ ⊆ sphereMap (c k) '' K :=
      (tsupport_square_subset (ψ k)).trans (hψSupp.trans (Set.image_mono Metric.ball_subset_closedBall))
    let e := S4LocalTwistedCharts.plusChart (a k)
    let column (j : Column) (p : S4) : V p :=
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a k) j.2 p)
    let coord (p : S4) (w : V p) : Coordinates :=
      WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) w)
    let rep (σ : NativeSection V) (z : ChartL2) : Prop :=
      (fun x : E4 => z x) =ᵐ[(volume : Measure E4)] fun x : E4 =>
        coord (sphereMap (c k) x) (σ (sphereMap (c k) x))
    have hCharts : ChartEstimates D (Supported D (c k) K) rep :=
      S4CompactRoundEnergyChartImage.plus_compact_round_energy_chart_image
        E A hA hC hHermitian (a k) (a k) (c k) K hK hSub'
    have hCutoff : ∃ N : ℝ, 0 < N ∧ CutoffEstimates D χ N :=
      S4SmoothCutoffRoundEnergy.plus_smooth_cutoff_round_energy E A hA hC χ hχ
    obtain ⟨N, hN, hCut⟩ := hCutoff
    exact ⟨makePatch D χ N hN (c k) K hχSupp hCut rep hCharts, rfl⟩
  choose patch hCutoff using hPatches
  have hPartition (p : S4) : (∑ k, (patch k).cutoff p) = 1 := by
    simpa only [hCutoff] using hUnity p
  exact ⟨m, patch, hPartition⟩

run_cmd recordBoundary "PLUS_ACTUAL_PATCH_FAMILY_READY"

private theorem actual_minus_patch_family :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let V := TwistedMinus E;
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  ∃ (m : ℕ) (patch : Fin m → Patch D),
    ∀ p : S4, (∑ k : Fin m, (patch k).cutoff p) = 1 := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian _V D
  classical
  let V := TwistedMinus E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  obtain ⟨m, a, c, center, radius, ψ, hBall, _, hUnity, _⟩ :=
    S4NativeRegularityBallSquaredPartition.exists_native_regular_ball_squared_partition
      E (fun _ _ _ _ => True) (has_closed_ball E)
  have hPatches (k : Fin m) : ∃ patch : Patch D,
      patch.cutoff = (fun p : S4 => ψ k p ^ 2) := by
    obtain ⟨_, hSub, _, hψ, hψSupp, _, _, _⟩ := hBall k
    let χ : S4 → ℝ := fun p => ψ k p ^ 2
    have hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ := hψ.pow 2
    let K := Metric.closedBall (center k) (radius k)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hSub' : K ⊆ sphereMap (c k) ⁻¹' S4LocalTwistedCharts.minusBase E (a k) (a k) :=
      fun _ hx => (hSub hx).2
    have hχSupp : tsupport χ ⊆ sphereMap (c k) '' K :=
      (tsupport_square_subset (ψ k)).trans (hψSupp.trans (Set.image_mono Metric.ball_subset_closedBall))
    let e := S4LocalTwistedCharts.minusChart (a k)
    let column (j : Column) (p : S4) : V p :=
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a k) j.2 p)
    let coord (p : S4) (w : V p) : Coordinates :=
      WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) w)
    let rep (σ : NativeSection V) (z : ChartL2) : Prop :=
      (fun x : E4 => z x) =ᵐ[(volume : Measure E4)] fun x : E4 =>
        coord (sphereMap (c k) x) (σ (sphereMap (c k) x))
    have hCharts : ChartEstimates D (Supported D (c k) K) rep :=
      S4CompactRoundEnergyChartImage.minus_compact_round_energy_chart_image
        E A hA hC hHermitian (a k) (a k) (c k) K hK hSub'
    have hCutoff : ∃ N : ℝ, 0 < N ∧ CutoffEstimates D χ N :=
      S4SmoothCutoffRoundEnergy.minus_smooth_cutoff_round_energy E A hA hC χ hχ
    obtain ⟨N, hN, hCut⟩ := hCutoff
    exact ⟨makePatch D χ N hN (c k) K hχSupp hCut rep hCharts, rfl⟩
  choose patch hCutoff using hPatches
  have hPartition (p : S4) : (∑ k, (patch k).cutoff p) = 1 := by
    simpa only [hCutoff] using hUnity p
  exact ⟨m, patch, hPartition⟩

run_cmd recordBoundary "MINUS_ACTUAL_PATCH_FAMILY_READY"

theorem plus_actual_native_round_graph_rellich :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let V := TwistedPlus E;
      let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
      let μ := S4RoundVolume.roundVolume;
      let X := fun (p : S4) (k : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single k (1 : ℝ));
      let Sec := Quotient (roundL2SectionSetoid V);
      let Jet := Quotient (roundJetSetoid V TensorModel);
      let qs := Quotient.mk (roundL2SectionSetoid V);
      let qj := Quotient.mk (roundJetSetoid V TensorModel);
      ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
        [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
      letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [CompleteSpace Sec] (ev : Fin 5 → Jet →L[ℂ] Sec),
        let H := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev;
        (∃ z : RoundL2Raw V, qs z = (0 : Sec) ∧ ∀ᵐ p ∂μ, z.1 p = 0) →
        (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
          qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
        (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
          qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
        (∀ s : RoundL2Raw V, ‖qs s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
        (∀ j : RoundJetRaw V TensorModel, ‖qj j‖ ^ 2 =
          ∫ p : S4, ∑ k : Fin 5, ‖j.1 p (X p k)‖ ^ 2 ∂μ) →
        (∀ x : H, ‖x‖ ^ 2 =
          ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) →
        let core := {x : H | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
          (∀ p : S4, j.1 p = D s.1 p) ∧
          WithLp.ofLp x.1 = (qs s, qj j)};
        Dense core →
        ∀ (i : H →L[ℂ] Sec), (∀ x : H, i x = (WithLp.ofLp x.1).1) →
        ∀ x : ℕ → H, (∀ n, ‖x n‖ ≤ 1) →
          ∃ (y : Sec) (φ : ℕ → ℕ), StrictMono φ ∧
            Tendsto (fun n => i (x (φ n))) atTop (𝓝 y) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian V D _μ _X Sec Jet qs qj gS gJ hSecIP hJetIP
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro hSecComplete ev H hZero hAdd hSmul hSecNorm hJetNorm hHnorm core hDense incl hIncl
  classical
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have hCoreData (x : H) (hx : x ∈ core) : ∃ s : RoundL2Raw V,
      SmoothSection s.1 ∧ incl x = qS s ∧ RoundEnergy D s.1 = ‖x‖ ^ 2 := by
    obtain ⟨s, j, hSmooth, hJet, hPair⟩ := hx
    have hQ : (WithLp.ofLp x.1).1 = qs s := congrArg Prod.fst hPair
    have hJ : (WithLp.ofLp x.1).2 = qj j := congrArg Prod.snd hPair
    have hI : (∫ p : S4, ∑ k : Fin 5, ‖D s.1 p (X p k)‖ ^ 2 ∂μ) =
        ∫ p : S4, ∑ k : Fin 5, ‖j.1 p (X p k)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      simp only [hJet p] <;> rfl
    refine ⟨s, hSmooth, (hIncl x).trans hQ, ?_⟩
    calc
      RoundEnergy D s.1 = ‖qs s‖ ^ 2 + ‖qj j‖ ^ 2 := by
        unfold RoundEnergy
        rw [hI, ← hSecNorm s, ← hJetNorm j]
      _ = ‖x‖ ^ 2 := by rw [hHnorm x, hQ, hJ]
  obtain ⟨m, patch, hPartition⟩ := actual_plus_patch_family E A hA hC hHermitian
  exact rellich_from_native_patches D hZero hAdd hSmul hSecNorm core hDense incl hCoreData patch hPartition

run_cmd recordBoundary "PLUS_EXACT_ROUND_GRAPH_RELLICH_READY"

theorem minus_actual_native_round_graph_rellich :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let V := TwistedMinus E;
      let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
      let μ := S4RoundVolume.roundVolume;
      let X := fun (p : S4) (k : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single k (1 : ℝ));
      let Sec := Quotient (roundL2SectionSetoid V);
      let Jet := Quotient (roundJetSetoid V TensorModel);
      let qs := Quotient.mk (roundL2SectionSetoid V);
      let qj := Quotient.mk (roundJetSetoid V TensorModel);
      ∀ [gS : NormedAddCommGroup Sec] [gJ : NormedAddCommGroup Jet]
        [InnerProductSpace ℂ Sec] [InnerProductSpace ℂ Jet],
      letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace;
      ∀ [CompleteSpace Sec] (ev : Fin 5 → Jet →L[ℂ] Sec),
        let H := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph V D ev;
        (∃ z : RoundL2Raw V, qs z = (0 : Sec) ∧ ∀ᵐ p ∂μ, z.1 p = 0) →
        (∀ s t : RoundL2Raw V, ∃ r : RoundL2Raw V,
          qs r = qs s + qs t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
        (∀ (a : ℂ) (s : RoundL2Raw V), ∃ r : RoundL2Raw V,
          qs r = a • qs s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
        (∀ s : RoundL2Raw V, ‖qs s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
        (∀ j : RoundJetRaw V TensorModel, ‖qj j‖ ^ 2 =
          ∫ p : S4, ∑ k : Fin 5, ‖j.1 p (X p k)‖ ^ 2 ∂μ) →
        (∀ x : H, ‖x‖ ^ 2 =
          ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) →
        let core := {x : H | ∃ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
          (∀ p : S4, j.1 p = D s.1 p) ∧
          WithLp.ofLp x.1 = (qs s, qj j)};
        Dense core →
        ∀ (i : H →L[ℂ] Sec), (∀ x : H, i x = (WithLp.ofLp x.1).1) →
        ∀ x : ℕ → H, (∀ n, ‖x n‖ ≤ 1) →
          ∃ (y : Sec) (φ : ℕ → ℕ), StrictMono φ ∧
            Tendsto (fun n => i (x (φ n))) atTop (𝓝 y) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian V D _μ _X Sec Jet qs qj gS gJ hSecIP hJetIP
  letI : TopologicalSpace Sec := gS.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace Jet := gJ.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro hSecComplete ev H hZero hAdd hSmul hSecNorm hJetNorm hHnorm core hDense incl hIncl
  classical
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  have hCoreData (x : H) (hx : x ∈ core) : ∃ s : RoundL2Raw V,
      SmoothSection s.1 ∧ incl x = qS s ∧ RoundEnergy D s.1 = ‖x‖ ^ 2 := by
    obtain ⟨s, j, hSmooth, hJet, hPair⟩ := hx
    have hQ : (WithLp.ofLp x.1).1 = qs s := congrArg Prod.fst hPair
    have hJ : (WithLp.ofLp x.1).2 = qj j := congrArg Prod.snd hPair
    have hI : (∫ p : S4, ∑ k : Fin 5, ‖D s.1 p (X p k)‖ ^ 2 ∂μ) =
        ∫ p : S4, ∑ k : Fin 5, ‖j.1 p (X p k)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      simp only [hJet p] <;> rfl
    refine ⟨s, hSmooth, (hIncl x).trans hQ, ?_⟩
    calc
      RoundEnergy D s.1 = ‖qs s‖ ^ 2 + ‖qj j‖ ^ 2 := by
        unfold RoundEnergy
        rw [hI, ← hSecNorm s, ← hJetNorm j]
      _ = ‖x‖ ^ 2 := by rw [hHnorm x, hQ, hJ]
  obtain ⟨m, patch, hPartition⟩ := actual_minus_patch_family E A hA hC hHermitian
  exact rellich_from_native_patches D hZero hAdd hSmul hSecNorm core hDense incl hCoreData patch hPartition

run_cmd recordBoundary "MINUS_EXACT_ROUND_GRAPH_RELLICH_READY"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRoundGraphRellich

open scoped _root_.Topology
