import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
universe u
set_option linter.style.haveILetI false
open scoped Convolution

private abbrev Coord := Model 4
private abbrev Direction := Fin 4
private noncomputable def coordBasis := EuclideanSpace.basisFun Direction ℝ

private theorem eq_clm_of_basis {A B : Coord →L[ℝ] ℝ}
    (h : ∀ i, A (coordBasis i) = B (coordBasis i)) : A = B := by
  have heq : A.toLinearMap = B.toLinearMap := coordBasis.toBasis.ext h
  ext x
  exact DFunLike.congr_fun heq x

private theorem cutoff_mul_continuous {U : Set Coord} (hU : IsOpen U)
    {f χ : Coord → ℝ} (hf : ContinuousOn f U) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ U) : Continuous (fun y => χ y * f y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ U
  · exact hχ.continuousAt.mul ((hf y hy).continuousAt (hU.mem_nhds hy))
  · have hnot : y ∉ tsupport χ := fun h => hy (hs h)
    apply (continuousAt_const (y := (0 : ℝ))).congr
    have hclosed : IsClosed (tsupport χ) := isClosed_closure
    filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with z hz
    rw [image_eq_zero_of_notMem_tsupport (f := χ) hz, zero_mul]

private theorem compact_mul_of_left {χ f : Coord → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun y => χ y * f y) := by
  apply hχ.mono
  intro y hy
  exact fun hz => hy (by simp only [hz, zero_mul])

private theorem compact_test_shift {b : Coord → ℝ} (hb : HasCompactSupport b) (x : Coord) :
    HasCompactSupport (fun y => b (x - y)) := by
  simpa [Function.comp_def, Homeomorph.trans_apply, sub_eq_add_neg, add_comm] using
    hb.comp_homeomorph ((Homeomorph.neg Coord).trans (Homeomorph.addLeft x))

private def mollifier (n : ℕ) : ContDiffBump (0 : Coord) :=
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  ⟨t / 2, t, half_pos ht, half_lt_self ht⟩

private theorem mollifier_radius :
    Tendsto (fun n => (mollifier n).rOut) atTop (𝓝 0) := by
  simpa only [mollifier] using tendsto_one_div_add_atTop_nhds_zero_nat

private theorem mollifier_tendsto_uniformly {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {f : Coord → W}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    TendstoUniformly
      (fun n => (mollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hfc.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_order.1 mollifier_radius).2 δ hδ] with n hn x
  have hb : ∀ y ∈ Metric.ball x (mollifier n).rOut, dist (f y) (f x) ≤ ε / 2 :=
    fun y hy => le_of_lt (hclose (lt_trans (Metric.mem_ball.mp hy) hn))
  have hbound := ContDiffBump.dist_normed_convolution_le (φ := mollifier n) (μ := volume)
    hf.aestronglyMeasurable hb
  rw [dist_comm]
  exact hbound.trans_lt (half_lt_self hε)

private theorem weak_global_hasFDerivAt {f : Coord → ℝ} {D : Coord → Coord →L[ℝ] ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hD : Continuous D) (hDc : HasCompactSupport D)
    (hweak : ∀ (i : Direction) (φ : Coord → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, D y (coordBasis i) * φ y) =
        -(∫ y, f y * fderiv ℝ φ y (coordBasis i))) :
    ∀ x, HasFDerivAt f (D x) x := by
  let fₙ (n : ℕ) : Coord → ℝ :=
    (mollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  let Dₙ (n : ℕ) : Coord → Coord →L[ℝ] ℝ :=
    (mollifier n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D
  have hderiv (n : ℕ) (x : Coord) : HasFDerivAt (fₙ n) (Dₙ n x) x := by
    let b : Coord → ℝ := (mollifier n).normed volume
    have hb : ContDiff ℝ ∞ b := (mollifier n).contDiff_normed
    have hbc : HasCompactSupport b := (mollifier n).hasCompactSupport_normed
    have h := hbc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) (hb.of_le (by simp)) hf.locallyIntegrable x
    change HasFDerivAt (b ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (Dₙ n x) x
    apply h.congr_fderiv
    symm
    apply eq_clm_of_basis
    intro i
    let v := coordBasis i
    let φ : Coord → ℝ := fun y => b (x - y)
    have hφ : ContDiff ℝ ∞ φ := hb.comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ := compact_test_shift hbc x
    have hneg (y : Coord) : fderiv ℝ φ y v = -fderiv ℝ b (x-y) v := by
      have hδ := ((hb.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        (x-y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      change fderiv ℝ (b ∘ fun z => x - z) y v = _
      rw [hδ.fderiv]
      simp
    have h₁ : Integrable (fun y => b (x-y) • D y) :=
      ((hb.continuous.comp (continuous_const.sub continuous_id)).smul hD).integrable_of_hasCompactSupport
        (hφc.smul_right (f' := D))
    have h₂ : Integrable (fun y => f y • fderiv ℝ b (x-y)) :=
      (hf.smul ((hb.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (hfc.smul_right (f' := fun y => fderiv ℝ b (x-y)))
    simp only [Dₙ, MeasureTheory.convolution_eq_swap]
    have hpoint (y : Coord) :
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL Coord (fderiv ℝ b (x-y)) (f y) =
          f y • fderiv ℝ b (x-y) := by
      ext w
      simp [mul_comm]
    simp only [hpoint, ContinuousLinearMap.lsmul_apply]
    change (∫ y, b (x-y) • D y) v = (∫ y, f y • fderiv ℝ b (x-y)) v
    rw [ContinuousLinearMap.integral_apply h₁, ContinuousLinearMap.integral_apply h₂]
    have hw := hweak i φ hφ hφc
    rw [show (fun y => f y * fderiv ℝ φ y v) =
        (fun y => -(f y * fderiv ℝ b (x-y) v)) by
      funext y; rw [hneg, mul_neg], integral_neg, neg_neg] at hw
    simpa [φ, v, mul_comm, smul_eq_mul] using hw
  intro x
  exact hasFDerivAt_of_tendstoUniformly
    (mollifier_tendsto_uniformly hD hDc) hderiv
    (fun y => (mollifier_tendsto_uniformly hf hfc).tendsto_at y) x

private theorem weak_local_hasFDerivAt {U : Set Coord} (hU : IsOpen U)
    {f : Coord → ℝ} {D : Coord → Coord →L[ℝ] ℝ}
    (hf : ContinuousOn f U) (hD : ContinuousOn D U)
    (hweak : ∀ (i : Direction) (φ : Coord → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ y, D y (coordBasis i) * φ y) =
        -(∫ y, f y * fderiv ℝ φ y (coordBasis i))) :
    ∀ x ∈ U, HasFDerivAt f (D x) x := by
  intro x hx
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp hU x hx
  let χb : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : Coord → ℝ := χb
  have hχ : ContDiff ℝ ∞ χ := χb.contDiff
  have hχc : HasCompactSupport χ := χb.hasCompactSupport
  have hχu : tsupport χ ⊆ U := by
    rw [χb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [χb]; linarith)).trans hru
  have hn : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Metric.ball_mem_nhds x χb.rIn_pos] with y hy
    exact χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  let fc : Coord → ℝ := fun y => χ y * f y
  let Dc : Coord → Coord →L[ℝ] ℝ := fun y => χ y • D y + f y • fderiv ℝ χ y
  have hfc : Continuous fc := cutoff_mul_continuous hU hf hχ.continuous hχu
  have hfcc : HasCompactSupport fc := compact_mul_of_left hχc
  have hDc : Continuous Dc := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · have hf' := (hf y hy).continuousAt (hU.mem_nhds hy)
      have hD' := (hD y hy).continuousAt (hU.mem_nhds hy)
      exact (hχ.continuous.continuousAt.smul hD').add
        (hf'.smul (hχ.continuous_fderiv (by simp)).continuousAt)
    · have hnot : y ∉ tsupport χ := fun h => hy (hχu h)
      apply (continuousAt_const (y := (0 : Coord →L[ℝ] ℝ))).congr
      have hclosed : IsClosed (tsupport χ) := isClosed_closure
      filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with z hz
      have hzero : fderiv ℝ χ z = 0 := by
        by_contra h
        exact hz (support_fderiv_subset ℝ h)
      simp [Dc, image_eq_zero_of_notMem_tsupport (f := χ) hz, hzero]
  have hDcc : HasCompactSupport Dc := by
    apply hχc.mono'
    intro y hy
    by_contra hnχ
    have hzero : fderiv ℝ χ y = 0 := by
      by_contra h
      exact hnχ (support_fderiv_subset ℝ h)
    exact hy (by simp [Dc, image_eq_zero_of_notMem_tsupport (f := χ) hnχ, hzero])
  have hwc (i : Direction) (φ : Coord → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) :
      (∫ y, Dc y (coordBasis i) * φ y) =
        -(∫ y, fc y * fderiv ℝ φ y (coordBasis i)) := by
    let v := coordBasis i
    let ψ : Coord → ℝ := fun y => χ y * φ y
    have hψs : support ψ ⊆ support χ := by
      intro y hy
      exact fun h => hy (by simp [ψ, h])
    have hψc := hχc.mono hψs
    have hψu : tsupport ψ ⊆ U := (closure_mono hψs).trans hχu
    have heq := hweak i ψ (hχ.mul hφ) hψc hψu
    have hprod (y : Coord) : fderiv ℝ ψ y v =
        fderiv ℝ χ y v * φ y + χ y * fderiv ℝ φ y v := by
      have h := ((hχ.differentiable (by simp) y).hasFDerivAt.mul
        (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
      change (fderiv ℝ (χ * φ) y) v = _
      rw [h]
      simp [mul_comm, add_comm]
    let W : Coord → ℝ := fun y => f y * fderiv ℝ χ y v * φ y
    have hW : Integrable W := by
      have hc₁ : Continuous (fun y => fderiv ℝ χ y v) :=
        (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hc₂ : tsupport (fun y => fderiv ℝ χ y v) ⊆ tsupport χ := by
        apply closure_minimal _ isClosed_closure
        intro y hy
        apply support_fderiv_subset ℝ (f := χ)
        exact fun hz => hy (by change (fderiv ℝ χ y) v = 0; rw [hz]; rfl)
      have hc₃ : HasCompactSupport (fun y => fderiv ℝ χ y v) :=
        hχc.mono' (fun y hy => by
          apply support_fderiv_subset ℝ (f := χ)
          exact fun hz => hy (by change (fderiv ℝ χ y) v = 0; rw [hz]; rfl))
      have hW' : Continuous W := by
        rw [show W = (fun y => fderiv ℝ χ y v * f y) * φ by
          funext y; dsimp [W]; ring]
        exact
          (cutoff_mul_continuous hU hf hc₁ (hc₂.trans hχu)).mul hφ.continuous
      exact hW'.integrable_of_hasCompactSupport
        (by simpa only [W, Pi.mul_apply, mul_comm (f _) (fderiv ℝ χ _ v)] using
          compact_mul_of_left (compact_mul_of_left hc₃))
    let R : Coord → ℝ := fun y => fc y * fderiv ℝ φ y v
    have hR : Integrable R :=
      (hfc.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport (compact_mul_of_left hfcc)
    let L : Coord → ℝ := fun y => D y v * ψ y
    have hL : Integrable L := by
      have hDv : ContinuousOn (fun y => D y v) U := hD.clm_apply continuousOn_const
      simpa only [L, mul_comm (D _ v) (ψ _)] using
        (cutoff_mul_continuous hU hDv (hχ.mul hφ).continuous hψu
          ).integrable_of_hasCompactSupport (compact_mul_of_left hψc)
    change (∫ y, L y) = -(∫ y, f y * fderiv ℝ ψ y v) at heq
    simp_rw [hprod, show ∀ y, f y * (fderiv ℝ χ y v * φ y + χ y * fderiv ℝ φ y v) =
      W y + R y from fun y => by dsimp [W, R, fc]; ring] at heq
    rw [integral_add hW hR] at heq
    change (∫ y, Dc y v * φ y) = -(∫ y, R y)
    simp_rw [show ∀ y, Dc y v * φ y = L y + W y from fun y => by
      simp only [Dc, L, W, ψ, add_apply, smul_apply,
        smul_eq_mul]; ring]
    rw [integral_add hL hW]
    linarith only [heq]
  have hχx : χ x = 1 := hn.self_of_nhds
  have hdχx : fderiv ℝ χ x = 0 :=
    ((hasFDerivAt_const 1 x).congr_of_eventuallyEq hn).fderiv
  have hEq : f =ᶠ[𝓝 x] fc := hn.mono (fun y hy => by simp [fc, hy])
  have hd := weak_global_hasFDerivAt hfc hfcc hDc hDcc hwc x
  apply (hd.congr_of_eventuallyEq hEq).congr_fderiv
  simp [Dc, hχx, hdχx]




private theorem coordinate_system_smooth {r : ℕ} {U : Set Coord} (hU : IsOpen U)
    (f : Fin r → Coord → ℝ) (B : Direction → Fin r → Fin r → Coord → ℝ)
    (hf : ∀ l, ContinuousOn (f l) U)
    (hB : ∀ j l k, ContDiffOn ℝ ∞ (B j l k) U)
    (hweak : ∀ j l (φ : Coord → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ y, (∑ k, B j l k y * f k y) * φ y) =
        -(∫ y, f l y * fderiv ℝ φ y (coordBasis j))) :
    (∀ l, ContDiffOn ℝ ∞ (f l) U) ∧
    ∀ j l z, z ∈ U → fderiv ℝ (f l) z (coordBasis j) = ∑ k, B j l k z * f k z := by
  let D (l : Fin r) (z : Coord) : Coord →L[ℝ] ℝ :=
    ∑ j, (∑ k, B j l k z * f k z) • (coordBasis.toBasis.coord j).toContinuousLinearMap
  have hD (j : Direction) (l : Fin r) (z : Coord) :
      D l z (coordBasis j) = ∑ k, B j l k z * f k z := by
    classical
    simp [D, Module.Basis.coord_apply,
      Finset.sum_ite_eq']
  have hDI (n : ℕ) (hn : ∀ l, ContDiffOn ℝ n (f l) U) (l : Fin r) :
      ContDiffOn ℝ n (D l) U := by
    unfold D
    apply ContDiffOn.sum
    intro j _
    have hs : ContDiffOn ℝ n (fun z => ∑ k, B j l k z * f k z) U := by
      apply ContDiffOn.sum
      intro k _
      exact ((hB j l k).of_le (by simp)).mul (hn k)
    exact hs.smul (contDiffOn_const (c := (coordBasis.toBasis.coord j).toContinuousLinearMap))
  have hDeriv (l : Fin r) (z : Coord) (hz : z ∈ U) : HasFDerivAt (f l) (D l z) z := by
    apply weak_local_hasFDerivAt hU (hf l)
      (hDI 0 (fun k => contDiffOn_zero.mpr (hf k)) l).continuousOn _ z hz
    intro j φ hs hc hu
    simpa only [hD] using hweak j l φ hs hc hu
  have hFn (n : ℕ) : ∀ l, ContDiffOn ℝ n (f l) U := by
    induction n with
    | zero => exact fun l => contDiffOn_zero.mpr (hf l)
    | succ n ih =>
      intro l
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun z hz => (hDeriv l z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro h
        simp at h
      · exact (hDI n ih l).congr (fun z hz => (hDeriv l z hz).fderiv)
  refine ⟨fun l => contDiffOn_infty.mpr (fun n => hFn n l), ?_⟩
  intro j l z hz
  rw [(hDeriv l z hz).fderiv, hD]

section TensorReadout

variable {P : Type u} [TopologicalSpace P] [ChartedSpace Coord P] [IsManifold (𝓡 4) ∞ P]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {V : P → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]


private theorem equal_tensor_of_native_readout (g : SmoothMetric (n := 4) P)
    {r p : ℕ} (b : Module.Basis (Fin r) ℝ F)
    (T U : CovariantSobolev.Tensor (n := 4) (V := V) p) (q : P)
    (h : CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) T q =
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) U q) :
    T q = U q := by
  let B := (CFCMetricReadout.originalMetricONB g q).toBasis.map (PhysicalTangentMetric.PhysicalTangent.toNative g q)
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    change PhysicalTangentMetric.PhysicalTangent.toNative g q (CFCMetricReadout.originalMetricONB g q i) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    simp
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => B)
  intro α
  change T q (fun j => B (α j)) = U q (fun j => B (α j))
  simp only [hB]
  apply (CFCMetricReadout.originalFiberIsometry F (V := V) q b).injective
  ext j
  have he := congrArg (fun v : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r) => v (α,j)) h
  change CovariantSobolev.metricFiberCoefficient F b q
      (T q (fun i => CovariantSobolev.metricFrame g q (α i))) j =
    CovariantSobolev.metricFiberCoefficient F b q
      (U q (fun i => CovariantSobolev.metricFrame g q (α i))) j
  simpa [CovariantWeakSobolev.weightedTensor] using he

end TensorReadout




section Geometry

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
open ASDWeightedGauge

local notation "P" => ASDGeometry.Complement G
local notation "F" => ASDWeightedGauge.EndModel
local notation "W" => ASDWeightedGauge.EndFiber E
local notation "FS" => TotalSpace F W
local notation "OS" => ASDWeightedGauge.OriginalTotal E

private theorem original_fiber_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) P (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

private theorem gauge_section_continuous (a : ContinuousGauge E) :
    Continuous (fun q : P => (⟨q,(a.map q).toContinuousLinearMap⟩ : FS)) := by
  change @Continuous _ _ _ (TopologicalSpace.induced
    (fun p : FS => (⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd _ p.snd⟩ :
      TotalSpace ASDAdjoint.EndModel (ASDAdjoint.EndFiber E))) _) _
  rw [continuous_induced_rng]
  rw [continuous_iff_continuousAt]
  intro q
  let e := trivializationAt SU2Model E.Fiber q
  have hq := FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber q
  let U (p : P) : SU2Model →L[ℂ] SU2Model :=
    ContinuousLinearMap.inCoordinates SU2Model E.Fiber SU2Model E.Fiber q p q p
      (a.map p).toContinuousLinearMap
  change ContinuousAt (fun p : P => (⟨p,(a.map p).toContinuousLinearMap⟩ :
    TotalSpace (SU2Model →L[ℂ] SU2Model) (fun p => E.Fiber p →L[ℂ] E.Fiber p))) q
  apply (continuousAt_hom_bundle (RingHom.id ℂ) _).mpr
  refine ⟨continuousAt_id, ?_⟩
  change ContinuousAt U q
  let d := Module.finrank ℂ SU2Model
  let b : SU2Model ≃L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ (n := d)).symm
  let R := (b.arrowCongr (1 : SU2Model ≃L[ℂ] SU2Model)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have hR (i : Fin d) : ContinuousAt (fun p => R (U p) i) q := by
    let v := b.symm (Pi.single i 1)
    let σ (p : P) : OS := ⟨p,e.symm p v⟩
    let g (z : OS) : OS := ⟨z.proj,a.map z.proj z.snd⟩
    have hσ : ContinuousAt σ q := by
      apply (e.continuousAt_symm_prodMk_left (v := v) hq).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
      exact e.mk_symm hp v
    have hsource : g (σ q) ∈ e.source := e.mem_source.mpr hq
    have hgσ : ContinuousAt (g ∘ σ) q :=
      (a.continuous.continuousAt (x := σ q)).comp hσ
    have he : ContinuousAt (fun z : OS => e z) (g (σ q)) := e.continuousAt hsource
    have hc : ContinuousAt (fun p => (e (g (σ p))).2) q :=
      (ContinuousAt.comp (f := g ∘ σ) (x := q) he hgσ).snd
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
    have hRide : R (U p) i = U p v := by
      change (b.arrowCongr (1 : SU2Model ≃L[ℂ] SU2Model)) (U p) (Pi.single i 1) = U p v
      rfl
    rw [hRide]
    change ((e.continuousLinearMapAt ℂ p) ((a.map p) (e.symmL ℂ p v))) =
      (e (⟨p,(a.map p) (e.symm p v)⟩ : OS)).2
    rw [e.symmL_apply (R := ℂ) hp, e.continuousLinearMapAt_apply_of_mem (R := ℂ) hp]
  have harray := continuousAt_pi.mpr hR
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    R.symm.continuous.continuousAt.comp harray

private theorem from_continuous_end_coordinates (a : ContinuousGauge E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (q : P) (l : Fin endCoefficientDimension),
      ContinuousOn
        (CovariantWeakSobolev.tensorCoefficient F endCoefficientBasis (gaugeTensor E a) q
          (Fin.elim0 : Fin 0 → Fin 4) l)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro q l z hz
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt F W q
  let σ (p : P) : FS := ⟨p,(a.map p).toContinuousLinearMap⟩
  have hn : σ (e.symm z) ∈ t.source := t.mem_source.mpr hz.2
  have ht : ContinuousAt (fun p => (t (σ p)).2) (e.symm z) :=
    ((t.continuousAt hn).comp (gauge_section_continuous E a).continuousAt).snd
  have hb := ((endCoefficientBasis.coord l).toContinuousLinearMap.continuous.continuousAt.comp
    (ht.comp (continuousAt_extChartAt_symm'' (I := 𝓡 4) hz.1))).continuousWithinAt (s := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q)
  change ContinuousWithinAt
    (fun z => endCoefficientBasis.repr (t (σ (e.symm z))).2 l)
    (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q) z
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using hb

private theorem section_of_smooth_end_coordinates (a : ContinuousGauge E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    CovariantSobolev.SmoothTensor F (gaugeTensor E a) →
    SmoothEndSection E H (fun q => (a.map q).toContinuousLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro hs q
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt F W q
  let U := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q
  have hq : e q ∈ U :=
    ⟨e.map_source (mem_extChartAt_source q), by
      rw [Set.mem_preimage, e.left_inv (mem_extChartAt_source q)]
      exact FiberBundle.mem_baseSet_trivializationAt F W q⟩
  have hc := (hs q Fin.elim0 (e q) hq).contDiffAt
    ((EndTensorChartWeakGreen.chartDomain_isOpen E H q).mem_nhds hq)
  have hh := hc.contMDiffAt.comp q (contMDiffAt_extChartAt (I := 𝓡 4) (x := q) (n := ∞))
  apply (Bundle.contMDiffAt_section q).2
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds
    (mem_extChartAt_source q)] with p hp
  change (t (⟨p,(a.map p).toContinuousLinearMap⟩ : FS)).2 =
    (t (⟨e.symm (e p), (a.map (e.symm (e p))).toContinuousLinearMap⟩ : FS)).2
  rw [e.left_inv hp]

end Geometry




section PhysicalEquation

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
open ASDWeightedGauge

local notation "P" => ASDGeometry.Complement G
local notation "F" => ASDWeightedGauge.EndModel
local notation "W" => ASDWeightedGauge.EndFiber E
local notation "FS" => TotalSpace F W

private theorem inverse_chart_preserves_physical_ae
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI : MeasurableSpace P := borel _
    ∀ (a : P) (C : Set Coord), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target →
      ∀ (p : P → Prop), (∀ᵐ q ∂μ, p q) →
        ∀ᵐ z ∂((volume : Measure Coord).restrict C), p ((extChartAt (𝓡 4) a).symm z) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel _
  letI : BorelSpace P := ⟨rfl⟩
  intro a C hC hCt p hp
  obtain ⟨bad,hbad,hbm,hb0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  let e := extChartAt (𝓡 4) a
  let r : Coord → P := e.target.piecewise e.symm (fun _ => a)
  have hr : Measurable r :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).measurable_piecewise continuousOn_const
      (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet
  have hgood : ∀ᵐ q ∂μ, q ∉ bad := ae_iff.2 (by simpa using hb0)
  have hphys : ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C), r (e q) ∉ bad := by
    filter_upwards [ae_restrict_of_ae hgood,
      PositiveWeakJetLimits.chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hq hs
    rwa [show r (e q) = q by
      rw [show r (e q) = e.symm (e q) from Set.piecewise_eq_of_mem _ _ _ (hCt hs.2)]
      exact e.left_inv hs.1]
  have hae := PositiveWeakJetLimits.chartLebesgue_ae_of_physical g μ hμ a C hC hCt
    (fun z => r z ∉ bad) (hbm.compl.preimage hr) hphys
  filter_upwards [hae, ae_restrict_mem hC.measurableSet] with z hz hcz
  have hrz : r z = e.symm z := Set.piecewise_eq_of_mem _ _ _ (hCt hcz)
  rw [hrz] at hz
  by_contra hn
  exact hz (hbad hn)

private theorem original_end_connections_difference_on_frame
    (Aref A : ASDConfiguration.SmoothSU2Connection E)
    (D : NativeEndConnection E H Aref.val.val) (DA : NativeEndConnection E H A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (aa : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
      ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (a q : P),
      q ∈ (trivializationAt F W a).baseSet →
      ∀ (j : Fin r) (v : TangentSpace (𝓡 4) q),
        let s := CovariantWeakSobolev.frameSection F (V := W) b a j
        let T := ASDAdjoint.FrobeniusEnd.toEnd _ (s q)
        let B := ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v))
        ASDAdjoint.FrobeniusEnd.toEnd _ (D.val s q v - DA.val s q v) =
          T.comp B - B.comp T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := original_fiber_smooth E
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro aa hA r b a q hq j v s T B
  let t := trivializationAt F W a
  have hs := EndTensorChartWeakGreen.frameSection_contMDiffOn E H a b j
  obtain ⟨sG,hsG,hG⟩ := original_local_smooth_section_has_global_germ («F» := F) (V := W)
    t.baseSet t.open_baseSet q hq s hs
  have hsm := ((hs q hq).contMDiffAt (t.open_baseSet.mem_nhds hq)).mdifferentiableAt (by simp)
  have hsgm := (hsG q).mdifferentiableAt (by simp)
  have hGe : ∀ᶠ p in 𝓝 q, s p = sG p := by
    filter_upwards [hG] with p hp using hp.symm
  have hd := (D.val.isCovariantDerivativeOn (s := univ)).congr_of_eventuallyEq
    hsm hsgm univ_mem hGe
  have hda := (DA.val.isCovariantDerivativeOn (s := univ)).congr_of_eventuallyEq
    hsm hsgm univ_mem hGe
  ext w
  let e := trivializationAt SU2Model E.Fiber q
  let U := e.baseSet
  have hqu := FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber q
  let ξ : ASDAdjoint.OriginalSection E := fun p => e.symm p (e ⟨q,w⟩).2
  have hξ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p => (⟨p,ξ p⟩ : ASDWeightedGauge.OriginalTotal E)) U := by
    apply (e.contMDiffOn_section_baseSet_iff).2
    refine (contMDiffOn_const (c := (e ⟨q,w⟩).2)).congr ?_
    intro p hp
    dsimp only [ξ]
    rw [e.apply_mk_symm hp]
  obtain ⟨ξG,hξG,hξGEq⟩ := original_local_smooth_section_has_global_germ
    («F» := SU2Model) (V := E.Fiber) U e.open_baseSet q hqu ξ hξ
  have hw : ξG q = w := (hξGEq.self_of_nhds).trans (e.symm_apply_apply_mk hqu w)
  have hD := D.property.2 sG ξG hsG hξG q v
  have hDA := DA.property.2 sG ξG hsG hξG q v
  change (ASDAdjoint.FrobeniusEnd.toEnd _ (D.val s q v)) w -
    (ASDAdjoint.FrobeniusEnd.toEnd _ (DA.val s q v)) w = T (B w) - B (T w)
  rw [hd,hda,← hw,hD,hDA]
  simp only [hA, ASDAdjoint.addToConnection_apply]
  have hsval : sG q = s q := hG.self_of_nhds
  simp only [T, B, hsval, map_add]
  abel


private theorem weak_stabilizer_end_regular
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (Aref A : ASDConfiguration.SmoothSU2Connection E)
    (D : NativeEndConnection E H Aref.val.val) (DA : NativeEndConnection E H A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace P := borel _
    ∀ (aa : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    ∀ (u : ContinuousGauge E) (T : CovariantSobolev.Tensor (n := 4) (V := W) 1),
      CovariantWeakSobolev.WeakCovariantDerivative F g D.val endCoefficientBasis
        (gaugeTensor E u) T →
      (∀ᵐ q ∂μ, ∀ (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (T q (fun _ => v)) w =
          u.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) (u.map q w)) →
      CovariantSobolev.SmoothTensor F (gaugeTensor E u) ∧
      ∀ (q : P) (v : TangentSpace (𝓡 4) q), DA.val (fun p => (u.map p).toContinuousLinearMap) q v = 0 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace P := borel _
  intro aa hA u T hWeak hcomm
  let b := endCoefficientBasis
  let β : Fin 0 → Fin 4 := Fin.elim0
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := W)
  let f (a : P) (l : Fin endCoefficientDimension) :=
    CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
  let C (a : P) := CovariantWeakSobolev.connectionCoefficient F D.val b a
  let CA (a : P) := CovariantWeakSobolev.connectionCoefficient F DA.val b a
  let AtPoint (q : P) : Prop := ∀ (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
    ASDAdjoint.FrobeniusEnd.toEnd _ (T q (fun _ => v)) w =
      u.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) w) -
      ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) (u.map q w)
  have hpoint (a : P) (z : Coord) (hz : z ∈ O a)
      (i : Direction) (l : Fin endCoefficientDimension) :
      AtPoint ((extChartAt (𝓡 4) a).symm z) →
      CovariantWeakSobolev.tensorCoefficient F b T a (Fin.cases i β) l z =
        ∑ k, (C a i l k z - CA a i l k z) * f a k z := by
    intro hex
    let q := (extChartAt (𝓡 4) a).symm z
    let t := trivializationAt F W a
    let v := chartFrame a z i
    let U : W q := (u.map q).toContinuousLinearMap
    let L := (t.continuousLinearEquivAt ℝ q hz.2).toLinearEquiv
    let Df (k : Fin endCoefficientDimension) :=
      D.val (CovariantWeakSobolev.frameSection F (V := W) b a k) q v -
        DA.val (CovariantWeakSobolev.frameSection F (V := W) b a k) q v
    have hcoeff (k : Fin endCoefficientDimension) : f a k z = b.repr (L U) k := by
      simp [f, L, U, q, t, gaugeTensor, CovariantWeakSobolev.tensorCoefficient]
    have hframe (k : Fin endCoefficientDimension) :
        L.symm (b k) = CovariantWeakSobolev.frameSection F (V := W) b a k q := by
      simp [L, t, CovariantWeakSobolev.frameSection, Trivialization.continuousLinearEquivAt]
    have hU : (∑ k, f a k z • CovariantWeakSobolev.frameSection F (V := W) b a k q) = U := by
      simp_rw [← hframe, hcoeff, ← map_smul, ← map_sum, b.sum_repr, LinearEquiv.symm_apply_apply]
    have hsum : T q (fun _ => v) = ∑ k, f a k z • Df k := by
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      ext w
      let B := ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v))
      let op := (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).toContinuousLinearMap.restrictScalars ℝ
      have hD (k : Fin endCoefficientDimension) :
          ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (Df k) w =
            op (CovariantWeakSobolev.frameSection F (V := W) b a k q) (B w) -
            B (op (CovariantWeakSobolev.frameSection F (V := W) b a k q) w) :=
        DFunLike.congr_fun (original_end_connections_difference_on_frame
          E H Aref A D DA aa hA b a q hz.2 k v) w
      change op (T q (fun _ => v)) w = op (∑ k, f a k z • Df k) w
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      change _ = ∑ k, f a k z • ASDAdjoint.FrobeniusEnd.toEnd _ (Df k) w
      change ∀ (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (T q (fun _ => v)) w =
          u.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) (u.map q w) at hex
      change ASDAdjoint.FrobeniusEnd.toEnd _ (T q (fun _ => v)) w = _
      rw [hex v w]
      simp_rw [hD, smul_sub, Finset.sum_sub_distrib]
      have h₁ := congrArg (fun T : W q => op T (B w)) hU
      have h₂ := congrArg (fun T : W q => (B.restrictScalars ℝ) (op T w)) hU
      simp only [map_sum, map_smul, sum_apply, smul_apply] at h₁ h₂
      exact congrArg₂ (· - ·) h₁.symm h₂.symm
    have hv : (fun k => chartFrame a z (Fin.cases i β k)) = fun _ => v := by
      funext k
      have hk : k = 0 := by omega
      subst k
      rfl
    change b.repr (L (T q (fun k => chartFrame a z (Fin.cases i β k)))) l = _
    rw [hv, hsum, map_sum]
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    let s := CovariantWeakSobolev.frameSection F (V := W) b a k
    have hC : C a i l k z = b.repr (L (D.val s q v)) l := rfl
    have hCA : CA a i l k z = b.repr (L (DA.val s q v)) l := rfl
    rw [hC,hCA]
    change f a k z * b.repr (L (D.val s q v - DA.val s q v)) l = _
    simp only [map_sub,Finsupp.sub_apply]
    exact mul_comm _ _
  have hweak (a : P) (i : Direction) (l : Fin endCoefficientDimension)
      (φ : Coord → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφo : tsupport φ ⊆ O a) :
      (∫ z, (∑ k, -CA a i l k z * f a k z) * φ z) =
        -(∫ z, f a l z * fderiv ℝ φ z (coordBasis i)) := by
    have h := hWeak.2.2 a i β l φ hφ hφc hφo
    change (∫ z, CovariantWeakSobolev.weakPartialCoefficient F g D.val b (gaugeTensor E u) T a i β l z * φ z) =
      -(∫ z, f a l z * fderiv ℝ φ z (coordBasis i)) at h
    rw [← h]
    let Cφ := tsupport φ
    have hr := inverse_chart_preserves_physical_ae g μ hμ a Cφ hφc
      (fun z hz => (hφo hz).1) _ hcomm
    let f₁ : Coord → ℝ := fun z => (∑ k, -CA a i l k z * f a k z) * φ z
    let f₂ : Coord → ℝ := fun z =>
      CovariantWeakSobolev.weakPartialCoefficient F g D.val b (gaugeTensor E u) T a i β l z * φ z
    change (∫ z, f₁ z) = ∫ z, f₂ z
    have he₁ : (∫ z in Cφ, f₁ z) = ∫ z, f₁ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by dsimp [f₁]; rw [image_eq_zero_of_notMem_tsupport (f := φ) hz, mul_zero])
    have he₂ : (∫ z in Cφ, f₂ z) = ∫ z, f₂ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by dsimp [f₂]; rw [image_eq_zero_of_notMem_tsupport (f := φ) hz, mul_zero])
    refine he₁.symm.trans (Eq.trans (integral_congr_ae ?_) he₂)
    filter_upwards [hr, ae_restrict_mem hφc.measurableSet] with z hz hs
    simp only [CovariantWeakSobolev.weakPartialCoefficient, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, hpoint a z (hφo hs) i l hz, f, C, f₁, f₂]
    simp_rw [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hc (a : P) := coordinate_system_smooth (EndTensorChartWeakGreen.chartDomain_isOpen E H a)
    (f a) (fun i l k z => -CA a i l k z)
    (from_continuous_end_coordinates E H u a)
    (fun i l k => (EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn
      E H A.val.val DA a b i l k).neg)
    (hweak a)
  have hs : CovariantSobolev.SmoothTensor F (gaugeTensor E u) := by
    intro a j
    have hj : j = β := Subsingleton.elim _ _
    subst j
    apply ContDiffOn.congr (f := fun z => ∑ l, f a l z • b l)
    · exact ContDiffOn.sum fun l _ => ((hc a).1 l).smul contDiffOn_const
    · intro z _
      exact (b.sum_repr _).symm
  refine ⟨hs, ?_⟩
  intro q
  let e := extChartAt (𝓡 4) q
  let z := e q
  have hqs := mem_extChartAt_source (I := 𝓡 4) q
  have hz : z ∈ O q :=
    ⟨e.map_source hqs, by
      rw [Set.mem_preimage, e.left_inv hqs]
      exact FiberBundle.mem_baseSet_trivializationAt F W q⟩
  let Φ := fun p => (u.map p).toContinuousLinearMap
  let J₁ := EndHigherCovariantJets.endFirstTensor E H g DA.val (gaugeTensor E u) hs
  have hslot (i : Fin 4) : J₁ (e.symm z) (fun _ => chartFrame q z i) = 0 := by
    let t := trivializationAt F W q
    let L := (t.continuousLinearEquivAt ℝ (e.symm z) hz.2).toLinearEquiv
    apply L.injective
    apply b.repr.injective
    ext l
    have h := EndTensorChartWeakGreen.endFirstTensor_coefficient_eq_operator
      E H g A.val.val DA b (gaugeTensor E u) hs q z hz i β l
    rw [EndTensorChartWeakGreen.coefficientOperator_full_value] at h
    have hleft : (fun k => chartFrame q z ((Fin.cons i β : Fin 1 → Fin 4) k)) = fun _ => chartFrame q z i := by
      funext k
      have hk : k = 0 := by omega
      subst k
      rfl
    have hr : fderiv ℝ (f q l) z (coordBasis i) = -∑ k, CA q i l k z * f q k z := by
      simpa only [neg_mul, Finset.sum_neg_distrib] using (hc q).2 i l z hz
    change b.repr (L (J₁ (e.symm z) (fun k => chartFrame q z ((Fin.cons i β : Fin 1 → Fin 4) k)))) l =
      fderiv ℝ (f q l) z (coordBasis i) + (∑ k, CA q i l k z * f q k z) -
        ∑ k : Fin 0, _ at h
    rw [hleft, hr] at h
    simp only [Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, sub_zero, neg_add_cancel] at h
    simpa using h
  have hD (i : Fin 4) : DA.val Φ (e.symm z) (chartFrame q z i) = 0 := by
    have h := EndTensorChartWeakGreen.endFirstTensor_coordinateFrame E H
      g DA.val (gaugeTensor E u) hs q z hz.1 i β
    have hEq : (Fin.cons (chartFrame q z i) (fun j => chartFrame q z (β j))) =
        (fun _ => chartFrame q z i) := by
      funext k
      have hk : k = 0 := by omega
      subst k
      rfl
    have hsEq : EndTensorChartWeakGreen.tensorCoordinateSection E H (gaugeTensor E u) q β = Φ := by
      funext x
      simp [EndTensorChartWeakGreen.tensorCoordinateSection, gaugeTensor, Φ]
    rw [hEq, hsEq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hslot i] at h
    exact h.symm
  have hIn : (mfderiv 𝓘(ℝ,Coord) (𝓡 4) e.symm z).IsInvertible :=
    original_smooth_local_coordinate_mfderiv_invertible (chartAt Coord q).symm z
      (by simpa [e, extChartAt, OpenPartialHomeomorph.extend] using hz.1)
      ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q z hz.1).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz.1))
      (contMDiffAt_extChartAt' (by simpa [e, extChartAt, OpenPartialHomeomorph.extend] using e.map_target hz.1))
  obtain ⟨L, hL⟩ := hIn
  let B := (coordBasis.toBasis.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toLinearEquiv).map
    L.toLinearEquiv
  have hB (i : Fin 4) : B i = chartFrame q z i := by
    change L.toContinuousLinearMap ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (coordBasis i)) = _
    rw [hL]
    rfl
  have hzero : DA.val Φ (e.symm z) = 0 := by
    have hh : (DA.val Φ (e.symm z)).toLinearMap = 0 :=
      B.ext fun i => by change DA.val Φ (e.symm z) (B i) = 0; rw [hB, hD]
    ext v
    exact DFunLike.congr_fun hh v
  rw [e.left_inv hqs] at hzero
  intro v
  exact DFunLike.congr_fun hzero v

end PhysicalEquation






section TotalMaps

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
open ASDWeightedGauge

local notation "P" => ASDGeometry.Complement G
local notation "F" => ASDWeightedGauge.EndModel
local notation "W" => ASDWeightedGauge.EndFiber E
local notation "FS" => TotalSpace F W
local notation "OS" => ASDWeightedGauge.OriginalTotal E

private theorem unitary_inverse_is_adjoint {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (U : X ≃L[ℂ] X)
    (hU : ∀ v w, inner ℂ (U v) (U w) = inner ℂ v w) :
    U.symm.toContinuousLinearMap = U.toContinuousLinearMap.adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro v w
  change inner ℂ (U.symm v) w = inner ℂ v (U w)
  simpa using (hU (U.symm v) w).symm

private theorem unitary_conj_star {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (e : X ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] X) :
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.adjoint.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
    (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro v w
  change inner ℂ (e (T.adjoint (e.symm v))) w = inner ℂ v (e (T (e.symm w)))
  nth_rw 1 [show w = e (e.symm w) by simp]
  nth_rw 2 [show v = e (e.symm v) by simp]
  rw [e.inner_map_map, e.inner_map_map, ContinuousLinearMap.adjoint_inner_left]

private theorem smooth_end_action :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : EndSection E), SmoothEndSection E H T →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun z : OS => (⟨z.proj, ASDAdjoint.FrobeniusEnd.toEnd _ (T z.proj) z.snd⟩ : OS)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.smoothBundle
  intro T hT
  have hp : ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model)) (𝓡 4) ∞
      (fun z : OS => z.proj) := Bundle.contMDiff_proj E.Fiber
  have hΦ := (H.inclusion_smooth.comp hT).comp hp
  exact hΦ.clm_bundle_apply contMDiff_id

private theorem smooth_end_star (T : EndSection E) (hT : SmoothEndSection E H T) :
    SmoothEndSection E H (fun p => star (T p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro q
  let t := trivializationAt F W q
  let starCLM : F →L[ℝ] F :=
    (starLinearEquiv ℝ (A := F)).toLinearMap.toContinuousLinearMap
  have hx := (Bundle.contMDiffAt_section q).mp (hT q)
  have hf := starCLM.contDiff.contMDiff.contMDiffAt.comp q hx
  apply (Bundle.contMDiffAt_section q).mpr
  apply hf.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F W q)]
    with p hp
  let L := t.continuousLinearEquivAt ℝ p hp
  change (t (⟨p,star (T p)⟩ : FS)).2 = star (t (⟨p,T p⟩ : FS)).2
  change L (star (T p)) = star (L (T p))
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  change ASDAdjoint.FrobeniusEnd.toEnd _ (t.continuousLinearEquivAt ℝ p hp (star (T p))) =
    (ASDAdjoint.FrobeniusEnd.toEnd _ (t.continuousLinearEquivAt ℝ p hp (T p))).adjoint
  rw [H.frame_conjugation q p hp (star (T p)), H.frame_conjugation q p hp (T p)]
  exact unitary_conj_star (H.unitaryFrame q p hp) (ASDAdjoint.FrobeniusEnd.toEnd _ (T p))

private def native_end_id (q : P) : W q := ContinuousLinearMap.id ℂ (E.Fiber q)

private def model_end_id : F := ContinuousLinearMap.id ℂ SU2Model

private theorem smooth_end_affine (T : EndSection E) (hT : SmoothEndSection E H T)
    (c d : ℂ) :
    SmoothEndSection E H (fun q => c • T q + d • native_end_id E q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro q
  let t := trivializationAt F W q
  let A : F →L[ℝ] F :=
    (c • LinearMap.id : F →ₗ[ℂ] F).toContinuousLinearMap.restrictScalars ℝ
  let Z : F := d • model_end_id
  have hx := (Bundle.contMDiffAt_section q).mp (hT q)
  have hconst : ContMDiffAt (𝓡 4) 𝓘(ℝ,F) ∞ (fun _ : P => Z) q := contMDiffAt_const
  have hs := (A.contDiff.contMDiff.contMDiffAt.comp q hx).add hconst
  apply (Bundle.contMDiffAt_section q).mpr
  apply hs.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F W q)]
    with p hp
  let L := t.continuousLinearEquivAt ℝ p hp
  change L (c • T p + d • native_end_id E p) =
    c • L (T p) + d • model_end_id
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  change ASDAdjoint.FrobeniusEnd.toEnd _ (t.continuousLinearEquivAt ℝ p hp
    (c • T p + d • native_end_id E p)) =
      ASDAdjoint.FrobeniusEnd.toEnd _ (c • L (T p) + d • model_end_id)
  rw [H.frame_conjugation q p hp]
  let U := H.unitaryFrame q p hp
  have hTval := DFunLike.congr_fun (H.frame_conjugation q p hp (T p))
  refine ContinuousLinearMap.ext fun v => ?_
  change U (c • (ASDAdjoint.FrobeniusEnd.toEnd _ (T p)) (U.symm v) + d • U.symm v) =
    c • (ASDAdjoint.FrobeniusEnd.toEnd _ (L (T p))) v + d • v
  rw [map_add, map_smul, map_smul, U.apply_symm_apply, hTval]
  rfl

private theorem smooth_parallel_gauge (a : ContinuousGauge E)
    (h : SmoothEndSection E H (fun q => (a.map q).toContinuousLinearMap))
    (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : NativeEndConnection E H A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    (∀ (q : P) (v : TangentSpace (𝓡 4) q), DA.val (fun p => (a.map p).toContinuousLinearMap) q v = 0) →
    ∃ aS : ASDConfiguration.SmoothGauge E,
      ContinuousGauge.ofSmooth E aS = a ∧ ASDConfiguration.Intertwines E aS A A := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro hz
  have hs := smooth_end_action E H _ h
  have hstar := smooth_end_star E H _ h
  have hinvMap : (fun p => star (show W p from (a.map p).toContinuousLinearMap)) =
      (fun p => (a.map p).symm.toContinuousLinearMap) := by
    funext p
    exact (unitary_inverse_is_adjoint (a.map p) (a.hermitian p)).symm
  rw [hinvMap] at hstar
  have hsinv := smooth_end_action E H _ hstar
  let aS : ASDConfiguration.SmoothGauge E :=
    ⟨a.map, a.hermitian, a.determinant, hs, hsinv⟩
  refine ⟨aS, ?_, ?_⟩
  · cases a
    rfl
  · intro s hs' q v
    have hc := DA.property.2 (fun p => (a.map p).toContinuousLinearMap) s h hs' q v
    rw [hz, show ASDAdjoint.FrobeniusEnd.toEnd _ (0 : W q) (s q) = 0 from rfl] at hc
    exact sub_eq_zero.mp hc.symm

end TotalMaps




open scoped InnerProduct

private theorem complex_exists_sq (z : ℂ) : ∃ s : ℂ, s * s = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_add, add_halves, Complex.exp_log hz]

private theorem exists_eigenpair_finrank_two {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (hX : Module.finrank ℂ X = 2) (U : X →ₗ[ℂ] X) :
    ∃ (lam : ℂ) (v : X), v ≠ 0 ∧ U v = lam • v := by
  let e : Module.Basis (Fin 2) ℂ X := Module.finBasisOfFinrankEq ℂ X hX
  let a : ℂ := e.repr (U (e 0)) 0
  let c : ℂ := e.repr (U (e 0)) 1
  let b : ℂ := e.repr (U (e 1)) 0
  let d : ℂ := e.repr (U (e 1)) 1
  have hUe0 : U (e 0) = a • e 0 + c • e 1 := by
    have h := (e.sum_repr (U (e 0))).symm
    rwa [Fin.sum_univ_two] at h
  have hUe1 : U (e 1) = b • e 0 + d • e 1 := by
    have h := (e.sum_repr (U (e 1))).symm
    rwa [Fin.sum_univ_two] at h
  by_cases hb : b = 0
  · refine ⟨d, e 1, e.ne_zero 1, ?_⟩
    rw [hUe1, hb, zero_smul, zero_add]
  · obtain ⟨s, hs⟩ := complex_exists_sq ((a - d) ^ 2 + 4 * b * c)
    let lam : ℂ := (a + d + s) / 2
    have hquad : (lam - a) * (lam - d) = b * c := by
      have h4 : 4 * ((lam - a) * (lam - d)) = 4 * (b * c) := by
        dsimp only [lam]
        linear_combination hs
      have hne : (4 : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ hne h4
    let v : X := b • e 0 + (lam - a) • e 1
    have hv0 : v ≠ 0 := by
      intro hv
      have hcoord := congrArg (fun x => e.repr x 0) hv
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      simp only [v, map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.zero_apply, e.repr_self, Finsupp.single_apply, smul_eq_mul, ite_true,
        h10, ite_false, mul_one, mul_zero, add_zero] at hcoord
      exact hb hcoord
    refine ⟨lam, v, hv0, ?_⟩
    dsimp only [v]
    rw [map_add, map_smul, map_smul, hUe0, hUe1]
    have hc1 : b * a + (lam - a) * b = lam * b := by ring
    have hc2 : b * c + (lam - a) * d = lam * (lam - a) := by
      linear_combination -hquad
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul, hc1, hc2, smul_add, smul_smul, smul_smul]

private theorem unitary_rank_two_eigenbasis {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [CompleteSpace X]
    (hX : Module.finrank ℂ X = 2) (U : X ≃L[ℂ] X)
    (hU : ∀ v w, inner ℂ (U v) (U w) = inner ℂ v w) :
    ∃ (b : OrthonormalBasis (Fin 2) ℂ X) (lam μ : ℂ),
      U (b 0) = lam • b 0 ∧ U (b 1) = μ • b 1 := by
  classical
  letI : Fact (Module.finrank ℂ X = 1 + 1) := ⟨hX⟩
  let Uₗ : X →ₗ[ℂ] X := U.toContinuousLinearMap.toLinearMap
  obtain ⟨lam, v, hv0, hvlam⟩ := exists_eigenpair_finrank_two hX Uₗ
  change U v = lam • v at hvlam
  have hlam0 : lam ≠ 0 := by
    intro h
    apply hv0
    apply U.injective
    simpa [h] using hvlam
  let r : ℂ := ((‖v‖ : ℝ) : ℂ)⁻¹
  let x := r • v
  have hx1 : ‖x‖ = 1 := by
    dsimp [x,r]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx1
  have hxlam : U x = lam • x := by simp [x,hvlam,smul_smul,mul_comm]
  let b₁ := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℂ) (n := 1) hx0
  let y : X := b₁ 0
  have hy1 : ‖y‖ = 1 := b₁.orthonormal.norm_eq_one 0
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy1
  have hxy : inner ℂ x y = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b₁ 0).property
  have hUy : inner ℂ x (U y) = 0 := by
    have h := hU x y
    rw [hxlam,hxy,inner_smul_left,mul_eq_zero] at h
    exact h.resolve_left (by simpa using hlam0)
  have huMem : U y ∈ ℂ ∙ y :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hx0 hy0 hUy hxy
  obtain ⟨μ,hμ⟩ := Submodule.mem_span_singleton.mp huMem
  let fam : Fin 2 → X := ![x,y]
  have hfam : Orthonormal ℂ fam := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [fam, inner_self_eq_norm_sq_to_K, hx1]
    · simpa [fam] using hxy
    · simpa [fam] using (inner_eq_zero_symm.mp hxy)
    · simp [fam, inner_self_eq_norm_sq_to_K, hy1]
  have hb := hfam.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hX.symm)
  exact ⟨OrthonormalBasis.mk hfam hb.ge, lam, μ, by simpa [fam] using hxlam, by simpa [fam] using hμ.symm⟩

private theorem orthogonal_projection_slots {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (b : OrthonormalBasis (Fin 2) ℂ X) (Q : X →L[ℂ] X)
    (h₀ : Q (b 0) = b 0) (h₁ : Q (b 1) = 0) :
    (∀ v, Q (Q v) = Q v) ∧
    (∀ v w, inner ℂ (Q v) w = inner ℂ v (Q w)) ∧
    Module.finrank ℂ (LinearMap.range Q.toLinearMap) = 1 := by
  let L : Submodule ℂ X := ℂ ∙ b 0
  have h0 : b 0 ∈ L := Submodule.mem_span_singleton_self _
  have h1 : b 1 ∈ Lᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (b.orthonormal.inner_eq_zero (by decide))
  have hEq : Q = L.starProjection := by
    have lh : Q.toLinearMap = L.starProjection.toLinearMap := by
      apply b.toBasis.ext
      intro i
      fin_cases i
      · exact h₀.trans (L.starProjection_eq_self_iff.mpr h0).symm
      · exact h₁.trans (L.starProjection_apply_eq_zero_iff.mpr h1).symm
    ext x
    exact DFunLike.congr_fun lh x
  subst Q
  refine ⟨fun v => L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem v), ?_, ?_⟩
  · exact fun v w => L.inner_starProjection_left_eq_right v w
  · change Module.finrank ℂ L.starProjection.range = 1
    rw [Submodule.range_starProjection]
    exact finrank_span_singleton (b.orthonormal.ne_zero 0)

section Spectral

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
open ASDWeightedGauge

local notation "P" => ASDGeometry.Complement G
local notation "F" => ASDWeightedGauge.EndModel
local notation "W" => ASDWeightedGauge.EndFiber E
local notation "FS" => TotalSpace F W
local notation "OS" => ASDWeightedGauge.OriginalTotal E

include H in
private theorem gauge_eigen_data (u : ASDConfiguration.SmoothGauge E) (q : P) :
    ∃ (b : OrthonormalBasis (Fin 2) ℂ (E.Fiber q)) (lam μ : ℂ),
      u.map q (b 0) = lam • b 0 ∧ u.map q (b 1) = μ • b 1 ∧ lam * μ = 1 ∧
      LinearMap.trace ℂ (E.Fiber q) (u.map q).toContinuousLinearMap.toLinearMap = lam + μ := by
  letI := G.ambientCharts
  letI := H.fiberBundle
  let hq := FiberBundle.mem_baseSet_trivializationAt F W q
  let e := H.unitaryFrame q q hq
  have hX : Module.finrank ℂ (E.Fiber q) = 2 := by
    simpa [SU2Model] using e.toLinearEquiv.finrank_eq
  obtain ⟨b,lam,μ,hlam,hμ⟩ :=
    unitary_rank_two_eigenbasis hX (u.map q) (u.hermitian q)
  refine ⟨b,lam,μ,hlam,hμ, ?_, ?_⟩
  · let D := E.bundle.determinant q.val
    have hno : D ![b 0, b 1] ≠ 0 := by
      have h := E.bundle.determinant_normalized q.val (b 0) (b 1)
      simp only [b.orthonormal.norm_eq_one, b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
        norm_zero, one_pow, one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
      intro hz
      norm_num [D, hz] at h
    have hD := u.determinant q (b 0) (b 1)
    change D ![u.map q (b 0), u.map q (b 1)] = D ![b 0, b 1] at hD
    rw [hlam,hμ] at hD
    have hh := D.map_smul_univ (![lam,μ]) (![b 0,b 1])
    have hvec : (fun i => (![lam,μ] : Fin 2 → ℂ) i • (![b 0,b 1] : Fin 2 → E.Fiber q) i)
        = ![lam • b 0, μ • b 1] := by funext i; fin_cases i <;> simp
    rw [hvec,Fin.prod_univ_two] at hh
    rw [hh] at hD
    exact mul_right_cancel₀ hno (hD.trans (one_mul _).symm)
  · rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply, hlam,hμ]

private theorem end_trace_smooth (T : EndSection E) (hT : SmoothEndSection E H T) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞
      (fun q => LinearMap.trace ℂ (E.Fiber q) (ASDAdjoint.FrobeniusEnd.toEnd _ (T q)).toLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro q
  let t := trivializationAt F W q
  let tr : F →L[ℝ] ℂ := (ASDAdjoint.FrobeniusEnd.trace SU2Model).toContinuousLinearMap
  have h := tr.contDiff.contMDiff.contMDiffAt.comp q ((Bundle.contMDiffAt_section q).mp (hT q))
  apply h.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F W q)]
    with p hp
  let L := t.continuousLinearEquivAt ℝ p hp
  change LinearMap.trace ℂ (E.Fiber p) (ASDAdjoint.FrobeniusEnd.toEnd _ (T p)).toLinearMap =
    LinearMap.trace ℂ SU2Model (ASDAdjoint.FrobeniusEnd.toEnd _ (L (T p))).toLinearMap
  rw [H.frame_conjugation q p hp]
  exact (LinearMap.trace_conj' _ (H.unitaryFrame q p hp).toLinearEquiv).symm


private theorem local_const_of_zero_derivative (τ : P → ℂ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ τ →
    (∀ q, mfderiv (𝓡 4) 𝓘(ℝ,ℂ) τ q = 0) → IsLocallyConstant τ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hτ hd
  rw [IsLocallyConstant.iff_eventually_eq]
  intro q
  let e := extChartAt (𝓡 4) q
  let z := e q
  have hzt : z ∈ e.target := mem_extChartAt_target q
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓡 4) q) z hzt
  let ξ : Coord → ℂ := τ ∘ e.symm
  have hξ (x : Coord) (hx : x ∈ Metric.ball z r) : HasFDerivAt (𝕜 := ℝ) ξ 0 x := by
    have hm := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) q x (hrsub hx)).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (hrsub hx))).mdifferentiableAt (by simp)
    have hs := (hτ (e.symm x)).mdifferentiableAt (by simp)
    have hv := mfderiv_comp x hs hm
    rw [hd, ContinuousLinearMap.zero_comp] at hv
    have hf0 : fderiv ℝ ξ x = 0 := by
      ext w
      have hw := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) hv
      rw [mfderiv_eq_fderiv] at hw
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hw
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ξ x)).symm.injective (hw.trans (map_zero _).symm)
    exact (hs.comp x hm).differentiableAt.hasFDerivAt.congr_fderiv hf0
  have hEq := Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ) (f := ξ) (g := fun _ : Coord => ξ z)
    (convex_ball z r).isPreconnected
    (fun x hx => (hξ x hx).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := ξ z))
    (fun x hx => by rw [(hξ x hx).fderiv, (hasFDerivAt_const (ξ z) x).fderiv])
    (Metric.mem_ball_self hr) rfl
  have he := (contMDiffAt_extChartAt (I := 𝓡 4) (x := q) (n := ∞)).continuousAt
  filter_upwards [he.preimage_mem_nhds (Metric.ball_mem_nhds z hr),
    (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds (mem_extChartAt_source q)]
    with p hp hps
  have hpz := hEq hp
  simpa only [ξ, Function.comp_apply, z, e, e.left_inv hps, e.left_inv (mem_extChartAt_source q)] using hpz

private theorem trace_of_parallel_gauge_constant
    (A : ASDConfiguration.SmoothSU2Connection E) (u : ASDConfiguration.SmoothGauge E)
    (hU : SmoothEndSection E H (fun q => (u.map q).toContinuousLinearMap))
    (hp : ASDConfiguration.Intertwines E u A A) :
    letI := G.ambientCharts; letI := G.ambientManifold
    IsLocallyConstant (fun q : P => LinearMap.trace ℂ (E.Fiber q)
      (u.map q).toContinuousLinearMap.toLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := original_fiber_smooth E
  let τ (q : P) := LinearMap.trace ℂ (E.Fiber q) (u.map q).toContinuousLinearMap.toLinearMap
  have hτ := end_trace_smooth E H _ hU
  have hSum (q : P) (v : E.Fiber q) : u.map q v + (u.map q).symm v = τ q • v := by
    obtain ⟨b,lam,μ,hlam,hμ,hprod,htrace⟩ := gauge_eigen_data E H u q
    have hilam : (u.map q).symm (b 0) = μ • b 0 := by
      apply (u.map q).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, hlam, smul_smul, mul_comm μ lam, hprod, one_smul]
    have hiμ : (u.map q).symm (b 1) = lam • b 1 := by
      apply (u.map q).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, hμ, smul_smul, hprod, one_smul]
    let L : E.Fiber q →L[ℂ] E.Fiber q :=
      (u.map q).toContinuousLinearMap + (u.map q).symm.toContinuousLinearMap
    let R : E.Fiber q →L[ℂ] E.Fiber q := τ q • ContinuousLinearMap.id ℂ _
    have he : L.toLinearMap = R.toLinearMap := by
      apply b.toBasis.ext
      intro i
      fin_cases i
      · change u.map q (b 0) + (u.map q).symm (b 0) = τ q • b 0
        rw [hlam,hilam,← add_smul]
        exact congrArg (· • b 0) htrace.symm
      · change u.map q (b 1) + (u.map q).symm (b 1) = τ q • b 1
        rw [hμ,hiμ,← add_smul,add_comm μ lam]
        exact congrArg (· • b 1) htrace.symm
    exact DFunLike.congr_fun he v
  apply local_const_of_zero_derivative τ hτ
  intro q
  ext v
  obtain ⟨b,_,_,_,_,_,_⟩ := gauge_eigen_data E H u q
  let e := trivializationAt SU2Model E.Fiber q
  have hq := FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber q
  let ξ : ASDConfiguration.Section E := fun p => e.symm p (e ⟨q,b 0⟩).2
  have hξ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p => (⟨p,ξ p⟩ : OS)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff).2
    refine (contMDiffOn_const (c := (e ⟨q,b 0⟩).2)).congr ?_
    intro p hp'
    dsimp only [ξ]
    rw [e.apply_mk_symm hp']
  obtain ⟨s,hs,hg⟩ := original_local_smooth_section_has_global_germ («F» := SU2Model)
    (V := E.Fiber) e.baseSet e.open_baseSet q hq ξ hξ
  have hs0 : s q ≠ 0 := by
    rw [hg.self_of_nhds]
    change e.symm q (e ⟨q,b 0⟩).2 ≠ 0
    rw [e.symm_apply_apply_mk hq]
    exact b.orthonormal.ne_zero 0
  let su : ASDConfiguration.Section E := fun p => u.map p (s p)
  let si : ASDConfiguration.Section E := fun p => (u.map p).symm (s p)
  have hsu : ASDConfiguration.SmoothSection E su := u.smooth.comp hs
  have hsi : ASDConfiguration.SmoothSection E si := u.inverse_smooth.comp hs
  have hsiPar : A.val.val si q v = (u.map q).symm (A.val.val s q v) := by
    apply (u.map q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hp si hsi q v]
    simp [si]
  have hAdd := A.val.val.isCovariantDerivativeOnUniv.add
    ((hsu q).mdifferentiableAt (by simp)) ((hsi q).mdifferentiableAt (by simp)) (by simp : q ∈ univ)
  have hsEq : su + si = fun p => τ p • s p := funext (fun p => hSum p (s p))
  have hA := congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L v) hAdd
  have hL := A.property.1 τ s hτ hs q v
  rw [hsEq] at hA
  change A.val.val (fun p => τ p • s p) q v =
    A.val.val su q v + A.val.val si q v at hA
  rw [hL, hp s hs q v, hsiPar, hSum] at hA
  have hh : mvfderiv (𝓡 4) τ q v • s q = 0 := add_left_cancel (hA.trans (add_zero _).symm)
  exact (smul_eq_zero.mp hh).resolve_right hs0

private theorem continuous_gauge_ext {u v : ContinuousGauge E} (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem match_eigen_roots {lam μ x y : ℂ}
    (hs : x + y = lam + μ) (hp : x * y = 1) (hprod : lam * μ = 1) :
    (x = lam ∧ y = μ) ∨ (x = μ ∧ y = lam) := by
  have h0 : (x-lam)*(x-μ) = 0 := by
    calc
      _ = x*x - x*(lam+μ) + lam*μ := by ring
      _ = x*x - x*(x+y) + x*y := by rw [← hs,hprod,hp]
      _ = 0 := by ring
  rcases mul_eq_zero.mp h0 with h | h
  · left
    have h' := sub_eq_zero.mp h
    exact ⟨h', add_left_cancel (by simpa only [h'] using hs)⟩
  · right
    have h' := sub_eq_zero.mp h
    have he : μ + y = μ + lam := by simpa only [h',add_comm lam μ] using hs
    exact ⟨h', add_left_cancel he⟩

private theorem reducible_from_smooth_stabilizer
    (A : ASDConfiguration.SmoothSU2Connection E) (u : ASDConfiguration.SmoothGauge E)
    (hU : SmoothEndSection E H (fun q => (u.map q).toContinuousLinearMap))
    (hp : ASDConfiguration.Intertwines E u A A)
    (hpre : IsPreconnected (univ : Set P))
    (hPlus : ContinuousGauge.ofSmooth E u ≠ ContinuousGauge.identity E)
    (hMinus : ContinuousGauge.ofSmooth E u ≠ ContinuousGauge.minusIdentity E) :
    ASDConfiguration.IsReducible E A := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hn : Nonempty P := by
    by_contra hh
    haveI : IsEmpty P := not_nonempty_iff.mp hh
    apply hPlus
    exact continuous_gauge_ext E (funext (fun q => isEmptyElim q))
  obtain ⟨q₀⟩ := hn
  obtain ⟨b₀,lam,μ,hlam,hμ,hProd,hTrace⟩ := gauge_eigen_data E H u q₀
  have hLoc := trace_of_parallel_gauge_constant E H A u hU hp
  have hRoots (q : P) : ∃ b : OrthonormalBasis (Fin 2) ℂ (E.Fiber q),
      (u.map q (b 0) = lam • b 0 ∧ u.map q (b 1) = μ • b 1) ∨
      (u.map q (b 0) = μ • b 0 ∧ u.map q (b 1) = lam • b 1) := by
    obtain ⟨b,x,y,hx,hy,hxy,ht⟩ := gauge_eigen_data E H u q
    have hs := hLoc.apply_eq_of_isPreconnected hpre (mem_univ q) (mem_univ q₀)
    rw [ht,hTrace] at hs
    rcases match_eigen_roots hs hxy hProd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨b,Or.inl ⟨hx,hy⟩⟩
    · exact ⟨b,Or.inr ⟨hx,hy⟩⟩
  have hNe : lam ≠ μ := by
    intro hEq
    have hScalar (q : P) (v : E.Fiber q) : u.map q v = lam • v := by
      obtain ⟨b,hb⟩ := hRoots q
      let R : E.Fiber q →L[ℂ] E.Fiber q := lam • ContinuousLinearMap.id ℂ _
      have hm : (u.map q).toContinuousLinearMap.toLinearMap = R.toLinearMap := by
        apply b.toBasis.ext
        intro i
        have hh : u.map q (b 0) = lam • b 0 ∧ u.map q (b 1) = lam • b 1 := by
          rcases hb with hb | hb <;> simpa only [← hEq] using hb
        fin_cases i
        · exact hh.1
        · exact hh.2
      exact DFunLike.congr_fun hm v
    have hp0 : (lam-1)*(lam+1) = 0 := by
      rw [← hEq] at hProd
      linear_combination hProd
    rcases mul_eq_zero.mp hp0 with h | h
    · apply hPlus
      apply continuous_gauge_ext E
      funext q
      ext v
      simpa [sub_eq_zero.mp h, ContinuousGauge.identity, ContinuousGauge.ofSmooth] using hScalar q v
    · apply hMinus
      apply continuous_gauge_ext E
      funext q
      ext v
      have hm : lam = -1 := eq_neg_of_add_eq_zero_left h
      simpa [hm, ContinuousGauge.minusIdentity, ContinuousGauge.ofSmooth] using hScalar q v
  let c : ℂ := (lam-μ)⁻¹
  let d : ℂ := -(c * μ)
  let Q (q : P) : E.Fiber q →L[ℂ] E.Fiber q :=
    c • (u.map q).toContinuousLinearMap + d • ContinuousLinearMap.id ℂ _
  have hQ (q : P) (v : E.Fiber q) :
      (u.map q v = lam • v → Q q v = v) ∧ (u.map q v = μ • v → Q q v = 0) := by
    constructor <;> intro hv
    · change c • u.map q v + d • v = v
      rw [hv, smul_smul, ← add_smul]
      have hc : c * lam + d = 1 := by dsimp [c,d]; field_simp [sub_ne_zero.mpr hNe]; ring
      rw [hc,one_smul]
    · change c • u.map q v + d • v = 0
      rw [hv, smul_smul, ← add_smul]
      simp [d]
  have hProj (q : P) :
      (∀ v, Q q (Q q v) = Q q v) ∧
      (∀ v w, inner ℂ (Q q v) w = inner ℂ v (Q q w)) ∧
      Module.finrank ℂ (LinearMap.range (Q q).toLinearMap) = 1 := by
    obtain ⟨b,hb⟩ := hRoots q
    rcases hb with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact orthogonal_projection_slots b (Q q) ((hQ q _).1 h0) ((hQ q _).2 h1)
    · let b' := b.reindex (Equiv.swap (0 : Fin 2) 1)
      apply orthogonal_projection_slots b' (Q q)
      · simpa [b'] using (hQ q _).1 h1
      · simpa [b'] using (hQ q _).2 h0
  have hsQ : SmoothEndSection E H (fun q => Q q) := smooth_end_affine E H _ hU c d
  refine ⟨Q, (fun q => (hProj q).1), (fun q => (hProj q).2.1),
    (fun q => (hProj q).2.2), smooth_end_action E H _ hsQ, ?_⟩
  intro s hs q v
  let su : ASDConfiguration.Section E := fun p => u.map p (s p)
  have hsu : ASDConfiguration.SmoothSection E su := u.smooth.comp hs
  let sc : ASDConfiguration.Section E := fun p => c • su p
  let sd : ASDConfiguration.Section E := fun p => d • s p
  have hsc : ASDConfiguration.SmoothSection E sc := by
    have hcAct := (smooth_end_action E H _
      (smooth_end_affine E H (fun q => (u.map q).toContinuousLinearMap) hU c (0 : ℂ))).comp hs
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (ASDConfiguration.sectionTotal E sc)
    convert hcAct using 1
    funext p
    change (⟨p, c • u.map p (s p)⟩ : OS) = ⟨p, c • u.map p (s p) + (0 : ℂ) • s p⟩
    simp only [zero_smul, add_zero]
  have hsd : ASDConfiguration.SmoothSection E sd := by
    have hdAct := (smooth_end_action E H _
      (smooth_end_affine E H (fun q => (u.map q).toContinuousLinearMap) hU (0 : ℂ) d)).comp hs
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (ASDConfiguration.sectionTotal E sd)
    convert hdAct using 1
    funext p
    change (⟨p, d • s p⟩ : OS) = ⟨p, (0 : ℂ) • u.map p (s p) + d • s p⟩
    simp only [zero_smul, zero_add]
  have hAdd := A.val.val.isCovariantDerivativeOnUniv.add
    ((hsc q).mdifferentiableAt (by simp)) ((hsd q).mdifferentiableAt (by simp)) (by simp : q ∈ univ)
  have h := congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L v) hAdd
  have hc := A.property.1 (fun _ => c) su contMDiff_const hsu q v
  have hd := A.property.1 (fun _ => d) s contMDiff_const hs q v
  have hsEq : (fun p => Q p (s p)) = sc + sd := rfl
  rw [hsEq]
  change _ = c • u.map q (A.val.val s q v) + d • A.val.val s q v
  rw [← hp s hs q v]
  simpa [sc,sd,mvfderiv] using h.trans (congrArg₂ (· + ·) hc hd)

end Spectral






theorem the_original_weak_stabilizer_is_the_same_smooth_parallel_gauge_and_line :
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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Config := ASDClosedGraph.Configuration E J S.atlas g μ S.reference S.nativeAdjoint m;
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let Stabilizes := ASDWeightedGauge.Stabilizes E H S.atlas g μ m J S.reference S.nativeAdjoint S.nativeEnd;
  let SmoothRep := fun (a : Config) (aa : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref S.nativeAdjoint 1 (m-1) (fun _ => 1) a aa ∧
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel aa;
  ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a : Config) (aa : ASDAdjoint.CovariantTensor E 1),
    SmoothRep a aa → A.val.val = ASDAdjoint.addToConnection E Aref aa →
    (∀ u : S.Gauge, Stabilizes u a →
      ∃ uS : ASDConfiguration.SmoothGauge E,
        ASDWeightedGauge.ContinuousGauge.ofSmooth E uS = gm u ∧
        ASDConfiguration.Intertwines E uS A A) ∧
    (IsPreconnected (Set.univ : Set P) →
      ASDWeightedGauge.Reducible E H S.atlas g μ m J S.reference S.nativeAdjoint S.nativeEnd a →
      ASDConfiguration.IsReducible E A)
 :=
by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan TanMap EndMap hGeom hTan hEnd m Config gm Stabilizes SmoothRep A a aa hRep hA
  let DA := NativeEndConnectionConstruction.nativeEndConnection E H A
  have hStabilizer (u : S.Gauge) (hu : Stabilizes u a) :
      ∃ uS : ASDConfiguration.SmoothGauge E,
        ASDWeightedGauge.ContinuousGauge.ofSmooth E uS = gm u ∧
        ASDConfiguration.Intertwines E uS A A ∧
        ASDWeightedGauge.SmoothEndSection E H (fun q => (uS.map q).toContinuousLinearMap) := by
    obtain ⟨a₁,a₂,T,h₁,h₂,hJet,hm,hEq⟩ := hu
    have hSame (a' : ASDAdjoint.CovariantTensor E 1)
        (ha' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref S.nativeAdjoint 1 (m-1)
          (fun _ => 1) a a') : ∀ᵐ q ∂μ, a' q = aa q := by
      have heq := ha'.trans hRep.1.symm
      filter_upwards [heq] with q hq
      exact equal_tensor_of_native_readout ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis a' aa q hq
    let j : Fin m := ⟨0,hm⟩
    let T₁ : CovariantSobolev.Tensor (n := 4) (V := V) 1 := T j.succ
    have hW : CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E (gm u)) T₁ := by
      have hh := hJet.2.1 j
      change CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (T 0) T₁ at hh
      rwa [hJet.1] at hh
    have hComm : ∀ᵐ q ∂μ, ∀ (v : Tan q) (w : E.Fiber q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ q (fun _ => v)) w =
          (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) ((gm u).map q w) := by
      filter_upwards [hSame a₁ h₁, hSame a₂ h₂, hEq hm] with q hq₁ hq₂ hq
      intro v w
      have hq' := hq v w
      rw [hq₁, hq₂] at hq'
      exact eq_sub_of_add_eq hq'
    have hRest := weak_stabilizer_end_regular E H g μ hGeom.volume
      S.reference A S.nativeEnd DA aa hA (gm u) T₁ hW hComm
    have hSmooth := section_of_smooth_end_coordinates E H (gm u) hRest.1
    obtain ⟨uS, huS, hInter⟩ := smooth_parallel_gauge E H (gm u) hSmooth A DA hRest.2
    have mapsEq : uS.map = (gm u).map :=
      congrArg ASDWeightedGauge.ContinuousGauge.map huS
    exact ⟨uS, huS, hInter, by simpa only [mapsEq] using hSmooth⟩
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨uS,huS,hInter,_⟩ := hStabilizer u hu
    exact ⟨uS,huS,hInter⟩
  ·
    intro hPre hRed
    obtain ⟨u,hu,hPlus,hMinus⟩ := hRed
    obtain ⟨uS,huS,hInter,hSmooth⟩ := hStabilizer u hu
    exact reducible_from_smooth_stabilizer E H A uS hSmooth hInter hPre
      (fun h => hPlus (huS.symm.trans h)) (fun h => hMinus (huS.symm.trans h))


end KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
