import KnotHolonomy.ProofExecution20261113.OriginalMetricFrameReadsTheSignedPhysicalHodge
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelfDualLimitsRecoverPositiveFrameCoordinates

universe u

private theorem orient_limit {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (τ : P → ℝ) (ht : ∀ q, ‖τ q‖ = 1) :
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    ∀ (Z : ℕ → Lp V₂ 2 μ) (x : Lp V₂ 2 μ),
    (∀ n, ∀ᵐ q ∂μ, J (Z n q) = τ q • Z n q) →
    Tendsto Z atTop (𝓝 x) →
    (∀ᵐ q ∂μ, J (x q) = τ q • x q) ∧
    ∃ z : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6, z q i = (if i.val < 3 then τ q else 1) * x q i) ∧
      (∀ᵐ q ∂μ, J (z q) = z q) ∧ ‖z‖ = ‖x‖ ∧ (x = 0 ↔ z = 0) := by
  intro V₂ perm J Z x hZ hx
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have hxJ : ∀ᵐ q ∂μ, J (x q) = τ q • x q := by
    filter_upwards [hs, ae_all_iff.mpr hZ] with q hq he
    have h₁ := (J.continuous.tendsto (x q)).comp hq
    have h₂ := hq.const_smul (τ q)
    exact tendsto_nhds_unique (h₁.congr (fun n => he (s n))) h₂
  let idx := fun i : Fin 6 => if i.val < 3 then ASDGeometry.complementaryPair i else i
  let copy := fun v : V₂ => (WithLp.toLp 2 (fun i => v (idx i)) : V₂)
  have hc : Continuous copy := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp
      (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (idx i)).continuous)
  have hfix (v : V₂) : J (copy v) = copy v := by
    ext i
    fin_cases i <;> rfl
  have hr : ∀ᵐ q ∂μ, ∀ i : Fin 6,
      copy (x q) i = (if i.val < 3 then τ q else 1) * x q i := by
    filter_upwards [hxJ] with q hq i
    change x q (if i.val < 3 then ASDGeometry.complementaryPair i else i) = _
    by_cases h : i.val < 3
    · rw [ite_eq_left h, ite_eq_left h]
      exact congrArg (fun v : V₂ => v i) hq
    · rw [ite_eq_right h, ite_eq_right h, one_mul]
  have hn : ∀ᵐ q ∂μ, ‖copy (x q)‖ = ‖x q‖ := by
    filter_upwards [hr] with q hq
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, norm_mul]
    split <;> simp [ht q]
  have hm : MemLp (fun q => copy (x q)) 2 μ :=
    (Lp.memLp x).norm.mono' (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x))
      (hn.mono fun _ h => h.le)
  let z := hm.toLp _
  have hz : ∀ᵐ q ∂μ, z q = copy (x q) := hm.coeFn_toLp
  have hzn : ∀ᵐ q ∂μ, ‖z q‖ = ‖x q‖ := by
    filter_upwards [hz, hn] with q hq he
    rw [hq, he]
  have heq : ‖z‖ = ‖x‖ := le_antisymm
    (Lp.norm_le_norm_of_ae_le (hzn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hzn.mono fun _ h => h.ge))
  refine ⟨hxJ, z, ?_, ?_, heq, ?_⟩
  · filter_upwards [hz, hr] with q hq h
    rw [hq]
    exact h
  · filter_upwards [hz] with q hq
    rw [hq, hfix]
  · rw [← norm_eq_zero, ← norm_eq_zero (E := Lp V₂ 2 μ) (a := z), heq]

theorem self_dual_limits_recover_positive_frame_coordinates :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  ∀ (β : ℕ → F) (Z : ℕ → Lp V₂ 2 μ) (x : Lp V₂ 2 μ),
    (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
    (∀ n, ∀ᵐ q ∂μ, Z n q = readZero (β n) q) →
    Tendsto Z atTop (𝓝 x) →
    (∀ᵐ q ∂μ, J (x q) = τ q • x q) ∧
    ∃ z : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6, z q i = (if i.val < 3 then τ q else 1) * x q i) ∧
      (∀ᵐ q ∂μ, J (z q) = z q) ∧ ‖z‖ = ‖x‖ ∧ (x = 0 ↔ z = 0) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ F e readZero τ perm J β Z x hβ hZ hx
  have ht (q : P) : ‖τ q‖ = 1 := by
    unfold τ
    split <;> simp
  refine orient_limit μ τ ht Z x ?_ hx
  intro n
  filter_upwards [hZ n] with q hq
  rw [hq]
  exact (OriginalMetricFrameReadsTheSignedPhysicalHodge.metric_frame_reads_the_signed_physical_hodge
    S q).2.2 (β n) (hβ n q)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  ∀ (β : ℕ → F) (Z : ℕ → Lp V₂ 2 μ) (x : Lp V₂ 2 μ),
    (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
    (∀ n, ∀ᵐ q ∂μ, Z n q = readZero (β n) q) →
    Tendsto Z atTop (𝓝 x) →
    (∀ᵐ q ∂μ, J (x q) = τ q • x q) ∧
    ∃ z : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6, z q i = (if i.val < 3 then τ q else 1) * x q i) ∧
      (∀ᵐ q ∂μ, J (z q) = z q) ∧ ‖z‖ = ‖x‖ ∧ (x = 0 ↔ z = 0) := self_dual_limits_recover_positive_frame_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelfDualLimitsRecoverPositiveFrameCoordinates
