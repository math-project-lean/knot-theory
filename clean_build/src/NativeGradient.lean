import K036WholeSourceBlock
import Surgery
import ChartGradient
import NativePiece
import K036OutgoingTangentAddition
import K036OutgoingTangentSquare
import K036SourceExtensionality
import K036CapDiagonalIncoming
import K036SourceInverse
import K036OutgoingDeep
import K036MixedPairAlgebra
import K036SourceAllOrders
import K036OriginalDiagonal
import K036PhysicalPairs
import K036OutgoingKnownCap
import K036CompactDiagonal
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction

/-! Intrinsic first-derivative estimates for the two original cutoff functions. -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace Knot036.Cutoff

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P043NativeScalarJets P043NativeTensorAlgebra P026TensorAllSlots P026LC

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (L : NativeAtlasLaws A) (g : NativeMetricData A)

private theorem metric_lower_on_compact (i : A.Chart) (B : Set A.Model) (hB : IsCompact B)
    (hBD : B ⊆ A.domain i) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ B, ∀ v : A.Model, m * ‖v‖ ^ 2 ≤ g.tensor i z v v := by
  let sphere := Metric.sphere (0 : A.Model) 1
  let U := B ×ˢ sphere
  let Q := fun p : A.Model × A.Model => g.tensor i p.1 p.2 p.2
  have hU : IsCompact U := hB.prod (isCompact_sphere _ _)
  have hm : ContinuousOn (fun p : A.Model × A.Model => g.tensor i p.1) U :=
    (g.smooth i).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hBD hp.1)
  have hQ : ContinuousOn Q U :=
    (hm.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hQpos (p : A.Model × A.Model) (hp : p ∈ U) : 0 < Q p := by
    have hNorm : ‖p.2‖ = 1 := by
      have hDist := Metric.mem_sphere.mp hp.2
      rwa [dist_zero_right] at hDist
    exact g.positive i p.1 (hBD hp.1) p.2 (fun hv => by simpa [hv] using hNorm)
  obtain ⟨m, hm, hMin⟩ := hU.exists_forall_le' hQ hQpos
  refine ⟨m, hm, fun z hz v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  let w : A.Model := ‖v‖⁻¹ • v
  have hNorm : ‖w‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hw : w ∈ sphere := Metric.mem_sphere.mpr (by rw [dist_zero_right, hNorm])
  have hvw : ‖v‖ • w = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hScale : g.tensor i z v v = ‖v‖ ^ 2 * g.tensor i z w w := by
    calc
      _ = g.tensor i z (‖v‖ • w) (‖v‖ • w) :=
        congrArg₂ (fun a b : A.Model => g.tensor i z a b) hvw.symm hvw.symm
      _ = _ := by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [hScale, mul_comm m]
  exact mul_le_mul_of_nonneg_left (hMin (z,w) ⟨hz,hw⟩) (sq_nonneg _)


private theorem native_scalar_first_field (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) (v : Fin 1 → A.Model) :
    field A g rho 1 i z v = fderiv ℝ (fun y => rho (A.projection i y)) z (v 0) := by
  let F := fun y => rho (A.projection i y)
  let e := emptyTensor (E := A.Model) (V := ℝ)
  have hF : DifferentiableAt ℝ F z :=
    ((hrho i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have he := (e.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  have hEmpty : (Finset.univ : Finset (Fin 0)) = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun i _ => Fin.elim0 i)
  change derivative (nativeLC A g i) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
    (scalarSeed F) z v = _
  simp only [derivative_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply,
    hEmpty, Finset.sum_empty, add_zero, sub_zero]
  change fderiv ℝ (e ∘ F) z (v 0) (Fin.tail v) = _
  rw [he] <;> rfl

private theorem native_scalar_first_energy (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    energy A g rho 1 i z = ∑ j : Fin A.dimension,
      (fderiv ℝ (fun y => rho (A.projection i y)) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2 := by
  let e : (Fin 1 → Fin A.dimension) ≃ Fin A.dimension :=
    ⟨fun a => a 0, fun j _ => j, (fun a => by
      funext k
      exact congrArg a (Subsingleton.elim 0 k)), fun _ => rfl⟩
  rw [energy_eq_coefficients A g rho 1 i z hz, coefficientEnergy]
  refine Fintype.sum_equiv e
    (fun a : Fin 1 → Fin A.dimension =>
      ‖field A g rho 1 i z (fun k => Geometry.GG37.nativeMetricFrame A g i z (a k))‖ ^ 2)
    (fun j : Fin A.dimension =>
      (fderiv ℝ (fun y => rho (A.projection i y)) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2) ?_
  intro a
  rw [native_scalar_first_field A g rho hrho i z hz, Real.norm_eq_abs, sq_abs] <;> rfl


variable (f h : M → ℝ)
  (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f (A.projection i z)) (A.domain i))
  (hh : ∀ i, ContDiffOn ℝ ∞ (fun z => h (A.projection i z)) (A.domain i))
  (hf₀ : ∀ p, 0 ≤ f p) (hh₀ : ∀ p, 0 ≤ h p)
  (hUnit : ∀ p, f p ^ 2 + h p ^ 2 = 1)

local notation "F" i => (fun z => f (A.projection i z))
local notation "H" i => (fun z => h (A.projection i z))

include hf hh hf₀ hh₀ hUnit in
private theorem chart_gradient_sum_on (i : A.Chart) (B : Set A.Model) (hB : IsCompact B)
    (hBD : B ⊆ A.domain i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ B,
      (∑ j : Fin A.dimension, ((fderiv ℝ (F i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2 +
        (fderiv ℝ (H i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2)) ≤ C * f (A.projection i z) * h (A.projection i z) := by
  obtain ⟨m, hm, hLower⟩ := metric_lower_on_compact A g i B hB hBD
  obtain ⟨C₀, hC₀, hLocal⟩ := Knot036.Excision.chart_cutoff_gradient_bound
    (A.domain i) B (A.domain_open i) hB hBD (F i) (H i)
    ((hf i).of_le (by simp)) ((hh i).of_le (by simp))
    (fun z _ => hf₀ (A.projection i z)) (fun z _ => hh₀ (A.projection i z))
    (fun z _ => hUnit (A.projection i z))
  let B₀ := C₀ * (1 / m)
  have hB₀ : 0 ≤ B₀ := mul_nonneg hC₀ (div_nonneg zero_le_one hm.le)
  refine ⟨∑ _ : Fin A.dimension, B₀, Finset.sum_nonneg (fun _ _ => hB₀), ?_⟩
  intro z hz
  let p := A.projection i z
  have hFh := mul_nonneg (hf₀ p) (hh₀ p)
  calc
    _ ≤ ∑ _ : Fin A.dimension, B₀ * (f p * h p) := by
      apply Finset.sum_le_sum
      intro j _
      have he : g.tensor i z (Geometry.GG37.nativeMetricFrame A g i z j) (Geometry.GG37.nativeMetricFrame A g i z j) = 1 := by
        exact (Geometry.GG37.nativeMetricFrame_orthonormal A g i z (hBD hz) j j).trans (if_pos rfl)
      have hV : ‖Geometry.GG37.nativeMetricFrame A g i z j‖ ^ 2 ≤ 1 / m :=
        (le_div_iff₀ hm).mpr ((mul_comm _ _).le.trans ((hLower z hz (Geometry.GG37.nativeMetricFrame A g i z j)).trans_eq he))
      calc
        _ ≤ C₀ * f p * h p * ‖Geometry.GG37.nativeMetricFrame A g i z j‖ ^ 2 := hLocal z hz (Geometry.GG37.nativeMetricFrame A g i z j)
        _ ≤ C₀ * f p * h p * (1 / m) := mul_le_mul_of_nonneg_left hV (by
          rw [mul_assoc]
          exact mul_nonneg hC₀ hFh)
        _ = B₀ * (f p * h p) := by dsimp [B₀]; ring
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]


include L hf hh hf₀ hh₀ hUnit in
theorem native_gradient_bound (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, z ∈ A.domain i → A.projection i z ∈ K →
      (∑ j : Fin A.dimension, ((fderiv ℝ (F i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2 +
        (fderiv ℝ (H i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2)) ≤ C * f (A.projection i z) * h (A.projection i z) := by
  classical
  let energySum (i : A.Chart) (z : A.Model) :=
    energy A g f 1 i z + energy A g h 1 i z
  obtain ⟨E, _, hE⟩ := continuous_descent A L energySum
    (fun a z hz => congrArg₂ (· + ·) (energy_arrow A g f hf 1 a z hz) (energy_arrow A g h hh 1 a z hz))
    (fun i => ((energy_smooth A g f hf 1 i).add (energy_smooth A g h hh 1 i)).continuousOn)
  have hRead (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      E (A.projection i z) = ∑ j : Fin A.dimension, ((fderiv ℝ (F i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2 +
        (fderiv ℝ (H i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2) := by
    rw [hE i z hz]
    dsimp only [energySum]
    rw [native_scalar_first_energy A g f hf i z hz,
      native_scalar_first_energy A g h hh i z hz, Finset.sum_add_distrib]
  have hCoverPoint (p : K) : ∃ (U : Set M) (C : ℝ), IsOpen U ∧ (p : M) ∈ U ∧ 0 ≤ C ∧
      ∀ q ∈ U, E q ≤ C * f q * h q := by
    obtain ⟨i,z,hz,hp⟩ := A.covers (p : M)
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (A.domain_open i) z hz
    let V := Metric.ball z (ε / 2)
    let B := Metric.closedBall z (ε / 2)
    have hVB : V ⊆ B := Metric.ball_subset_closedBall
    have hBD : B ⊆ A.domain i :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
    obtain ⟨C, hC, hLocal⟩ := chart_gradient_sum_on A g f h hf hh hf₀ hh₀ hUnit i B
      (isCompact_closedBall _ _) hBD
    refine ⟨A.projection i '' V, C, A.projection_open i V Metric.isOpen_ball (hVB.trans hBD),
      ⟨z, Metric.mem_ball_self (half_pos hε), hp⟩, hC, ?_⟩
    rintro q ⟨y,hy,rfl⟩
    exact (hRead i y (hBD (hVB hy))).trans_le (hLocal y (hVB hy))
  choose U c hU hp hc hLocal using hCoverPoint
  have hCover : K ⊆ ⋃ p : K, U p := fun p hpK => mem_iUnion.mpr ⟨⟨p,hpK⟩, hp ⟨p,hpK⟩⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U hU hCover
  refine ⟨∑ p ∈ J, c p, Finset.sum_nonneg (fun p _ => hc p), ?_⟩
  intro i z hz hzK
  let p := A.projection i z
  obtain ⟨j,hj,hjU⟩ := mem_iUnion₂.mp (hJ hzK)
  have hCoeff := Finset.single_le_sum (fun q (_ : q ∈ J) => hc q) hj
  calc
    _ = E p := (hRead i z hz).symm
    _ ≤ c j * f p * h p := hLocal j p hjU
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (hf₀ p)) (hh₀ p)


include L hf hh hf₀ hh₀ hUnit in
theorem native_gradient_bound_global (K : Set M) (hK : IsCompact K)
    (hConst : ∀ p ∉ K, ∃ a b : ℝ,
      f =ᶠ[𝓝 p] (fun _ => a) ∧ h =ᶠ[𝓝 p] (fun _ => b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, z ∈ A.domain i →
      (∑ j : Fin A.dimension, ((fderiv ℝ (F i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2 +
        (fderiv ℝ (H i) z (Geometry.GG37.nativeMetricFrame A g i z j)) ^ 2)) ≤ C * f (A.projection i z) * h (A.projection i z) := by
  obtain ⟨C,hC,hLocal⟩ := native_gradient_bound A L g f h hf hh hf₀ hh₀ hUnit K hK
  refine ⟨C,hC,fun i z hz => ?_⟩
  by_cases hp : A.projection i z ∈ K
  · exact hLocal i z hz hp
  obtain ⟨a,b,ha,hb⟩ := hConst (A.projection i z) hp
  have hProj := ((A.projection_continuous i).continuousAt ((A.domain_open i).mem_nhds hz)).tendsto
  have hF : (F i) =ᶠ[𝓝 z] (fun _ => a) := ha.comp_tendsto hProj
  have hH : (H i) =ᶠ[𝓝 z] (fun _ => b) := hb.comp_tendsto hProj
  rw [hF.fderiv_eq, hH.fderiv_eq]
  have hc (r : ℝ) : fderiv ℝ (fun _ : A.Model => r) z = 0 := by simp
  simpa only [hc, ContinuousLinearMap.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, Finset.sum_const_zero] using
    (mul_nonneg (mul_nonneg hC (hf₀ (A.projection i z))) (hh₀ (A.projection i z)))

#print axioms native_gradient_bound
#print axioms native_gradient_bound_global

end Knot036.Cutoff
end
