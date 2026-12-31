import KnotHolonomy.ProofExecution20261113.S4NativeSpectralHeatOfLiteralRadialFamily
import KnotHolonomy.ProofExecution20261113.S4IdentityHeatIndexGluing
import Mathlib.LinearAlgebra.Trace

noncomputable section
open Filter Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators InnerProductSpace Matrix _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.S4SameAmbientHeatTraceExpansionAndRemainder

private def b726Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B726:{stage}:NOT_PASS {stamp}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_86f8089503a1_B726_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b726Boundary "BEGIN"

private abbrev Ambient (d : ℕ) := EuclideanSpace ℂ (Fin d)
private abbrev AmbientMap (d : ℕ) := Ambient d →L[ℂ] Ambient d

private theorem trace_norm_le (d : ℕ) (L : AmbientMap d) :
    ‖LinearMap.trace ℂ (Ambient d) L.toLinearMap‖ ≤ (d : ℝ) * ‖L‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  calc
    ‖∑ i : Fin d, b.toBasis.repr (L (b i)) i‖ ≤
        ∑ i : Fin d, ‖b.toBasis.repr (L (b i)) i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖L‖ := by
      apply Finset.sum_le_sum
      intro i _
      change ‖b.repr (L (b i)) i‖ ≤ ‖L‖
      rw [b.repr_apply_apply]
      apply (norm_inner_le_norm _ _).trans
      simpa only [b.norm_eq_one, one_mul, mul_one] using L.le_opNorm (b i)
    _ = _ := by simp

private def traceLeft {d : ℕ} (G : AmbientMap d) : AmbientMap d →ₗ[ℂ] ℂ where
  toFun L := LinearMap.trace ℂ (Ambient d) (G.comp L).toLinearMap
  map_add' L H := by rw [ContinuousLinearMap.comp_add]; exact map_add _ _ _
  map_smul' c L := by
    rw [ContinuousLinearMap.comp_smul]
    exact map_smul _ _ _

@[simp] private theorem traceLeft_real_smul {d : ℕ} (G L : AmbientMap d) (a : ℝ) :
    traceLeft G (a • L) = (a : ℂ) * traceLeft G L := by
  rw [LinearMap.map_smul_of_tower, Complex.real_smul]

private theorem traceLeft_norm_le {d : ℕ} (G L : AmbientMap d) :
    ‖traceLeft G L‖ ≤ (d : ℝ) * ‖G‖ * ‖L‖ := by
  change ‖LinearMap.trace ℂ (Ambient d) (G.comp L).toLinearMap‖ ≤ _
  exact (trace_norm_le d (G.comp L)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.opNorm_comp_le L) (Nat.cast_nonneg d))

run_cmd b726Boundary "AMBIENT_TRACE_BOUND"

theorem same_ambient_identity_trace_has_its_integrated_curvature_limit :
let S4 := S4StereographicMetric.S4;
let _E5 := EuclideanSpace ℝ (Fin 5);
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
∀ (n k : ℕ),
  let V := EuclideanSpace ℂ (Fin (n+n));
  let M := V →L[ℂ] V;
  let tr := fun L : M => LinearMap.trace ℂ V L.toLinearMap;
  ∀ (Γ : M) (Heat : ℝ → S4 × S4 → M)
    (ρ : Fin k → S4 → ℝ) (Uloc : Fin k → ℕ → S4 × S4 → M),
  (∀ p : S4, ∑ i : Fin k, ρ i p = 1) →
  let α := fun (j : ℕ) (p : S4) => ∑ i : Fin k, ρ i p • Uloc i j (p,p);
  let rem := fun (t : ℝ) (p : S4) =>
    (4 * Real.pi * t) ^ 2 • Heat t (p,p) - (α 0 p + t • α 1 p + t^2 • α 2 p);
  ∀ (B : ℝ), 0 ≤ B →
  (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → ∀ p : S4,
    Heat t (p,p) = ((4 * Real.pi * t) ^ 2)⁻¹ •
      (α 0 p + t • α 1 p + t^2 • α 2 p + rem t p) ∧ ‖rem t p‖ ≤ B * t^3) →
  ∀ (density : S4 → ℂ),
    (∀ (i : Fin k) (p : S4), ρ i p ≠ 0 →
      tr (Γ.comp (Uloc i 0 (p,p))) = 0 ∧ tr (Γ.comp (Uloc i 1 (p,p))) = 0 ∧
      tr (Γ.comp (Uloc i 2 (p,p))) / ((4 * (Real.pi : ℂ)) ^ 2) = density p) →
    Integrable density μ →
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      Integrable (fun p : S4 => tr (Γ.comp (Heat t (p,p)))) μ) →
    let C := ((n+n : ℕ) : ℝ) * ‖Γ‖ * B / (4 * Real.pi)^2;
    (∀ p : S4, tr (Γ.comp (α 0 p)) = 0 ∧ tr (Γ.comp (α 1 p)) = 0 ∧
      tr (Γ.comp (α 2 p)) / ((4 * (Real.pi : ℂ)) ^ 2) = density p) ∧
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → ∀ p : S4,
      ‖tr (Γ.comp (Heat t (p,p))) - density p‖ ≤ C * t) ∧
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ‖(∫ p : S4, tr (Γ.comp (Heat t (p,p))) ∂μ) - ∫ p : S4, density p ∂μ‖ ≤
        (μ Set.univ).toReal * (C * t)) ∧
    Tendsto (fun t : ℝ => ∫ p : S4, tr (Γ.comp (Heat t (p,p))) ∂μ)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ p : S4, density p ∂μ))
:= by
  intro S4 E5 μ n k V M tr Γ Heat ρ Uloc hPartition α rem B hB hHeat density hLocal hDensity
    hIntegrable C
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let F := traceLeft Γ
  have hFSmul (a : ℝ) (L : M) : F (a • L) = (a : ℂ) * F L :=
    traceLeft_real_smul Γ L a
  have hCoefficients (p : S4) :
      F (α 0 p) = 0 ∧ F (α 1 p) = 0 ∧
        F (α 2 p) / ((4 * (Real.pi : ℂ)) ^ 2) = density p := by
    have hSum (j : ℕ) : F (α j p) = ∑ i : Fin k, (ρ i p : ℂ) * F (Uloc i j (p,p)) := by
      change F (∑ i : Fin k, ρ i p • Uloc i j (p,p)) = _
      simp only [map_sum, hFSmul]
    have hZero : ∀ j : ℕ, (j = 0 ∨ j = 1) → F (α j p) = 0 := by
      intro j hj
      rw [hSum, Finset.sum_eq_zero]
      intro i _
      by_cases hi : ρ i p = 0
      · simp [hi]
      · obtain ⟨h₀, h₁, _⟩ := hLocal i p hi
        rcases hj with rfl | rfl
        · change F (Uloc i 0 (p,p)) = 0 at h₀
          rw [h₀, mul_zero]
        · change F (Uloc i 1 (p,p)) = 0 at h₁
          rw [h₁, mul_zero]
    refine ⟨hZero 0 (Or.inl rfl), hZero 1 (Or.inr rfl), ?_⟩
    rw [hSum, Finset.sum_div]
    calc
      (∑ i : Fin k, (ρ i p : ℂ) * F (Uloc i 2 (p,p)) / ((4 * (Real.pi : ℂ)) ^ 2)) =
          ∑ i : Fin k, (ρ i p : ℂ) * density p := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i p = 0
        · simp [hi]
        · have h₂ := (hLocal i p hi).2.2
          change F (Uloc i 2 (p,p)) / ((4 * (Real.pi : ℂ)) ^ 2) = density p at h₂
          rw [mul_div_assoc, h₂]
      _ = density p := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hPartition p, Complex.ofReal_one, one_mul]
  have hPoint (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (p : S4) :
      ‖F (Heat t (p,p)) - density p‖ ≤ C * t := by
    obtain ⟨hExpansion, hRem⟩ := hHeat t ht p
    obtain ⟨h₀, h₁, h₂⟩ := hCoefficients p
    let a : ℝ := ((4 * Real.pi * t)^2)⁻¹
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hScale : a * t^2 = ((4 * Real.pi)^2)⁻¹ := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, ne_of_gt ht.1]
    have hScaleC : (a : ℂ) * (t^2 : ℝ) = (((4 * (Real.pi : ℂ)) ^ 2)⁻¹) := by
      exact_mod_cast hScale
    have hScalar : F (Heat t (p,p)) - density p = (a : ℂ) * F (rem t p) := by
      change Heat t (p,p) = a • _ at hExpansion
      rw [hExpansion]
      simp only [hFSmul, map_add, h₀, h₁, mul_zero, add_zero, zero_add]
      rw [mul_add, ← mul_assoc, hScaleC]
      have hDensityValue : ((4 * (Real.pi : ℂ))^2)⁻¹ * F (α 2 p) = density p := by
        rwa [mul_comm, ← div_eq_mul_inv]
      rw [hDensityValue, add_sub_cancel_left]
    rw [hScalar, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    calc
      a * ‖F (rem t p)‖ ≤ a * (((n+n : ℕ) : ℝ) * ‖Γ‖ * ‖rem t p‖) :=
        mul_le_mul_of_nonneg_left (traceLeft_norm_le Γ (rem t p)) ha
      _ ≤ a * (((n+n : ℕ) : ℝ) * ‖Γ‖ * (B * t^3)) := by
        gcongr
      _ = C * t := by
        change _ = (((n+n : ℕ) : ℝ) * ‖Γ‖ * B / (4 * Real.pi)^2) * t
        rw [div_eq_mul_inv, ← hScale]
        ring
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLimit := S4IdentityHeatIndexGluing.round_identity_integral_right_limit
    (fun (t : ℝ) (p : S4) => F (Heat t (p,p))) density C 1 hC zero_lt_one hDensity
    (fun t ht ht₁ => hIntegrable t ⟨ht, ht₁.le⟩)
    (fun t p ht ht₁ => hPoint t ⟨ht, ht₁.le⟩ p)
  refine ⟨hCoefficients, hPoint, ?_, hLimit.2⟩
  intro t ht
  by_cases ht₁ : t < 1
  · exact hLimit.1 t ht.1 ht₁
  have hFInt : Integrable (fun p : S4 => F (Heat t (p,p))) μ := hIntegrable t ht
  change ‖(∫ p : S4, F (Heat t (p,p)) ∂μ) - ∫ p : S4, density p ∂μ‖ ≤ _
  rw [← integral_sub hFInt hDensity]
  simpa only [Measure.real, mul_comm] using
    (norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall (hPoint t ht)))

run_cmd b726Boundary "IDENTITY_INTEGRATED_RIGHT_LIMIT"

theorem same_ambient_twisted_trace_has_its_gaussian_sum_and_small_remainder :
let S4 := S4StereographicMetric.S4;
let E5 := EuclideanSpace ℝ (Fin 5);
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
∀ (n k : ℕ),
  let V := EuclideanSpace ℂ (Fin (n+n));
  let M := V →L[ℂ] V;
  let tr := fun L : M => LinearMap.trace ℂ V L.toLinearMap;
  ∀ (Γ : M) (Heat : ℝ → S4 × S4 → M)
    (ρ : Fin k → S4 → ℝ) (Uloc : Fin k → ℕ → S4 × S4 → M),
  ∀ (ν r m : ℕ) (Tpow : ℕ → S4 → M) (B : ℝ), 0 ≤ B →
  let θ := 2 * Real.pi / (ν : ℝ);
  let x := fun y : S4 => ((RoundS4CyclicGeometry.sphereRotate (-θ))^[r]) y;
  let angle := fun y : S4 => InnerProductGeometry.angle (y : E5) (x y : E5);
  let gauss := fun (t : ℝ) (y : S4) =>
    ((4 * Real.pi * t)^2)⁻¹ * Real.exp (-(angle y)^2 / (4*t));
  let K := fun (t : ℝ) (y : S4) => ∑ i : Fin k, ρ i y •
    (gauss t y • ∑ j ∈ Finset.range (m+2+1), t^j • Uloc i j (x y,y));
  (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → ∀ y : S4,
    ‖Heat t (x y,y) - K t y‖ ≤ B * t^(m+1)) →
  Continuous (Tpow r) →
  (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
    Integrable (fun y : S4 => tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y))))) μ) →
  let amp := fun (j : ℕ) (y : S4) => ∑ i : Fin k, (ρ i y : ℂ) *
    tr (Γ.comp ((Tpow r y).comp (Uloc i j (x y,y))));
  let w := fun (t : ℝ) (y : S4) => (Real.exp (-(angle y)^2 / (4*t)) : ℂ);
  (∀ j (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → Integrable (fun y => w t y * amp j y) μ) →
  let rem := fun (t : ℝ) =>
    ∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y) - K t y))) ∂μ;
  let M₀ := ((n+n : ℕ) : ℝ) * ‖Γ‖;
  ∃ Ct : ℝ, 0 ≤ Ct ∧ (∀ y : S4, ‖Tpow r y‖ ≤ Ct) ∧
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y)))) ∂μ) =
        rem t + ∑ j ∈ Finset.range (m+2+1),
          ((t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2)) *
            ∫ y : S4, w t y * amp j y ∂μ) ∧
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ‖rem t‖ ≤ (μ Set.univ).toReal * (M₀ * Ct * B) * t^(m+1)) ∧
    Tendsto rem (𝓝[Set.Ioi 0] 0) (𝓝 0)
:= by
  intro S4 E5 μ n k V M tr Γ Heat ρ Uloc ν r m Tpow B hB θ x angle gauss K hHeat hContinuous
    hIntegrable amp w hWeighted rem M₀
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let F (y : S4) := traceLeft (Γ.comp (Tpow r y))
  have hFSmul (y : S4) (a : ℝ) (L : M) : F y (a • L) = (a : ℂ) * F y L :=
    traceLeft_real_smul (Γ.comp (Tpow r y)) L a
  have hF (y : S4) (L : M) : F y L = tr (Γ.comp ((Tpow r y).comp L)) := by
    change LinearMap.trace ℂ V ((Γ.comp (Tpow r y)).comp L).toLinearMap = _
    rw [ContinuousLinearMap.comp_assoc]
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hContinuous.continuousOn
  let Ct := max D 0
  have hCt : 0 ≤ Ct := le_max_right D 0
  have hT (y : S4) : ‖Tpow r y‖ ≤ Ct := (hD y (Set.mem_univ y)).trans (le_max_left D 0)
  let c (j : ℕ) (t : ℝ) :=
    (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2)
  have hGauss (t : ℝ) (y : S4) :
      (gauss t y : ℂ) = (((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2)⁻¹) * w t y := by
    simp only [gauss, w, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, mul_pow]
  have hSum (t : ℝ) (y : S4) :
      F y (K t y) = ∑ j ∈ Finset.range (m+2+1), c j t * (w t y * amp j y) := by
    change F y (∑ i : Fin k, ρ i y •
      (gauss t y • ∑ j ∈ Finset.range (m+2+1), t^j • Uloc i j (x y,y))) = _
    simp only [map_sum, hFSmul, Complex.ofReal_pow]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [amp, c, div_eq_mul_inv, Finset.mul_sum, hGauss, ← hF]
    apply Finset.sum_congr rfl
    intro i _
    change _ = (t : ℂ)^j * _ * (w t y * ((ρ i y : ℂ) *
      traceLeft (Γ.comp (Tpow r y)) (Uloc i j (x y,y))))
    ring
  have hTermInt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (j : ℕ) :
      Integrable (fun y => c j t * (w t y * amp j y)) μ :=
    (hWeighted j t ht).const_mul _
  have hApproxInt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      Integrable (fun y => F y (K t y)) μ := by
    simp_rw [hSum t]
    exact integrable_finsetSum _ (fun j _ => hTermInt t ht j)
  have hHeatInt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      Integrable (fun y => F y (Heat t (x y,y))) μ := by
    simpa only [hF] using hIntegrable t ht
  have hExpand (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y)))) ∂μ) =
        rem t + ∑ j ∈ Finset.range (m+2+1), c j t * (∫ y : S4, w t y * amp j y ∂μ) := by
    simp only [rem, ← hF, map_sub]
    rw [integral_sub (hHeatInt t ht) (hApproxInt t ht)]
    simp_rw [hSum t]
    rw [integral_finsetSum _ (fun j _ => hTermInt t ht j)]
    simp_rw [integral_const_mul]
    exact (sub_add_cancel _ _).symm
  have hPoint (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (y : S4) :
      ‖F y (Heat t (x y,y) - K t y)‖ ≤ (M₀ * Ct * B) * t^(m+1) := by
    let diff := Heat t (x y,y) - K t y
    have hComp : ‖Γ.comp (Tpow r y)‖ ≤ ‖Γ‖ * Ct :=
      (Γ.opNorm_comp_le (Tpow r y)).trans (mul_le_mul_of_nonneg_left (hT y) (norm_nonneg Γ))
    have hDiff := hHeat t ht y
    calc
      ‖F y diff‖ ≤ ((n+n : ℕ) : ℝ) * ‖Γ.comp (Tpow r y)‖ * ‖diff‖ :=
        traceLeft_norm_le _ _
      _ ≤ ((n+n : ℕ) : ℝ) * (‖Γ‖ * Ct) * (B * t^(m+1)) := by
        gcongr
      _ = _ := by dsimp [M₀]; ring
  have hBound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ‖rem t‖ ≤ (μ Set.univ).toReal * (M₀ * Ct * B) * t^(m+1) := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall (hPoint t ht))
    change ‖∫ y : S4, F y (Heat t (x y,y) - K t y) ∂μ‖ ≤ _
    refine h.trans_eq ?_
    rw [Measure.real]
    ring
  refine ⟨Ct, hCt, hT, hExpand, hBound, ?_⟩
  have hPos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  have hLt : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hUpper : Continuous (fun t : ℝ => (μ Set.univ).toReal * (M₀ * Ct * B) * t^(m+1)) :=
    continuous_const.mul (continuous_id.pow _)
  have hUpper0 : Tendsto (fun t : ℝ => (μ Set.univ).toReal * (M₀ * Ct * B) * t^(m+1))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [zero_pow (Nat.succ_ne_zero m), mul_zero] using
      (hUpper.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper0
  · exact Filter.Eventually.of_forall fun t => norm_nonneg _
  · filter_upwards [hPos, hLt] with t htp ht₁
    exact hBound t ⟨htp, ht₁.le⟩

run_cmd b726Boundary "TWISTED_INTEGRATED_GAUSSIAN_SUM"

run_cmd b726Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameAmbientHeatTraceExpansionAndRemainder
