import KnotHolonomy.ProofExecution20261113.OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
import KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsPreserveTheActualSelfDualPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (closedGraph)
open OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
open OriginalTwoCutEndsPreserveTheActualSelfDualPairing
open OriginalTwoUncutEndsGlueToTheirActualBody

namespace KnotHolonomy.ProofExecution20261113.OriginalCutClosedEndProfilesGlueToThePositiveBody

universe u

private abbrev Triple := EuclideanSpace ℝ (Fin 3)
private abbrev Six := EuclideanSpace ℝ (Fin 6)

section Orientation

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Only the first three coordinates acquire the orientation sign.
The remaining three are the purely spatial pairs. -/
private theorem coordinate_norm (s : ℝ) (hs : s ^ 2 = 1)
    (a b : Six) (hb : ∀ i : Fin 6, b i = (if i.val < 3 then s else 1) * a i) :
    ‖b‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (if i.val < 3 then s else 1) ^ 2 = 1 := by
    split
    · exact hs
    · exact one_pow _
  rw [hb i, mul_pow, hi, one_mul]

private theorem integral_sq_six (a : Lp Six 2 μ) :
    (∫ q, ‖a q‖ ^ 2 ∂μ) = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq a, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => (real_inner_self_eq_norm_sq (a q)).symm

/-- The pointwise sign formula determines both the unrestricted L² norm
and every restricted energy without changing the scalar samples. -/
private theorem orientation_energies (τ : Y → ℝ) (hτ : ∀ q, τ q ^ 2 = 1)
    (Z Zpos : Lp Six 2 μ)
    (hcoord : ∀ᵐ q ∂μ, ∀ i : Fin 6,
      Zpos q i = (if i.val < 3 then τ q else 1) * Z q i) :
    ‖Zpos‖ = ‖Z‖ ∧ (Zpos = 0 ↔ Z = 0) ∧
    ∀ R : Set Y, (∫ q in R, ‖Z q‖ ^ 2 ∂μ) = ∫ q in R, ‖Zpos q‖ ^ 2 ∂μ := by
  have hsq : ∀ᵐ q ∂μ, ‖Z q‖ ^ 2 = ‖Zpos q‖ ^ 2 := by
    filter_upwards [hcoord] with q hq
    rw [coordinate_norm (τ q) (hτ q) (Z q) (Zpos q) hq]
  have hnorm : ‖Zpos‖ = ‖Z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← integral_sq_six, ← integral_sq_six]
    exact (integral_congr_ae hsq).symm
  refine ⟨hnorm, ?_, fun R => integral_congr_ae (ae_restrict_of_ae hsq)⟩
  exact ⟨fun h => norm_eq_zero.mp (hnorm.symm.trans (norm_eq_zero.mpr h)),
    fun h => norm_eq_zero.mp (hnorm.trans (norm_eq_zero.mpr h))⟩

end Orientation

private def blocks (a b : Triple) : Six :=
  WithLp.toLp 2 ![a 0, a 1, a 2, b 0, b 1, b 2]

private theorem blocks_sub (a b a' b' : Triple) :
    blocks a b - blocks a' b' = blocks (a - a') (b - b') := by
  ext i
  fin_cases i <;> rfl

private theorem blocks_sq (a b : Triple) :
    ‖blocks a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
  change a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 =
    (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)
  ring

private def cutValue (r s : ℝ) (a b : Triple) : Six :=
  blocks (r • a - s • b) (r • a)

private theorem cut_sub (r s : ℝ) (a b a' b' : Triple) :
    cutValue r s a b - cutValue r s a' b' = cutValue r s (a - a') (b - b') := by
  unfold cutValue
  rw [blocks_sub, smul_sub, smul_sub, sub_sub_sub_comm]

private theorem scaled_sq (r C : ℝ) (hr : |r| ≤ C) (a : Triple) :
    ‖r • a‖ ^ 2 ≤ C ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr 2) (sq_nonneg _)

private theorem two_terms_sq (a b : Triple) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith only [ht, sq_nonneg (‖a‖ - ‖b‖)]

/-- The first block contributes twice each squared error, and the
second block contributes one more copy of the first squared error. -/
private theorem cut_error_bound (r s C : ℝ) (hr : |r| ≤ 1) (hs : |s| ≤ C)
    (a b a' b' : Triple) :
    ‖cutValue r s a b - cutValue r s a' b'‖ ^ 2 ≤
      3 * ‖a - a'‖ ^ 2 + (2 * C ^ 2) * ‖b - b'‖ ^ 2 := by
  rw [cut_sub, cutValue, blocks_sq]
  have ha := scaled_sq r 1 hr (a - a')
  have hb := scaled_sq s C hs (b - b')
  have ht := two_terms_sq (r • (a - a')) (s • (b - b'))
  linarith only [ha, hb, ht]

/-- A single bound applies on the entire line, since the derivative
vanishes outside the compact transition interval. -/
private theorem derivative_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hl : ∀ t ≤ (5 : ℝ) / 4, f t = 0) (hr : ∀ t ≥ (7 : ℝ) / 4, f t = 0) :
    ∃ C : ℝ, ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc ((5 : ℝ) / 4) (7 / 4)) hf.continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases h₁ : t ≤ (5 : ℝ) / 4
  · rw [hl t h₁, abs_zero]
    exact le_max_right _ _
  by_cases h₂ : (7 : ℝ) / 4 ≤ t
  · rw [hr t h₂, abs_zero]
    exact le_max_right _ _
  rw [← Real.norm_eq_abs]
  exact (hC t ⟨le_of_not_ge h₁, le_of_not_ge h₂⟩).trans (le_max_left _ _)

private theorem one_minus_bound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    |1 - r| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact sub_le_self _ hr.1

section Approximation

variable {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E]

/-- A globally approximating field supplies the core error through
equality of representatives only on the restricted measure. -/
private theorem core_error_limit
    (C : Set Y) (u v : ℕ → Y → E) (Z : Y → E)
    (hv : ∀ n, MemLp (v n) 2 μ) (hZ : MemLp Z 2 μ)
    (heq : ∀ n, ∀ᵐ q ∂(μ.restrict C), u n q = v n q)
    (ht : Tendsto (fun n => ∫ q, ‖v n q - Z q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q in C, ‖u n q - Z q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg fun q => sq_nonneg _) ?_ ht
  intro n
  calc
    (∫ q in C, ‖u n q - Z q‖ ^ 2 ∂μ) = ∫ q in C, ‖v n q - Z q‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq n] with q hq
      rw [hq]
    _ ≤ ∫ q, ‖v n q - Z q‖ ^ 2 ∂μ :=
      setIntegral_le_integral ((hv n).sub hZ).norm.integrable_sq
        (Eventually.of_forall fun q => sq_nonneg _)

private theorem upper_error_limit (C : ℝ) (x y : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => 3 * x n + (2 * C ^ 2) * y n) atTop (𝓝 0) := by
  have ht := (hx.const_mul 3).add (hy.const_mul (2 * C ^ 2))
  simpa only [mul_zero, zero_add] using ht

/-- Integrability of the actual read error comes from the global
splitting. The formula for the approximating read is needed only a.e. -/
private theorem product_error_limit
    (r s : Y → ℝ) (C : ℝ) (hr : ∀ x, |r x| ≤ 1) (hs : ∀ x, |s x| ≤ C)
    (A B : Y → Triple) (An Bn : ℕ → Y → Triple) (w : ℕ → Y → Six)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hAn : ∀ n, MemLp (An n) 2 μ) (hBn : ∀ n, MemLp (Bn n) 2 μ)
    (heq : ∀ n, ∀ᵐ x ∂μ, w n x = cutValue (r x) (s x) (An n x) (Bn n x))
    (hi : ∀ n, Integrable (fun x => ‖w n x - cutValue (r x) (s x) (A x) (B x)‖ ^ 2) μ)
    (ha : Tendsto (fun n => ∫ x, ‖An n x - A x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hb : Tendsto (fun n => ∫ x, ‖Bn n x - B x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖w n x - cutValue (r x) (s x) (A x) (B x)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) ?_
    (upper_error_limit C _ _ ha hb)
  intro n
  let a := fun x => ‖An n x - A x‖ ^ 2
  let b := fun x => ‖Bn n x - B x‖ ^ 2
  have ia : Integrable a μ := ((hAn n).sub hA).norm.integrable_sq
  have ib : Integrable b μ := ((hBn n).sub hB).norm.integrable_sq
  have ia' := ia.const_mul (3 : ℝ)
  have ib' := ib.const_mul (2 * C ^ 2)
  calc
    (∫ x, ‖w n x - cutValue (r x) (s x) (A x) (B x)‖ ^ 2 ∂μ) ≤
        ∫ x, 3 * a x + (2 * C ^ 2) * b x ∂μ := by
      apply integral_mono_ae (hi n) (ia'.add ib')
      filter_upwards [heq n] with x hx
      rw [hx]
      exact cut_error_bound _ _ _ (hr x) (hs x) (An n x) (Bn n x) (A x) (B x)
    _ = 3 * (∫ x, a x ∂μ) + (2 * C ^ 2) * (∫ x, b x ∂μ) := by
      rw [integral_add ia' ib', integral_const_mul, integral_const_mul]

end Approximation

/-- The cylinder identity holds at every point of the initial collar. -/
private theorem unchanged_initial_part {K : Representative}
    {P : Type*} {E : Type*} (side : Bool)
    (j : NativeEndCylinder K side → P) (h : P → E)
    (η old : ℝ × EndBase K side → E)
    (hchart : ∀ w, h (j w) = η (endTimeProduct K side w))
    (hlow : ∀ x, x.1 ≤ (5 : ℝ) / 4 → η x = old x) :
    ∀ w : NativeEndCylinder K side, w.2.val ≤ (5 : ℝ) / 4 →
      h (j w) = old (endTimeProduct K side w) := by
  intro w hw
  have ht : (endTimeProduct K side w).1 ≤ (5 : ℝ) / 4 := hw
  exact (hchart w).trans (hlow _ ht)

private theorem signed_bound (side : Bool) (s C : ℝ) (hs : |s| ≤ C) :
    |ASDGeometry.endTimeSign side * s| ≤ C := by
  have hsign : |ASDGeometry.endTimeSign side| = 1 := by
    cases side <;> norm_num [ASDGeometry.endTimeSign]
  rw [abs_mul, hsign, one_mul]
  exact hs

/-- Keep the two physical representatives through the fixed cutoff,
the positive body, the mixed integral splitting and the
passage from three approximation errors to the limiting pairing. -/
theorem cut_closed_end_profiles_glue_to_the_positive_body :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν → ∀ hn : (ν : ℝ) ≠ 0,
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    (∀ side, ActualUncutEndRead S side (c side)) →
    (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) →
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V := EuclideanSpace ℝ (Fin 3)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (b : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => b q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (Z : Lp V₂ 2 μ) (Zn : ℕ → Lp V₂ 2 μ) (b : ℕ → F),
    (∀ n q, ASDGeometry.hodgeAt G g q (b n q) = b n q) →
    (∀ n, ∀ᵐ q ∂μ, Zn n q = readZero (b n) q) →
    Tendsto Zn atTop (𝓝 Z) →
    ∀ (L : ∀ side, Fin 3 → Slice side) (Ln : ∀ side, ℕ → Fin 3 → Slice side),
    (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) →
    (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      Ln side n i t p = b n (endRead side (t,p))
        ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) →
    let X := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
    ∀ a β : ∀ side, ℝ → X side,
    (∀ side, MemLp (a side) 2 timeVol) →
    (∀ side, MemLp (β side) 2 timeVol) →
    (∀ side t, β side t - β side 1 = ASDGeometry.endTimeSign side •
      ∫ r in Ioc 1 t, a side r ∂timeVol) →
    let U := fun side t => (WithLp.ofLp (a side t).val).1
    let W := fun side t => (WithLp.ofLp (β side t).val).1
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      ∀ i : Fin 3, U side t p i = L side i t p) →
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      let D := (WithLp.ofLp (β side t).val).2 p
      D (1,2) - D (2,1) = L side 0 t p ∧
      D (2,0) - D (0,2) = L side 1 t p ∧
      D (0,1) - D (1,0) = L side 2 t p) →
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ Zpos : Lp V₂ 2 μ,
    (∀ᵐ q ∂μ, ∀ i : Fin 6, Zpos q i = (if i.val < 3 then τ q else 1) * Z q i) →
    (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) →
    ∃ χ χ' : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
      ∃ A B₀ : ∀ side, ℝ × EndBase K side → V,
        let six : V → V → V₂ := fun u v =>
          WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
        let d := fun t => 1 - χ t
        let old := fun side x => six (A side x) (A side x)
        let η := fun side (x : ℝ × EndBase K side) =>
          six (d x.1 • A side x - (ASDGeometry.endTimeSign side * χ' x.1) • B₀ side x)
            (d x.1 • A side x)
        let Q := fun side x => inner ℝ (η side x) (J (η side x))
        (∀ side,
          let total := ∫ q in R side, ‖Z q‖ ^ 2 ∂μ
          ActualUncutEndRead S side (c side) ∧
          StronglyMeasurable (A side) ∧ MemLp (A side) 2 (ρ side) ∧
          StronglyMeasurable (B₀ side) ∧ MemLp (B₀ side) 2 (ρ side) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            A side (t,p) = U side t p ∧ B₀ side (t,p) = W side t p) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            ∀ i : Fin 3, A side (t,p) i = L side i t p) ∧
          MemLp (old side) 2 (ρ side) ∧ MemLp (η side) 2 (ρ side) ∧
          (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
          (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
          Integrable (Q side) (ρ side) ∧
          Integrable (fun x => ‖old side x‖ ^ 2) (ρ side) ∧
          total = 2 * ∑ i : Fin 3, ‖L side i‖ ^ 2 ∧
          ((∀ᵐ q ∂(μ.restrict (R side)), Z q = 0) ↔ L side = 0) ∧
          (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total ∧
          (∫ x, Q side x ∂ρ side) = total ∧
          (∀ T ≥ (7 : ℝ) / 4,
            (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total)) ∧
        let C := nativeCore G
        let j := fun side (w : NativeEndCylinder K side) => (c side w).val
        ∃ h : P → V₂,
          MemLp h 2 μ ∧
          (∀ q ∈ C, h q = Zpos q) ∧
          (∀ e w, h (j e w) = η e (endTimeProduct K e w)) ∧
          (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
          (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = η e x) ∧
          (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
          (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
            let body := fun q => inner ℝ (Zpos q) (J (a q))
            let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (η e x) (J (a (endRead e x)))
            Integrable body (μ.restrict C) ∧
            (∀ e, Integrable (tail e) (ρ e)) ∧
            (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
              (∫ q in C, body q ∂μ) +
                ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
          (∀ e (w : NativeEndCylinder K e), w.2.val ≤ (5 : ℝ) / 4 →
            h (j e w) = old e (endTimeProduct K e w)) ∧
          (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
          (∀ e, (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
            ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) ∧
          Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
          (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z‖ ^ 2 ∧
          ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z = 0) ∧
          (∀ u : P → V₂, MemLp u 2 μ →
            let d := fun q => ‖u q - h q‖ ^ 2
            let dC := fun q => ‖u q - Zpos q‖ ^ 2
            let dR := fun e (x : ℝ × EndBase K e) => ‖u (endRead e x) - η e x‖ ^ 2
            Integrable d μ ∧ Integrable dC (μ.restrict C) ∧
            (∀ e, Integrable (dR e) (ρ e)) ∧
            (∫ q, d q ∂μ) = (∫ q in C, dC q ∂μ) +
              ((∫ x, dR false x ∂ρ false) + (∫ x, dR true x ∂ρ true))) ∧
          (∀ u : ℕ → P → V₂, (∀ n, MemLp (u n) 2 μ) →
            Tendsto (fun n => ∫ q in C, ‖u n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) →
            (∀ e, Tendsto (fun n => ∫ x, ‖u n (endRead e x) - η e x‖ ^ 2 ∂ρ e)
              atTop (𝓝 0)) →
            Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
              atTop (𝓝 (‖Z‖ ^ 2))) ∧
          (∀ (u v : ℕ → P → V₂)
              (An Bn : ∀ side, ℕ → ℝ × EndBase K side → V),
            (∀ n, MemLp (u n) 2 μ) → (∀ n, MemLp (v n) 2 μ) →
            (∀ side n, MemLp (An side n) 2 (ρ side)) →
            (∀ side n, MemLp (Bn side n) 2 (ρ side)) →
            (∀ n, ∀ᵐ q ∂(μ.restrict C), u n q = v n q) →
            (∀ side n, ∀ᵐ x ∂ρ side,
              u n (endRead side x) =
                six (d x.1 • An side n x -
                  (ASDGeometry.endTimeSign side * χ' x.1) • Bn side n x)
                  (d x.1 • An side n x)) →
            Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) →
            (∀ side, Tendsto (fun n => ∫ x, ‖An side n x - A side x‖ ^ 2 ∂ρ side)
              atTop (𝓝 0)) →
            (∀ side, Tendsto (fun n => ∫ x, ‖Bn side n x - B₀ side x‖ ^ 2 ∂ρ side)
              atTop (𝓝 0)) →
            Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
              atTop (𝓝 (‖Z‖ ^ 2))) := by
  classical
  intro K disk ν omega S hG hν hn G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ timeVol spaceVol ρ Slice R c frame z endRead hc hPres hFrame V₂ V perm J F e readZero Z Zn b hSelf hZn hZ L Ln hL hLn X a β ha hβ hstep U W hU hD τ Zpos hcoords hZself

  -- The raw metric frame has variable orientation. Its scalar samples
  -- describe the two ends, while only Zpos is fixed by the permutation.
  have hτ (q : P) : τ q ^ 2 = 1 := by
    change (if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1) ^ 2 = 1
    split <;> norm_num
  obtain ⟨hnorm, hiff, hrestricted⟩ :=
    orientation_energies (μ := μ) τ hτ Z Zpos hcoords

  -- Fix the pair of representatives once. The energy supplied to the
  -- gluing theorem concerns exactly the displayed η.
  obtain ⟨χ, χ', hχ, hd, hcont, hrange, hlo, hhi, A, B₀, hsides⟩ :=
    both_closed_end_profiles_preserve_their_actual_square_integrals
      S hG hν hn c frame hc hPres hFrame Z Zn b hSelf hZn hZ
      L Ln hL hLn a β ha hβ hstep hU hD
  refine ⟨χ, χ', hχ, hd, hcont, hrange, hlo, hhi, A, B₀, ?_⟩
  intro six d old η Q
  refine ⟨hsides, ?_⟩
  intro C j

  have hlocal (side : Bool) :
      MemLp (η side) 2 (ρ side) ∧
      (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
      (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
      (∫ x, Q side x ∂ρ side) = ∫ q in R side, ‖Z q‖ ^ 2 ∂μ := by
    obtain ⟨_, _, _, _, _, _, _, _, hη, hl, hr, _, _, _, _, _, hpair, _⟩ :=
      hsides side
    exact ⟨hη, hl, hr, hpair⟩
  have hmem (side : Bool) : MemLp (η side) 2 (ρ side) := (hlocal side).1
  have hfar (side : Bool) (x : ℝ × EndBase K side)
      (hx : (7 : ℝ) / 4 ≤ x.1) : η side x = 0 :=
    (hlocal side).2.2.1 x hx
  have henergy (side : Bool) :
      (∫ x, inner ℝ (η side x) (J (η side x)) ∂ρ side) =
        ∫ q in R side, ‖Z q‖ ^ 2 ∂μ :=
    (hlocal side).2.2.2
  have hpositive (side : Bool) :
      (∫ x, inner ℝ (η side x) (J (η side x)) ∂ρ side) =
        ∫ q in R side, ‖Zpos q‖ ^ 2 ∂μ :=
    (henergy side).trans (hrestricted (R side))

  -- Use the caller's c. The chart values in the error terms must be
  -- evaluated through those same end reads.
  obtain ⟨_, _, _, hglue⟩ :=
    two_cut_ends_preserve_the_actual_self_dual_pairing S hG
  obtain ⟨h, hh, hbody, hchart, hmp, hread, hmixed, hsplit,
      hvanish, hregions, hint, htotal, hzero, herror, hlimit⟩ :=
    hglue c hc Zpos hZself η hmem hfar hpositive

  -- Use the raw scalar norm in the conclusions without changing any
  -- of the body representatives or the error terms involving Zpos.
  rw [hnorm] at htotal hlimit

  have hinitial (side : Bool) :
      ∀ w : NativeEndCylinder K side, w.2.val ≤ (5 : ℝ) / 4 →
        h (j side w) = old side (endTimeProduct K side w) :=
    unchanged_initial_part (K := K) side (j side) h (η side) (old side)
      (hchart side) (hlocal side).2.1
  have hnative (side : Bool) :
      (∫ q in R side, inner ℝ (h q) (J (h q)) ∂μ) =
        ∫ q in R side, ‖Z q‖ ^ 2 ∂μ :=
    (hregions side).2.trans (henergy side)
  refine ⟨h, hh, hbody, hchart, hmp, hread, hmixed, hsplit, hinitial,
    hvanish, hnative, hint, htotal, hzero.trans hiff, herror, hlimit, ?_⟩

  -- Supply the three error limits directly from the positive field and
  -- the two triples on each end. There is no choice of new representatives.
  intro u v An Bn hu hv hAn hBn huC huR hvZ hAnA hBnB
  have hcore := core_error_limit (μ := μ) C u v (fun q => Zpos q)
    hv (Lp.memLp Zpos) huC hvZ
  obtain ⟨D, hbound⟩ := derivative_bound χ' hcont
    (fun t ht => (hlo t ht).2) (fun t ht => (hhi t ht).2)
  apply hlimit u hu hcore
  intro side
  have hA : MemLp (A side) 2 (ρ side) := (hsides side).2.2.1
  have hB : MemLp (B₀ side) 2 (ρ side) := (hsides side).2.2.2.2.1
  have hi (n : ℕ) :
      Integrable (fun x => ‖u n (endRead side x) - η side x‖ ^ 2) (ρ side) :=
    (herror (u n) (hu n)).2.2.1 side
  exact product_error_limit (μ := ρ side) (fun x => d x.1)
    (fun x => ASDGeometry.endTimeSign side * χ' x.1) D
    (fun x => one_minus_bound _ (hrange x.1))
    (fun x => signed_bound side _ _ (hbound x.1))
    (A side) (B₀ side) (An side) (Bn side) (fun n x => u n (endRead side x))
    hA hB (hAn side) (hBn side) (huR side) hi (hAnA side) (hBnB side)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν → ∀ hn : (ν : ℝ) ≠ 0,
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
    let spaceVol := endBaseVolume K ν
    let ρ := fun side => timeVol.prod (spaceVol side)
    let Slice := fun side => Lp (Lp ℝ 2 (spaceVol side)) 2 timeVol
    let R := nativeEndRegion G
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    (∀ side, ActualUncutEndRead S side (c side)) →
    (∀ side, MeasurePreserving (endRead side) (ρ side) (μ.restrict (R side))) →
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V := EuclideanSpace ℝ (Fin 3)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (b : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => b q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (Z : Lp V₂ 2 μ) (Zn : ℕ → Lp V₂ 2 μ) (b : ℕ → F),
    (∀ n q, ASDGeometry.hodgeAt G g q (b n q) = b n q) →
    (∀ n, ∀ᵐ q ∂μ, Zn n q = readZero (b n) q) →
    Tendsto Zn atTop (𝓝 Z) →
    ∀ (L : ∀ side, Fin 3 → Slice side) (Ln : ∀ side, ℕ → Fin 3 → Slice side),
    (∀ side i, Tendsto (fun n => Ln side n i) atTop (𝓝 (L side i))) →
    (∀ side n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      Ln side n i t p = b n (endRead side (t,p))
        ![frame side (z side (t,p)) 0,frame side (z side (t,p)) i.succ]) →
    let X := fun side => ↥(closedGraph (ASDGeometry.endKnot (K := K) side) ν hn)
    ∀ a β : ∀ side, ℝ → X side,
    (∀ side, MemLp (a side) 2 timeVol) →
    (∀ side, MemLp (β side) 2 timeVol) →
    (∀ side t, β side t - β side 1 = ASDGeometry.endTimeSign side •
      ∫ r in Ioc 1 t, a side r ∂timeVol) →
    let U := fun side t => (WithLp.ofLp (a side t).val).1
    let W := fun side t => (WithLp.ofLp (β side t).val).1
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      ∀ i : Fin 3, U side t p i = L side i t p) →
    (∀ side, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
      let D := (WithLp.ofLp (β side t).val).2 p
      D (1,2) - D (2,1) = L side 0 t p ∧
      D (2,0) - D (0,2) = L side 1 t p ∧
      D (0,1) - D (1,0) = L side 2 t p) →
    let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1
    ∀ Zpos : Lp V₂ 2 μ,
    (∀ᵐ q ∂μ, ∀ i : Fin 6, Zpos q i = (if i.val < 3 then τ q else 1) * Z q i) →
    (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) →
    ∃ χ χ' : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧ Continuous χ' ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) ∧
      (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) ∧
      ∃ A B₀ : ∀ side, ℝ × EndBase K side → V,
        let six : V → V → V₂ := fun u v =>
          WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
        let d := fun t => 1 - χ t
        let old := fun side x => six (A side x) (A side x)
        let η := fun side (x : ℝ × EndBase K side) =>
          six (d x.1 • A side x - (ASDGeometry.endTimeSign side * χ' x.1) • B₀ side x)
            (d x.1 • A side x)
        let Q := fun side x => inner ℝ (η side x) (J (η side x))
        (∀ side,
          let total := ∫ q in R side, ‖Z q‖ ^ 2 ∂μ
          ActualUncutEndRead S side (c side) ∧
          StronglyMeasurable (A side) ∧ MemLp (A side) 2 (ρ side) ∧
          StronglyMeasurable (B₀ side) ∧ MemLp (B₀ side) 2 (ρ side) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            A side (t,p) = U side t p ∧ B₀ side (t,p) = W side t p) ∧
          (∀ᵐ t ∂timeVol, ∀ᵐ p ∂(spaceVol side),
            ∀ i : Fin 3, A side (t,p) i = L side i t p) ∧
          MemLp (old side) 2 (ρ side) ∧ MemLp (η side) 2 (ρ side) ∧
          (∀ x, x.1 ≤ (5 : ℝ) / 4 → η side x = old side x) ∧
          (∀ x, (7 : ℝ) / 4 ≤ x.1 → η side x = 0) ∧
          Integrable (Q side) (ρ side) ∧
          Integrable (fun x => ‖old side x‖ ^ 2) (ρ side) ∧
          total = 2 * ∑ i : Fin 3, ‖L side i‖ ^ 2 ∧
          ((∀ᵐ q ∂(μ.restrict (R side)), Z q = 0) ↔ L side = 0) ∧
          (∫ x, ‖old side x‖ ^ 2 ∂ρ side) = total ∧
          (∫ x, Q side x ∂ρ side) = total ∧
          (∀ T ≥ (7 : ℝ) / 4,
            (∫ x, Q side x ∂((timeVol.restrict (Ioc 1 T)).prod (spaceVol side))) = total)) ∧
        let C := nativeCore G
        let j := fun side (w : NativeEndCylinder K side) => (c side w).val
        ∃ h : P → V₂,
          MemLp h 2 μ ∧
          (∀ q ∈ C, h q = Zpos q) ∧
          (∀ e w, h (j e w) = η e (endTimeProduct K e w)) ∧
          (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
          (∀ e, ∀ᵐ x ∂ρ e, h (endRead e x) = η e x) ∧
          (∀ a : P → V₂, MemLp a 2 μ → Integrable (fun q => inner ℝ (h q) (J (a q))) μ) ∧
          (∀ a : P → V₂, Integrable (fun q => inner ℝ (h q) (J (a q))) μ →
            let body := fun q => inner ℝ (Zpos q) (J (a q))
            let tail := fun e (x : ℝ × EndBase K e) => inner ℝ (η e x) (J (a (endRead e x)))
            Integrable body (μ.restrict C) ∧
            (∀ e, Integrable (tail e) (ρ e)) ∧
            (∫ q, inner ℝ (h q) (J (a q)) ∂μ) =
              (∫ q in C, body q ∂μ) +
                ((∫ x, tail false x ∂ρ false) + (∫ x, tail true x ∂ρ true))) ∧
          (∀ e (w : NativeEndCylinder K e), w.2.val ≤ (5 : ℝ) / 4 →
            h (j e w) = old e (endTimeProduct K e w)) ∧
          (∀ e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val → h (j e w) = 0) ∧
          (∀ e, (∫ q in R e, inner ℝ (h q) (J (h q)) ∂μ) =
            ∫ q in R e, ‖Z q‖ ^ 2 ∂μ) ∧
          Integrable (fun q => inner ℝ (h q) (J (h q))) μ ∧
          (∫ q, inner ℝ (h q) (J (h q)) ∂μ) = ‖Z‖ ^ 2 ∧
          ((∫ q, inner ℝ (h q) (J (h q)) ∂μ) = 0 ↔ Z = 0) ∧
          (∀ u : P → V₂, MemLp u 2 μ →
            let d := fun q => ‖u q - h q‖ ^ 2
            let dC := fun q => ‖u q - Zpos q‖ ^ 2
            let dR := fun e (x : ℝ × EndBase K e) => ‖u (endRead e x) - η e x‖ ^ 2
            Integrable d μ ∧ Integrable dC (μ.restrict C) ∧
            (∀ e, Integrable (dR e) (ρ e)) ∧
            (∫ q, d q ∂μ) = (∫ q in C, dC q ∂μ) +
              ((∫ x, dR false x ∂ρ false) + (∫ x, dR true x ∂ρ true))) ∧
          (∀ u : ℕ → P → V₂, (∀ n, MemLp (u n) 2 μ) →
            Tendsto (fun n => ∫ q in C, ‖u n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) →
            (∀ e, Tendsto (fun n => ∫ x, ‖u n (endRead e x) - η e x‖ ^ 2 ∂ρ e)
              atTop (𝓝 0)) →
            Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
              atTop (𝓝 (‖Z‖ ^ 2))) ∧
          (∀ (u v : ℕ → P → V₂)
              (An Bn : ∀ side, ℕ → ℝ × EndBase K side → V),
            (∀ n, MemLp (u n) 2 μ) → (∀ n, MemLp (v n) 2 μ) →
            (∀ side n, MemLp (An side n) 2 (ρ side)) →
            (∀ side n, MemLp (Bn side n) 2 (ρ side)) →
            (∀ n, ∀ᵐ q ∂(μ.restrict C), u n q = v n q) →
            (∀ side n, ∀ᵐ x ∂ρ side,
              u n (endRead side x) =
                six (d x.1 • An side n x -
                  (ASDGeometry.endTimeSign side * χ' x.1) • Bn side n x)
                  (d x.1 • An side n x)) →
            Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) →
            (∀ side, Tendsto (fun n => ∫ x, ‖An side n x - A side x‖ ^ 2 ∂ρ side)
              atTop (𝓝 0)) →
            (∀ side, Tendsto (fun n => ∫ x, ‖Bn side n x - B₀ side x‖ ^ 2 ∂ρ side)
              atTop (𝓝 0)) →
            Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
            Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
              atTop (𝓝 (‖Z‖ ^ 2))) := cut_closed_end_profiles_glue_to_the_positive_body.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCutClosedEndProfilesGlueToThePositiveBody
