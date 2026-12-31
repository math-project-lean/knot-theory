import KnotHolonomy.ProofExecution20261113.S4NativeRadialGaussianEikonal
import KnotHolonomy.ProofExecution20261113.S4NativeHeatPhaseGradientAndDivergence
import KnotHolonomy.ProofExecution20261113.NativeCovariantRadialHeatTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open MeasureTheory Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology ContDiff InnerProductSpace Interval BigOperators

namespace KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianHeatCoefficientRecurrence

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B651:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if (cwd.parent.bind (fun p => p.fileName)) == some "jobs" then
    IO.FS.withFile ".lake/build/log_42c50c83e4bd_B651_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B651" then
    IO.FS.withFile "B651_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "BEGIN"

private abbrev Pair := E4 × E4
private abbrev Operators (n : ℕ) :=
  EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)

private def moment {n : ℕ} (R F : Pair → Operators n) (j : ℕ) (z : Pair) : Operators n :=
  R z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
    ((R (s • z.1, z.2)).adjoint * F (s • z.1, z.2)))

private def euler {n : ℕ} (radial : Pair → Operators n) (δ : Pair → ℝ)
    (f : Pair → Operators n) (z : Pair) : Operators n :=
  fderiv ℝ f z (z.1, (0 : E4)) + radial z * f z + δ z • f z

private theorem scale_euler {n : ℕ} {a : E4 → ℝ} {Q : Pair → Operators n}
    (radial : Pair → Operators n) (δ : Pair → ℝ) (z : Pair) (k : ℝ)
    (ha : DifferentiableAt ℝ a z.1) (hQ : DifferentiableAt ℝ Q z)
    (hδ : fderiv ℝ a z.1 z.1 + δ z * a z.1 = 0) :
    euler radial δ (fun w : Pair => a w.1 • Q w) z + k • (a z.1 • Q z) =
      a z.1 • (fderiv ℝ Q z (z.1, (0 : E4)) + radial z * Q z + k • Q z) := by
  have haZ : HasFDerivAt (fun w : Pair => a w.1)
      ((fderiv ℝ a z.1).comp (ContinuousLinearMap.fst ℝ E4 E4)) z :=
    ha.hasFDerivAt.comp z hasFDerivAt_fst
  have hdiff :
      fderiv ℝ (fun w : Pair => a w.1 • Q w) z (z.1, (0 : E4)) =
        a z.1 • fderiv ℝ Q z (z.1, (0 : E4)) + fderiv ℝ a z.1 z.1 • Q z := by
    have hProd : HasFDerivAt (fun w : Pair => a w.1 • Q w)
        (a z.1 • fderiv ℝ Q z +
          ((fderiv ℝ a z.1).comp (ContinuousLinearMap.fst ℝ E4 E4)).smulRight (Q z)) z :=
      haZ.smul hQ.hasFDerivAt
    rw [hProd.fderiv]
    rfl
  have hCancel : δ z * a z.1 = -fderiv ℝ a z.1 z.1 :=
    eq_neg_of_add_eq_zero_right hδ
  have hMul : radial z * (a z.1 • Q z) = a z.1 • (radial z * Q z) := by
    apply ContinuousLinearMap.ext
    intro x
    change radial z (a z.1 • Q z x) = a z.1 • radial z (Q z x)
    exact ((radial z).restrictScalars ℝ).map_smul (a z.1) (Q z x)
  have hNeg : (-(fderiv ℝ a z.1 z.1)) • Q z = -(fderiv ℝ a z.1 z.1 • Q z) :=
    neg_smul (fderiv ℝ a z.1 z.1) (Q z)
  simp only [euler, hdiff, hMul, smul_add, smul_comm k (a z.1) (Q z)]
  rw [smul_smul (δ z), hCancel, hNeg]
  abel

private theorem smooth_coefficient_recurrence {n : ℕ} {B Y : Set E4}
    (hB : IsOpen B) (hY : IsOpen Y) {a : E4 → ℝ}
    (ha : ContDiffOn ℝ ∞ a B) (ha0 : a 0 = 1)
    (haPos : ∀ x ∈ B, 0 < a x)
    (radial : Pair → Operators n) (δ : Pair → ℝ)
    (hδ : ∀ z ∈ B ×ˢ Y, fderiv ℝ a z.1 z.1 + δ z * a z.1 = 0)
    (P : (Pair → Operators n) → Pair → Operators n)
    (hP : ∀ f, ContDiffOn ℝ ∞ f (B ×ˢ Y) → ContDiffOn ℝ ∞ (P f) (B ×ˢ Y))
    (R : Pair → Operators n)
    (hR : ContDiffOn ℝ ∞ R (B ×ˢ Y))
    (hR0 : ∀ y ∈ Y, R (0, y) = 1)
    (hEulerR : ∀ z ∈ B ×ˢ Y,
      fderiv ℝ R z (z.1, (0 : E4)) = -(radial z * R z))
    (hMoment : ∀ j (F : Pair → Operators n), ContDiffOn ℝ ∞ F (B ×ˢ Y) →
      ContDiffOn ℝ ∞ (moment R F j) (B ×ˢ Y) ∧
      (∀ z ∈ B ×ˢ Y, fderiv ℝ (moment R F j) z (z.1, (0 : E4)) +
        radial z * moment R F j z + ((j+1 : ℕ) : ℝ) • moment R F j z = -F z) ∧
      (∀ y ∈ Y, moment R F j (0,y) = -(((j+1 : ℕ) : ℝ)⁻¹ • F (0,y)))) :
    ∃ U : ℕ → Pair → Operators n,
      (∀ j, ContDiffOn ℝ ∞ (U j) (B ×ˢ Y)) ∧
      (∀ z : Pair, U 0 z = a z.1 • R z) ∧
      (∀ (j : ℕ) (z : Pair), U (j+1) z =
        a z.1 • moment R (fun w => (a w.1)⁻¹ • P (U j) w) j z) ∧
      (∀ y ∈ Y, U 0 (0,y) = (1 : Operators n) ∧
        ∀ j, U (j+1) (0,y) = -(((j+1 : ℕ) : ℝ)⁻¹ • P (U j) (0,y))) ∧
      (∀ z ∈ B ×ˢ Y, euler radial δ (U 0) z = 0) ∧
      ∀ j z, z ∈ B ×ˢ Y →
        euler radial δ (U (j+1)) z + ((j+1 : ℕ) : ℝ) • U (j+1) z = -P (U j) z := by
  let Ω := B ×ˢ Y
  have hΩ : IsOpen Ω := hB.prod hY
  let aZ : Pair → ℝ := fun z => a z.1
  have haZ : ContDiffOn ℝ ∞ aZ Ω :=
    ha.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Pair → E4)).contDiffOn
      (fun _ hz => hz.1)
  have hInv : ContDiffOn ℝ ∞ (fun z : Pair => (aZ z)⁻¹) Ω :=
    haZ.inv (fun z hz => (haPos z.1 hz.1).ne')
  let F (f : Pair → Operators n) : Pair → Operators n := fun z => (aZ z)⁻¹ • P f z
  have hF (f : Pair → Operators n) (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (F f) Ω := hInv.smul (hP f hf)
  let U : ℕ → Pair → Operators n := Nat.rec (fun z => aZ z • R z)
    (fun j previous z => aZ z • moment R (F previous) j z)
  have hStep (j : ℕ) (z : Pair) : U (j+1) z = aZ z • moment R (F (U j)) j z := rfl
  have hSmooth : ∀ j, ContDiffOn ℝ ∞ (U j) Ω := by
    intro j
    induction j with
    | zero => exact haZ.smul hR
    | succ j hPrev => exact haZ.smul (hMoment j (F (U j)) (hF (U j) hPrev)).1
  refine ⟨U, hSmooth, (fun _ => rfl), hStep, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · change a 0 • R (0,y) = _
      rw [ha0, hR0 y hy, one_smul]
    · intro j
      have hCenter := (hMoment j (F (U j)) (hF (U j) (hSmooth j))).2.2 y hy
      rw [hStep, hCenter]
      simp only [F, aZ, ha0, inv_one, one_smul]
  · intro z hz
    have haz := (ha.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hz.1)
    have hrz := (hR.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hz)
    change euler radial δ (fun w : Pair => a w.1 • R w) z = 0
    simpa only [zero_smul ℝ (a z.1 • R z), zero_smul ℝ (R z), add_zero,
      hEulerR z hz, neg_add_cancel, smul_zero] using
      scale_euler radial δ z 0 haz hrz (hδ z hz)
  · intro j z hz
    have haz := (ha.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hz.1)
    have hm := hMoment j (F (U j)) (hF (U j) (hSmooth j))
    have hmz := (hm.1.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hz)
    change euler radial δ (fun w : Pair => a w.1 • moment R (F (U j)) j w) z +
      ((j+1 : ℕ) : ℝ) • (a z.1 • moment R (F (U j)) j z) = -P (U j) z
    rw [scale_euler radial δ z ((j+1 : ℕ) : ℝ) haz hmz (hδ z hz), hm.2.1 z hz]
    simp only [F, aZ, smul_neg, smul_smul, mul_inv_cancel₀ (haPos z.1 hz.1).ne', one_smul]

run_cmd recordBoundary "WEIGHTED_EULER_AND_ALL_ORDERS_CONSTRUCTED"

set_option linter.unusedTactic false in
theorem actual_volume_normalized_radial_heat_coefficients :
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let Z := E4 × E4
  ∀ (p : S4),
    let V := (ℝ ∙ (p : E5))ᗮ
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
    let B := Metric.ball (0 : E4) ρ
    let d := fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5)
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    let a := fun x : E4 => (Real.sqrt (J x))⁻¹
    let W := fun q : S4 =>
      -((2 * Real.sinc (d q))⁻¹) • S4NativeProjectedConnection.tangentProjection q (p : E5)
    ∃ N : E4 → S4,
      (∀ x : E4, (N x : E5) =
        Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) ∧
      N 0 = p ∧
      Measure.map N (((volume : Measure E4).restrict B).withDensity
        (fun x => ENNReal.ofReal (J x))) =
        S4RoundVolume.roundVolume.restrict {q : S4 | d q < ρ} ∧
      ContDiffOn ℝ ∞ a B ∧ a 0 = 1 ∧
      (∀ x ∈ B, 0 < a x ∧
        fderiv ℝ a x x +
          (S4RoundWeightedDivergence.roundDivergence W (N x) - 2) * a x = 0) ∧
      ∀ (n : ℕ), 0 < n →
      let H := EuclideanSpace ℂ (Fin n)
      let L := H →L[ℂ] H
      ∀ (Y : Set E4), IsOpen Y →
      let Ω := B ×ˢ Y
      ∀ (Γ : Fin 4 → Z → L), (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
        (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) →
      ∀ (P : (Z → L) → Z → L),
        (∀ f : Z → L, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ (P f) Ω) →
        let radial := fun (z : Z) => ∑ i : Fin 4, z.1 i • Γ i z
        let δ := fun (z : Z) => S4RoundWeightedDivergence.roundDivergence W (N z.1) - 2
        let T := fun (f : Z → L) (z : Z) =>
          fderiv ℝ f z (z.1, (0 : E4)) + radial z * f z + δ z • f z
        ∃ (R : Z → L) (U : ℕ → Z → L),
          ContDiffOn ℝ ∞ R Ω ∧
          (∀ y ∈ Y, R (0, y) = (1 : L)) ∧
          (∀ z ∈ Ω,
            fderiv ℝ R z (z.1, (0 : E4)) = -(radial z * R z) ∧
            (R z).adjoint * R z = (1 : L) ∧ R z * (R z).adjoint = (1 : L)) ∧
          (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
          (∀ z : Z, U 0 z = a z.1 • R z) ∧
          (∀ (j : ℕ) (z : Z),
            U (j + 1) z = a z.1 • (R z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
              ((R (s • z.1, z.2)).adjoint *
                (((a (s • z.1))⁻¹ : ℝ) • P (U j) (s • z.1, z.2)))))) ∧
          (∀ y ∈ Y, U 0 (0, y) = (1 : L) ∧
            ∀ (j : ℕ), U (j + 1) (0, y) =
              -(((j + 1 : ℕ) : ℝ)⁻¹ • P (U j) (0, y))) ∧
          (∀ z ∈ Ω, T (U 0) z = 0) ∧
          ∀ (j : ℕ) z, z ∈ Ω →
            T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -P (U j) z := by
  intro Z p V e ρ hρ hSmall B d J a W
  obtain ⟨N, hN, hN0, _, _, _, hVol, _, _, _, _, hDiv⟩ :=
    S4NativeHeatPhaseGradientAndDivergence.actual_round_heat_phase_has_its_symmetric_radial_gradient_and_exact_divergence
      p e ρ hρ hSmall
  obtain ⟨N', hN', _, _, _, _, _, ha, ha0, hEikonal⟩ :=
    S4NativeRadialGaussianEikonal.original_radial_gaussian_has_exact_round_eikonal_and_leading_transport
      p e ρ hρ hSmall
  have hSame : N = N' := funext (fun x => Subtype.ext ((hN x).trans (hN' x).symm))
  subst N'
  have hEuler (x : E4) (hx : x ∈ B) :
      0 < a x ∧ fderiv ℝ a x x +
        (S4RoundWeightedDivergence.roundDivergence W (N x) - 2) * a x = 0 := by
    have hE := hEikonal x hx
    have hLap := hE.2.2.2.2.1
    have haEuler := hE.2.2.2.2.2
    rw [hLap] at haEuler
    constructor
    · exact inv_pos.mpr (Real.sqrt_pos.2 hE.1)
    · rw [(hDiv x hx).2]
      exact haEuler
  run_tac do liftM (recordBoundary "SAME_ACTUAL_NATIVE_MAP_MEASURE_AND_DIVERGENCE")
  refine ⟨N, hN, hN0, hVol, ha, ha0, hEuler, ?_⟩
  intro n hn H L Y hY Ω Γ hΓ hSkew P hP radial δ T
  obtain ⟨pathCoefficient, pathTransport, R, _, _, hR, _, _, _, _, hR0, hRlaw, hMom⟩ :=
    NativeCovariantRadialHeatTransport.actual_radial_transport_and_all_inhomogeneous_covariant_moments
      n hn ρ hρ Y hY Γ hΓ hSkew
  have hMom' (j : ℕ) (F : Z → L) (hF : ContDiffOn ℝ ∞ F Ω) :
      ContDiffOn ℝ ∞ (moment R F j) Ω ∧
      (∀ z ∈ Ω, fderiv ℝ (moment R F j) z (z.1, (0 : E4)) +
        radial z * moment R F j z + ((j+1 : ℕ) : ℝ) • moment R F j z = -F z) ∧
      (∀ y ∈ Y, moment R F j (0,y) = -(((j+1 : ℕ) : ℝ)⁻¹ • F (0,y))) := by
    delta moment
    have h := hMom (j+1) (Nat.succ_pos j) F hF
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel] using h.1
    · simpa only [Nat.add_sub_cancel] using h.2.1
    · simpa only [Nat.add_sub_cancel] using h.2.2.1
  have hδ (z : Z) (hz : z ∈ Ω) : fderiv ℝ a z.1 z.1 + δ z * a z.1 = 0 :=
    (hEuler z.1 hz.1).2
  run_tac do liftM (recordBoundary "ACTUAL_B650_ALL_RADIAL_MOMENTS")
  obtain ⟨U, hUSmooth, hU0, hUStep, hUCenter, hT0, hTStep⟩ :=
    smooth_coefficient_recurrence Metric.isOpen_ball hY ha ha0 (fun x hx => (hEuler x hx).1)
      radial δ hδ P hP R hR hR0 (fun z hz => (hRlaw z hz).1) hMom'
  exact ⟨R, U, hR, hR0, hRlaw, hUSmooth, hU0, hUStep, hUCenter, hT0, hTStep⟩

run_cmd recordBoundary "ACTUAL_PUBLIC_HEAT_RECURRENCE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianHeatCoefficientRecurrence
