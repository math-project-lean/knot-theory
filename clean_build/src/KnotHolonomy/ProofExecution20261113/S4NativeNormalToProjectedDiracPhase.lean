import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeNormalCoordinateRoundMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeRadialGaussianEikonal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B643:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c1a696ed063d_B643_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B643" then
    IO.FS.withFile "B643_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem ambient_metric (c : Bool) (q u v : E4) :
    inner ℝ (ambientDerivative c q u) (ambientDerivative c q v) =
      conformalFactor q ^ 2 * inner ℝ u v := by
  have h := (native_metric c q u v).2.2
  unfold roundInner at h
  rw [(native_metric c q u v).1, (native_metric c q v u).1] at h
  change inner ℝ (ambientDerivative c q u) (ambientDerivative c q v) = _ at h
  exact h

private abbrev coordinateBasis : OrthonormalBasis (Fin 4) ℝ E4 :=
  EuclideanSpace.basisFun (Fin 4) ℝ

private theorem gram_determinant (L : E4 →L[ℝ] E4) (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (Matrix.det (fun i j : Fin 4 =>
      a ^ 2 * inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j)))) =
      a ^ 4 * |L.det| := by
  let M := LinearMap.toMatrix coordinateBasis.toBasis coordinateBasis.toBasis L.toLinearMap
  have hM (i j : Fin 4) : M i j = L (coordinateBasis j) i := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr (ι := Fin 4) (𝕜 := ℝ) (L (coordinateBasis j)) i
  have hGram : (fun i j : Fin 4 => a ^ 2 * inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j))) =
      (a ^ 2) • (Mᵀ * M) := by
    ext i j
    change a ^ 2 * inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j)) =
      a ^ 2 * (Mᵀ * M) i j
    rw [PiLp.inner_apply, Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.transpose_apply, hM, RCLike.inner_apply, conj_trivial]
    ring
  have hDet : M.det = L.det := LinearMap.det_toMatrix coordinateBasis.toBasis L.toLinearMap
  rw [hGram, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, hDet]
  rw [show (a ^ 2) ^ 4 * (L.det * L.det) = (a ^ 4 * |L.det|) ^ 2 by
    rw [mul_pow, sq_abs]
    ring]
  exact Real.sqrt_sq (mul_nonneg (pow_nonneg ha 4) (abs_nonneg _))


private abbrev centerCap (p : S4) (ρ : ℝ) : Set S4 :=
  {q | InnerProductGeometry.angle (p : E5) (q : E5) < ρ}

private def physicalChart (c : Bool) (q : S4) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q
  else RoundS4CyclicGeometry.chartZeroOPH q

private def ambientChart {pole : E5} (L : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E4) (q : E5) : E4 :=
  (1 / 2 : ℝ) • L (stereoToFun pole q)

private theorem ambientChart_smooth {pole : E5} (hPole : ‖pole‖ = 1)
    (L : (ℝ ∙ pole)ᗮ ≃ₗᵢ[ℝ] E4) (q : S4) (hq : (q : E5) ≠ pole) :
    ContDiffAt ℝ ∞ (ambientChart L) (q : E5) := by
  have hOpen : IsOpen {z : E5 | innerSL ℝ pole z ≠ 1} :=
    isOpen_ne_fun (innerSL ℝ pole).continuous continuous_const
  have hNorm : ‖(q : E5)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have hMem : (q : E5) ∈ {z : E5 | innerSL ℝ pole z ≠ 1} := by
    intro hEq
    exact hq ((inner_eq_one_iff_of_norm_eq_one hPole hNorm).mp hEq).symm
  have hStereo : ContDiffAt ℝ ∞ (stereoToFun pole) (q : E5) :=
    (contDiffOn_stereoToFun (v := pole) (n := ∞)).contDiffAt (hOpen.mem_nhds hMem)
  exact (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hStereo).const_smul (1 / 2 : ℝ)

private theorem physical_chart_values (c : Bool) :
    LeftInverse (physicalChart c) (sphereMap c) ∧
    ∃ U : E5 → E4, (∀ q : S4, physicalChart c q = U (q : E5)) ∧
      ∀ q ∈ range (sphereMap c), ContDiffAt ℝ ∞ U (q : E5) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · refine ⟨?_, ambientChart RoundS4CyclicGeometry.tailNegEquiv.symm, ?_, ?_⟩
    · intro y
      rw [← hCharts.1]
      exact RoundS4CyclicGeometry.chartZero_inverse y
    · exact RoundS4CyclicGeometry.chartZeroOPH_value
    · rintro q ⟨y, rfl⟩
      apply ambientChart_smooth RoundS4CyclicGeometry.neg_north_norm
      rw [← hCharts.1, ← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
      apply (RoundS4CyclicGeometry.chartZero_source _).mp
      apply RoundS4CyclicGeometry.chartZeroOPH.symm.map_source
      change y ∈ RoundS4CyclicGeometry.chartZeroOPH.target
      rw [RoundS4CyclicGeometry.chartZero_target]
      exact mem_univ _
  · refine ⟨?_, ambientChart RoundS4CyclicGeometry.reflectedTailPosEquiv.symm, ?_, ?_⟩
    · intro y
      rw [← hCharts.2.1]
      exact RoundS4CyclicGeometry.chartInfinity_inverse y
    · exact RoundS4CyclicGeometry.chartInfinityOPH_value
    · rintro q ⟨y, rfl⟩
      apply ambientChart_smooth RoundS4CyclicGeometry.north_norm
      rw [← hCharts.2.1, ← RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
      apply (RoundS4CyclicGeometry.chartInfinity_source _).mp
      apply RoundS4CyclicGeometry.chartInfinityOPH.symm.map_source
      change y ∈ RoundS4CyclicGeometry.chartInfinityOPH.target
      rw [RoundS4CyclicGeometry.chartInfinity_target]
      exact mem_univ _

private theorem some_physical_chart_covers (p : S4) (ρ : ℝ) (hρ : ρ < Real.pi / 2) :
    ∃ c : Bool, centerCap p ρ ⊆ range (sphereMap c) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  have hCoord : inner ℝ (p : E5) RoundS4CyclicGeometry.north = (p : E5) 0 := by
    simp [RoundS4CyclicGeometry.north, EuclideanSpace.inner_single_right]
  by_cases hp : 0 ≤ (p : E5) 0
  · refine ⟨false, ?_⟩
    intro q hq
    have hq' : InnerProductGeometry.angle (p : E5) (q : E5) < ρ := hq
    have hne : (q : E5) ≠ -RoundS4CyclicGeometry.north := by
      intro heq
      have hInner : inner ℝ (p : E5) (q : E5) ≤ 0 := by
        rw [heq, inner_neg_right, hCoord]
        exact neg_nonpos.mpr hp
      exact (not_le_of_gt (hq'.trans hρ))
        (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hInner)
    rw [← hCharts.1]
    exact ⟨RoundS4CyclicGeometry.chartZeroOPH q, RoundS4CyclicGeometry.chartZero_leftInverse q hne⟩
  · refine ⟨true, ?_⟩
    intro q hq
    have hq' : InnerProductGeometry.angle (p : E5) (q : E5) < ρ := hq
    have hne : (q : E5) ≠ RoundS4CyclicGeometry.north := by
      intro heq
      have hInner : inner ℝ (p : E5) (q : E5) ≤ 0 := by
        rw [heq, hCoord]
        exact le_of_lt (lt_of_not_ge hp)
      exact (not_le_of_gt (hq'.trans hρ))
        (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hInner)
    rw [← hCharts.2.1]
    exact ⟨RoundS4CyclicGeometry.chartInfinityOPH q,
      RoundS4CyclicGeometry.chartInfinity_leftInverse q hne⟩

run_cmd recordBoundary "EVERY_ACTUAL_COVERING_STEREOGRAPHIC_BRANCH"

private theorem coordinate_change_inherits_metric (c : Bool) {N : E4 → S4}
    {F : E4 → E4} {x : E4}
    (hF : HasFDerivAt F (fderiv ℝ F x) x)
    (hCoords : (fun u : E4 => (N u : E5)) =ᶠ[𝓝 x] (fun u => sigma c (F u)))
    (v w : E4) :
    inner ℝ ((fderiv ℝ (fun u : E4 => (N u : E5)) x) v)
        ((fderiv ℝ (fun u : E4 => (N u : E5)) x) w) =
      conformalFactor (F x) ^ 2 *
        inner ℝ ((fderiv ℝ F x) v) ((fderiv ℝ F x) w) := by
  have hComposition :=
    ((ambient_derivative c (F x)).1).comp x hF
  have hEq : fderiv ℝ (fun u : E4 => (N u : E5)) x =
      (ambientDerivative c (F x)).comp (fderiv ℝ F x) :=
    hCoords.fderiv_eq.trans hComposition.fderiv
  rw [hEq]
  exact ambient_metric c (F x) _ _

private theorem conformal_coordinate_det {p : S4}
    (expP : (ℝ ∙ (p : E5))ᗮ → S4) (e : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)
    (F : E4 → E4) (N : E4 → S4) (x : E4)
    (hExp : ContDiff ℝ ∞ (fun v => (expP v : E5)))
    (hN : (fun z : E4 => (N z : E5)) = (fun z : E4 => (expP (e z) : E5)))
    (hMetric : ∀ v w : E4,
      let dn := fderiv ℝ (fun z : E4 => (N z : E5)) x
      let df := fderiv ℝ F x
      inner ℝ (dn v) (dn w) = conformalFactor (F x) ^ 2 * inner ℝ (df v) (df w))
    (hGram : ∀ b : OrthonormalBasis (Fin 4) ℝ (ℝ ∙ (p : E5))ᗮ,
      let D := fderiv ℝ (fun v => (expP v : E5)) (e x)
      Real.sqrt (Matrix.det (fun i j : Fin 4 => inner ℝ (D (b i)) (D (b j)))) =
        Real.sinc ‖e x‖ ^ 3) :
    conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = Real.sinc ‖x‖ ^ 3 := by
  let V := (ℝ ∙ (p : E5))ᗮ
  let eL : E4 →L[ℝ] V := e.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ (fun v : V => (expP v : E5)) (e x)
  let dN := fderiv ℝ (fun z : E4 => (N z : E5)) x
  let L := fderiv ℝ F x
  let b := coordinateBasis.map e
  have hDeriv : dN = D.comp eL := by
    change fderiv ℝ (fun z : E4 => (N z : E5)) x = _
    rw [hN]
    exact ((hExp.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x
      eL.hasFDerivAt).fderiv
  have hEntry (i : Fin 4) : D (b i) = dN (coordinateBasis i) := by
    rw [OrthonormalBasis.map_apply]
    exact congrArg (fun A : E4 →L[ℝ] E5 => A (coordinateBasis i)) hDeriv.symm
  have hMatrix :
      (fun i j : Fin 4 => inner ℝ (D (b i)) (D (b j))) =
        (fun i j : Fin 4 => conformalFactor (F x) ^ 2 *
          inner ℝ (L (coordinateBasis i)) (L (coordinateBasis j))) := by
    funext i j
    rw [hEntry i, hEntry j]
    exact hMetric (coordinateBasis i) (coordinateBasis j)
  have h := hGram b
  change Real.sqrt (Matrix.det (fun i j : Fin 4 => inner ℝ (D (b i)) (D (b j)))) =
    Real.sinc ‖e x‖ ^ 3 at h
  rw [hMatrix, gram_determinant L (conformalFactor (F x)) (conformalFactor_positive _).le,
    e.norm_map] at h
  exact h

private theorem nonzero_chart_det (F : E4 → E4) (x : E4) {J : ℝ}
    (hJ : 0 < J) (hJac : conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = J) :
    (fderiv ℝ F x).det ≠ 0 := by
  intro h
  rw [h, abs_zero, mul_zero] at hJac
  exact hJ.ne' hJac.symm

run_cmd recordBoundary "CONFORMAL_PULLBACK_AND_LITERAL_RADIAL_JACOBIAN"

private theorem smooth_inverse_on_image {B O : Set E4} {F : E4 → E4}
    (hB : IsOpen B) (hSmooth : ContDiffOn ℝ ∞ F B) (hImage : F '' B = O)
    (hInj : InjOn F B) (hDet : ∀ x ∈ B, (fderiv ℝ F x).det ≠ 0) :
    ∃ L : E4 → E4,
      ContDiffOn ℝ ∞ L O ∧ (∀ x ∈ B, L (F x) = x) ∧
      (∀ y ∈ O, L y ∈ B ∧ F (L y) = y) ∧
      ∀ x ∈ B, (fderiv ℝ L (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ E4 := by
  let L := invFunOn F B
  have hLeft (x : E4) (hx : x ∈ B) : L (F x) = x := hInj.leftInvOn_invFunOn hx
  have hRight (y : E4) (hy : y ∈ O) : L y ∈ B ∧ F (L y) = y := by
    have hyImage : y ∈ F '' B := hImage.symm ▸ hy
    exact invFunOn_pos hyImage
  have hLeftNear (x : E4) (hx : x ∈ B) : (L ∘ F) =ᶠ[𝓝 x] id :=
    by
      filter_upwards [hB.mem_nhds hx] with z hz
      exact hLeft z hz
  have hLAt (x : E4) (hx : x ∈ B) : ContDiffAt ℝ ∞ L (F x) := by
    have hFx : ContDiffAt ℝ ∞ F x := hSmooth.contDiffAt (hB.mem_nhds hx)
    let A := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero (hDet x hx)
    have hDF : HasFDerivAt F (A : E4 →L[ℝ] E4) x := by
      dsimp only [A]
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hFx.differentiableAt (by norm_num)).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by norm_num
    have hStrict := hFx.hasStrictFDerivAt' hDF hn
    have hGerm := hStrict.localInverse_unique (hLeftNear x hx)
    exact (hFx.to_localInverse hDF hn).congr_of_eventuallyEq hGerm
  refine ⟨L, ?_, hLeft, hRight, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hImage.symm ▸ hy
    exact (hLAt x hx).contDiffWithinAt
  · intro x hx
    have hFD := ((hSmooth.contDiffAt (hB.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hLD := ((hLAt x hx).differentiableAt (by norm_num)).hasFDerivAt
    exact (hLD.comp x hFD).fderiv.symm.trans
      ((hLeftNear x hx).fderiv_eq.trans (fderiv_id (𝕜 := ℝ) (x := x)))

run_cmd recordBoundary "ACTUAL_SMOOTH_INVERSE_AND_INVERSE_DERIVATIVE"

private theorem physical_covector_eikonal (φ ψ : E4 → ℝ) (F : E4 → E4)
    (x : E4) (a : ℝ) (hA : a ≠ 0) {g : E4}
    (hF : HasFDerivAt F (fderiv ℝ F x) x)
    (hΨ : HasFDerivAt ψ (fderiv ℝ ψ (F x)) (F x))
    (hGerm : (ψ ∘ F) =ᶠ[𝓝 x] φ)
    (hDet : (fderiv ℝ F x).det ≠ 0)
    (hGrad : ∀ v : E4, fderiv ℝ φ x v =
      a * inner ℝ ((fderiv ℝ F x) g) ((fderiv ℝ F x) v))
    (hEnergy : a * inner ℝ ((fderiv ℝ F x) g) ((fderiv ℝ F x) g) = ψ (F x)) :
    a⁻¹ * (∑ i : Fin 4, (fderiv ℝ ψ (F x) (S4StereographicMetric.basis i)) ^ 2) =
      ψ (F x) := by
  let D := fderiv ℝ F x
  let A := D.toContinuousLinearEquivOfDetNeZero hDet
  let u := D g
  have hChain : (fderiv ℝ ψ (F x)).comp D = fderiv ℝ φ x :=
    (hΨ.comp x hF).fderiv.symm.trans hGerm.fderiv_eq
  have hCovector (w : E4) : fderiv ℝ ψ (F x) w = a * inner ℝ u w := by
    obtain ⟨v, hv⟩ := A.surjective w
    have hv' : D v = w := hv
    rw [← hv']
    exact (congrArg (fun S : E4 →L[ℝ] ℝ => S v) hChain).trans (hGrad v)
  have hξ (i : Fin 4) : fderiv ℝ ψ (F x) (S4StereographicMetric.basis i) = a * u i := by
    rw [hCovector]
    simp [S4StereographicMetric.basis, EuclideanSpace.inner_single_right]
  have hSum :
      (∑ i : Fin 4, (fderiv ℝ ψ (F x) (S4StereographicMetric.basis i)) ^ 2) =
        a ^ 2 * ‖u‖ ^ 2 := by
    simp_rw [hξ, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  have hNorm : a * ‖u‖ ^ 2 = ψ (F x) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hEnergy
  rw [hSum, pow_two, mul_assoc, ← mul_assoc a⁻¹ a, inv_mul_cancel₀ hA, one_mul, hNorm]

run_cmd recordBoundary "EXACT_INVERSE_CONFORMAL_COVECTOR_CONTRACTION"

set_option linter.unusedTactic false in
theorem actual_round_normal_phase_transfers_to_the_physical_stereographic_symbol :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    let d := fun (p q : S4) => InnerProductGeometry.angle (p : E5) (q : E5)
    ∀ p : S4,
    let V := (ℝ ∙ (p : E5))ᗮ
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
    let B := Metric.ball (0 : E4) ρ
    let C := {q : S4 | d p q < ρ}
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    ∃ N : E4 → S4,
      (∀ x : E4, (N x : E5) =
        Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) ∧
      N 0 = p ∧
      (∀ x ∈ B, d p (N x) = ‖x‖) ∧
      Measure.map N (((volume : Measure E4).restrict B).withDensity
        (fun x => ENNReal.ofReal (J x))) = μ.restrict C ∧
      (∃ c : Bool, C ⊆ Set.range (sphereMap c)) ∧
      ∀ c : Bool, C ⊆ Set.range (sphereMap c) →
        let O := (sphereMap c) ⁻¹' C
        let T := fun q : S4 =>
          if c then RoundS4CyclicGeometry.chartInfinityOPH q
          else RoundS4CyclicGeometry.chartZeroOPH q
        let F := fun x : E4 => T (N x)
        let ψ := fun y : E4 => (d p (sphereMap c y)) ^ 2 / 4
        let ξ := fun (y : E4) (i : Fin 4) =>
          fderiv ℝ ψ y (S4StereographicMetric.basis i)
        IsOpen O ∧ ContDiffOn ℝ ∞ F B ∧ F '' B = O ∧
        (∀ x ∈ B,
          sphereMap c (F x) = N x ∧
          conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = J x) ∧
        ∃ L : E4 → E4,
          ContDiffOn ℝ ∞ L O ∧
          (∀ x ∈ B, L (F x) = x) ∧
          (∀ y ∈ O, L y ∈ B ∧ F (L y) = y) ∧
          (∀ x ∈ B,
            (fderiv ℝ L (F x)).comp (fderiv ℝ F x) =
              ContinuousLinearMap.id ℝ E4) ∧
          ContDiffOn ℝ ∞ ψ O ∧
          (∀ y ∈ O, ψ y = ‖L y‖ ^ 2 / 4) ∧
          ∀ y ∈ O,
            (conformalFactor y ^ 2)⁻¹ * (∑ i : Fin 4, ξ y i ^ 2) = ψ y := by
  intro μ d p V e ρ hρ hHalf B C J
  have hB : IsOpen B := Metric.isOpen_ball
  have hρπ : ρ < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  obtain ⟨N₀, hN₀Formula, _, _, hC, hN₀Inj, hN₀Image, _, _, _⟩ :=
    S4NativeNormalCoordinateRoundMeasure.original_normal_exponential_transports_literal_round_measure_with_radial_jacobian p e ρ hρ hHalf
  obtain ⟨N, hNFormula, hNZero, hNAngle, hMeasure, hNSmooth, _, _, _, hEikonal⟩ :=
    S4NativeRadialGaussianEikonal.original_radial_gaussian_has_exact_round_eikonal_and_leading_transport p e ρ hρ hHalf
  have hSameN : N₀ = N := by
    funext x
    exact Subtype.ext ((hN₀Formula x).trans (hNFormula x).symm)
  have hNInj : InjOn N B := hSameN ▸ hN₀Inj
  have hNImage : N '' B = C := hSameN ▸ hN₀Image
  obtain ⟨_, expP, _, hExpFormula, _, _, _, hExpSmooth, _, _, _, _, _, hGram⟩ :=
    S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
  have hNExp : (fun x : E4 => (N x : E5)) = (fun x : E4 => (expP (e x) : E5)) := by
    funext x
    exact (hNFormula x).trans (by simpa only [e.norm_map] using (hExpFormula (e x)).symm)
  have hNC (x : E4) (hx : x ∈ B) : N x ∈ C :=
    hNImage ▸ mem_image_of_mem N hx
  refine ⟨N, hNFormula, hNZero, hNAngle, hMeasure, some_physical_chart_covers p ρ hHalf, ?_⟩
  intro c hCovers O T F ψ ξ
  have hO : IsOpen O := hC.preimage (sphereMap_smooth c 0).continuous
  obtain ⟨hChart, U, hU, hUSmooth⟩ := physical_chart_values c
  have hSameF : F = fun x : E4 => U (N x : E5) := by
    funext x
    exact hU (N x)
  have hFAt (x : E4) (hx : x ∈ B) : ContDiffAt ℝ ∞ F x := by
    rw [hSameF]
    exact (hUSmooth (N x) (hCovers (hNC x hx))).comp x hNSmooth.contDiffAt
  have hF : ContDiffOn ℝ ∞ F B := fun x hx => (hFAt x hx).contDiffWithinAt
  have hCoord (x : E4) (hx : x ∈ B) : sphereMap c (F x) = N x := by
    obtain ⟨y, hy⟩ := hCovers (hNC x hx)
    have hFx : F x = y := by
      change physicalChart c (N x) = y
      rw [← hy]
      exact hChart y
    rw [hFx, hy]
  have hFO (x : E4) (hx : x ∈ B) : F x ∈ O := by
    change sphereMap c (F x) ∈ C
    rw [hCoord x hx]
    exact hNC x hx
  have hFImage : F '' B = O := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hFO x hx
    · intro y hy
      have hyC : sphereMap c y ∈ C := hy
      obtain ⟨x, hx, hxy⟩ := hNImage.symm ▸ hyC
      refine ⟨x, hx, ?_⟩
      change physicalChart c (N x) = y
      rw [hxy]
      exact hChart y
  have hFInj : InjOn F B := by
    intro x hx y hy hxy
    apply hNInj hx hy
    exact (hCoord x hx).symm.trans ((congrArg (sphereMap c) hxy).trans (hCoord y hy))
  run_tac do liftM (recordBoundary "SAME_ACTUAL_NORMAL_MAP_AND_SAME_CAP")
  have hDF (x : E4) (hx : x ∈ B) : HasFDerivAt F (fderiv ℝ F x) x :=
    ((hFAt x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hMetric (x : E4) (hx : x ∈ B) (v w : E4) :
      let dn := fderiv ℝ (fun z : E4 => (N z : E5)) x
      let df := fderiv ℝ F x
      inner ℝ (dn v) (dn w) = conformalFactor (F x) ^ 2 * inner ℝ (df v) (df w) := by
    have hGerm : (fun z : E4 => (N z : E5)) =ᶠ[𝓝 x] (fun z => sigma c (F z)) := by
      filter_upwards [hB.mem_nhds hx] with z hz
      exact (congrArg (fun q : S4 => (q : E5)) (hCoord z hz)).symm
    exact coordinate_change_inherits_metric c (hDF x hx) hGerm v w
  have hJac (x : E4) (hx : x ∈ B) :
      conformalFactor (F x) ^ 4 * |(fderiv ℝ F x).det| = J x := by
    have hxNorm : ‖x‖ < ρ := by simpa only [B, Metric.mem_ball, dist_zero_right] using hx
    have hExpBound : ‖e x‖ < Real.pi := (e.norm_map x).symm ▸ hxNorm.trans hρπ
    exact conformal_coordinate_det expP e F N x hExpSmooth hNExp (hMetric x hx)
      (fun b => (hGram (e x) b hExpBound).2.2)
  have hDet (x : E4) (hx : x ∈ B) : (fderiv ℝ F x).det ≠ 0 :=
    nonzero_chart_det F x (hEikonal x hx).1 (hJac x hx)
  obtain ⟨L, hL, hLLeft, hLRight, hLD⟩ := smooth_inverse_on_image hB hF hFImage hFInj hDet
  let φ : E4 → ℝ := fun x => ‖x‖ ^ 2 / 4
  have hPhaseAtF (x : E4) (hx : x ∈ B) : ψ (F x) = φ x := by
    change (d p (sphereMap c (F x))) ^ 2 / 4 = _
    have hRadial : d p (N x) = ‖x‖ := hNAngle x hx
    rw [hCoord x hx, hRadial]
  have hPhase (y : E4) (hy : y ∈ O) : ψ y = φ (L y) := by
    obtain ⟨hyB, hyF⟩ := hLRight y hy
    exact (congrArg ψ hyF).symm.trans (hPhaseAtF (L y) hyB)
  have hPhi : ContDiff ℝ ∞ φ := (contDiff_norm_sq ℝ).div_const 4
  have hΨ : ContDiffOn ℝ ∞ ψ O :=
    (hPhi.comp_contDiffOn hL).congr hPhase
  refine ⟨hO, hF, hFImage, fun x hx => ⟨hCoord x hx, hJac x hx⟩,
    L, hL, hLLeft, hLRight, hLD, hΨ, hPhase, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hFImage.symm ▸ hy
  have hPsiD : HasFDerivAt ψ (fderiv ℝ ψ (F x)) (F x) :=
    ((hΨ.contDiffAt (hO.mem_nhds (hFO x hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hGerm : (ψ ∘ F) =ᶠ[𝓝 x] φ := by
    filter_upwards [hB.mem_nhds hx] with z hz
    exact hPhaseAtF z hz
  let v₀ : E4 := (1 / 2 : ℝ) • x
  have hGrad (w : E4) :
      fderiv ℝ φ x w = conformalFactor (F x) ^ 2 *
        inner ℝ ((fderiv ℝ F x) v₀) ((fderiv ℝ F x) w) :=
    ((hEikonal x hx).2.2.1 w).symm.trans (hMetric x hx v₀ w)
  have hEnergy : conformalFactor (F x) ^ 2 *
      inner ℝ ((fderiv ℝ F x) v₀) ((fderiv ℝ F x) v₀) = ψ (F x) :=
    (hMetric x hx v₀ v₀).symm.trans
      (((hEikonal x hx).2.2.2.1).trans (hPhaseAtF x hx).symm)
  exact physical_covector_eikonal φ ψ F x (conformalFactor (F x) ^ 2)
    (pow_ne_zero 2 (conformalFactor_positive _).ne') (hDF x hx) hPsiD hGerm (hDet x hx)
    hGrad hEnergy

run_cmd recordBoundary "ORIGINAL_SAME_PHASE_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeNormalToProjectedDiracPhase
