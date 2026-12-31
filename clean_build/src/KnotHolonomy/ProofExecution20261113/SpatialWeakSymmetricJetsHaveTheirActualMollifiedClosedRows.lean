import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakSymmetricJetsHaveTheirActualMollifiedClosedRows

def ExpectedWholeB2416 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O W : Set E), IsOpen O → IsCompact (closure O) → IsOpen W → W ⊆ O →
    ∀ b : ℝ, 0 < b →
      (∀ x ∈ W, Metric.closedBall x b ⊆ O) →
      let ν := μ.restrict O
      ∀ (u : Lp E 2 ν) (d : Lp V 2 ν),
        (∀ᵐ y ∂ν, ∀ i j : Fin 3, d y (i,j) = d y (j,i)) →
        (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i j : Fin 3,
            (∫ y, u y j * D i φ y ∂ν) = -(∫ y, d y (i,j) * φ y ∂ν)) →
        ∃ (r : ℕ → ℝ) (κ : ℕ → E → ℝ),
          (∀ n, 0 < r n ∧ r n ≤ b) ∧ Tendsto r atTop (𝓝 0) ∧
          (∀ n, ContDiff ℝ ∞ (κ n) ∧ (∀ y, 0 ≤ κ n y) ∧
            tsupport (κ n) ⊆ Metric.closedBall (0 : E) (r n) ∧ (∫ y, κ n y ∂μ) = 1) ∧
          let U := fun (n : ℕ) (x : E) =>
            (WithLp.toLp 2 (fun j : Fin 3 => ∫ y, u y j * κ n (x - y) ∂ν) : E)
          let H := fun (n : ℕ) (x : E) =>
            (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => ∫ y, d y ij * κ n (x - y) ∂ν) : V)
          (∀ n, ContDiff ℝ ∞ (U n) ∧ ContDiff ℝ ∞ (H n)) ∧
          (∀ n x, x ∈ W → ∀ i j : Fin 3,
            D i (fun z => U n z j) x = H n x (i,j) ∧ H n x (i,j) = H n x (j,i)) ∧
          ∀ (A : Set E), MeasurableSet A → A ⊆ W →
            let νA := μ.restrict A
            ∃ (uA : Lp E 2 νA) (dA : Lp V 2 νA)
              (sU : ℕ → Lp E 2 νA) (sH : ℕ → Lp V 2 νA),
              (⇑uA =ᵐ[νA] ⇑u) ∧ (⇑dA =ᵐ[νA] ⇑d) ∧
              (∀ n, ⇑(sU n) =ᵐ[νA] U n ∧ ⇑(sH n) =ᵐ[νA] H n) ∧
              Tendsto sU atTop (𝓝 uA) ∧ Tendsto sH atTop (𝓝 dA)


open Function
open SpatialRestrictedLpHasItsActualConvolutionDerivatives
  (the_spatial_restricted_lp_has_its_actual_convolution_derivatives)
open SpatialRestrictedLpHasItsActualMollifierLimit
  (the_same_spatial_restricted_lp_has_its_actual_mollifier_limit)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Row (ι : Type*) := EuclideanSpace ℝ ι

private def cutoffRadius (b : ℝ) (n : ℕ) : ℝ := b / (n + 1 : ℝ)

private theorem cutoffRadius_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < cutoffRadius b n :=
  div_pos hb (by positivity)

private theorem cutoffRadius_le {b : ℝ} (hb : 0 < b) (n : ℕ) : cutoffRadius b n ≤ b :=
  div_le_self hb.le (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem cutoffRadius_tendsto (b : ℝ) : Tendsto (cutoffRadius b) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => b / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat b).comp (tendsto_add_atTop_nat 1)

private def mollifierBump (b : ℝ) (hb : 0 < b) (n : ℕ) : ContDiffBump (0 : E3) where
  rIn := cutoffRadius b n / 2
  rOut := cutoffRadius b n
  rIn_pos := half_pos (cutoffRadius_pos hb n)
  rIn_lt_rOut := half_lt_self (cutoffRadius_pos hb n)

private def mollifier (b : ℝ) (hb : 0 < b) (n : ℕ) : E3 → ℝ :=
  (mollifierBump b hb n).normed (volume : Measure E3)

private theorem mollifier_spec (b : ℝ) (hb : 0 < b) (n : ℕ) :
    ContDiff ℝ ∞ (mollifier b hb n) ∧ (∀ x, 0 ≤ mollifier b hb n x) ∧
      tsupport (mollifier b hb n) ⊆ Metric.closedBall 0 (cutoffRadius b n) ∧
      (∫ x, mollifier b hb n x) = 1 := by
  let β := mollifierBump b hb n
  exact ⟨β.contDiff_normed, β.nonneg_normed, β.tsupport_normed_eq.le, β.integral_normed⟩

private theorem reflected_tsupport_subset {κ : E3 → ℝ} {r b : ℝ} {O : Set E3}
    (hκ : tsupport κ ⊆ Metric.closedBall 0 r) (hr : r ≤ b)
    (x : E3) (hBall : Metric.closedBall x b ⊆ O) :
    tsupport (fun y => κ (x - y)) ⊆ O := by
  have hReflect : Continuous (fun y : E3 => x - y) := continuous_const.sub continuous_id
  have hSupp : tsupport (fun y => κ (x - y)) ⊆ (fun y => x - y) ⁻¹' tsupport κ :=
    closure_minimal (fun y hy => subset_closure hy) ((isClosed_tsupport κ).preimage hReflect)
  intro y hy
  have hR : ‖x - y‖ ≤ r := by
    have hK := hκ (hSupp hy)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hK
  apply hBall
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact hR.trans hr

private def rowProjection {ι : Type*} [Fintype ι] (ν : Measure E3)
    (i : ι) : Lp (Row ι) 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 ν

private theorem rowProjection_ae {ι : Type*} [Fintype ι] {ν : Measure E3}
    (u : Lp (Row ι) 2 ν) (i : ι) :
    (⇑(rowProjection ν i u)) =ᵐ[ν] fun y => u y i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL u

private def convolveRows {ι : Type*} [Fintype ι] {ν : Measure E3}
    (u : Lp (Row ι) 2 ν) (κ : E3 → ℝ) (x : E3) : Row ι :=
  WithLp.toLp 2 (fun i => ∫ y, u y i * κ (x - y) ∂ν)

private theorem rowConvolve_eq {ι : Type*} [Fintype ι] {ν : Measure E3}
    (u : Lp (Row ι) 2 ν) (κ : E3 → ℝ) (i : ι) :
    (fun x => ∫ y, rowProjection ν i u y * κ (x - y) ∂ν) =
      fun x => convolveRows u κ x i := by
  funext x
  apply integral_congr_ae
  exact (rowProjection_ae u i).mono fun y hy => congrArg (· * κ (x - y)) hy

private theorem smooth_convolveRows {ι : Type*} [Fintype ι]
    {O : Set E3} (hO : IsOpen O) (hCompact : IsCompact (closure O))
    (u : Lp (Row ι) 2 ((volume : Measure E3).restrict O))
    {κ : E3 → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) :
    ContDiff ℝ ∞ (convolveRows u κ) := by
  let ν := (volume : Measure E3).restrict O
  have h (i : ι) : ContDiff ℝ ∞ (fun x => convolveRows u κ x i) := by
    rw [← rowConvolve_eq u κ i]
    exact (the_spatial_restricted_lp_has_its_actual_convolution_derivatives
      O hO hCompact (rowProjection ν i u) κ hκ hκc).1
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff).comp
    (contDiff_pi.mpr h)

private def rowInclusion {ι : Type*} [Fintype ι] (i : ι) : ℝ →L[ℝ] Row ι :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun ι ℝ i)

private def assembleRows {ι : Type*} [Fintype ι] {ν : Measure E3}
    (f : ι → Lp ℝ 2 ν) : Lp (Row ι) 2 ν :=
  ∑ i, ((rowInclusion i).compLpL 2 ν) (f i)

private theorem assembleRows_ae {ι : Type*} [Fintype ι] {ν : Measure E3}
    (f : ι → Lp ℝ 2 ν) :
    ⇑(assembleRows f) =ᵐ[ν] fun x => (WithLp.toLp 2 fun i => f i x : Row ι) := by
  let T (i : ι) : Lp ℝ 2 ν →L[ℝ] Lp (Row ι) 2 ν :=
    (rowInclusion i).compLpL 2 ν
  have hAll : ∀ᵐ x ∂ν, ∀ i, T i (f i) x = f i x • EuclideanSpace.basisFun ι ℝ i := by
    rw [ae_all_iff]
    intro i
    exact (rowInclusion i).coeFn_compLpL (f i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => T i (f i)), hAll] with x hx h
  calc
    assembleRows f x = ∑ i, T i (f i) x := by
      change (∑ i, T i (f i)) x = _
      simpa only [Finset.sum_apply] using hx
    _ = ∑ i, f i x • EuclideanSpace.basisFun ι ℝ i := Finset.sum_congr rfl fun i _ => h i
    _ = (WithLp.toLp 2 (fun i => f i x) : Row ι) := by
      simpa only [EuclideanSpace.basisFun_repr, WithLp.ofLp_toLp] using
        (EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 (fun i => f i x) : Row ι)

private theorem assembleRows_tendsto {ι : Type*} [Fintype ι] {ν : Measure E3}
    (f : ℕ → ι → Lp ℝ 2 ν) (z : ι → Lp ℝ 2 ν)
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => assembleRows (f n)) atTop (𝓝 (assembleRows z)) := by
  apply tendsto_finsetSum
  intro i _
  exact (((rowInclusion i).compLpL 2 ν).continuous.tendsto (z i)).comp (h i)

private theorem vector_mollifier_limit {ι : Type*} [Fintype ι]
    {O : Set E3} (hO : IsOpen O) (hCompact : IsCompact (closure O))
    (u : Lp (Row ι) 2 ((volume : Measure E3).restrict O))
    (r : ℕ → ℝ) (κ : ℕ → E3 → ℝ)
    (hr : ∀ n, 0 < r n) (hR : Tendsto r atTop (𝓝 0))
    (hκ : ∀ n, ContDiff ℝ ∞ (κ n)) (hκ₀ : ∀ n y, 0 ≤ κ n y)
    (hSupp : ∀ n, tsupport (κ n) ⊆ Metric.closedBall 0 (r n))
    (hMass : ∀ n, (∫ y, κ n y) = 1) {A : Set E3} (hA : MeasurableSet A) (hAO : A ⊆ O) :
    let νA := (volume : Measure E3).restrict A
    ∃ (zA : Lp (Row ι) 2 νA) (sA : ℕ → Lp (Row ι) 2 νA),
      (⇑zA =ᵐ[νA] ⇑u) ∧ (∀ n, ⇑(sA n) =ᵐ[νA] convolveRows u (κ n)) ∧
      Tendsto sA atTop (𝓝 zA) := by
  intro νA
  let μ := (volume : Measure E3)
  let ν := μ.restrict O
  have hScalar (i : ι) :=
    the_same_spatial_restricted_lp_has_its_actual_mollifier_limit O hO hCompact
      (rowProjection ν i u) r κ hr hR hκ hκ₀ hSupp hMass
  choose z s hZ _hZNorm hS _hSNorm _hError hLim using hScalar
  let zVol : Lp (Row ι) 2 μ := assembleRows z
  let sVol (n : ℕ) : Lp (Row ι) 2 μ := assembleRows (fun i => s i n)
  let T := LpToLpRestrictCLM E3 (Row ι) ℝ μ 2 A
  have hConv : Tendsto sVol atTop (𝓝 zVol) :=
    assembleRows_tendsto (fun n i => s i n) z hLim
  refine ⟨T zVol, fun n => T (sVol n), ?_, ?_, (T.continuous.tendsto zVol).comp hConv⟩
  · have hZAll : ∀ᵐ y ∂μ, ∀ i, z i y = O.indicator (fun x => rowProjection ν i u x) y :=
      ae_all_iff.mpr hZ
    have hUAll : ∀ᵐ y ∂ν, ∀ i, rowProjection ν i u y = u y i :=
      ae_all_iff.mpr (rowProjection_ae u)
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ A zVol, ae_restrict_of_ae (assembleRows_ae z),
      ae_restrict_of_ae hZAll, ae_restrict_of_ae_restrict_of_subset hAO hUAll,
      ae_restrict_mem hA] with y hRest hAssembly hZy hUy hyA
    change T zVol y = u y
    rw [hRest, hAssembly]
    apply WithLp.ofLp_injective 2
    funext i
    change z i y = u y i
    rw [hZy i, indicator_of_mem (hAO hyA)]
    exact hUy i
  · intro n
    have hSAll : ∀ᵐ x ∂μ, ∀ i, s i n x = convolveRows u (κ n) x i := by
      rw [ae_all_iff]
      intro i
      exact (hS i n).trans (Eventually.of_forall (congrFun (rowConvolve_eq u (κ n) i)))
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ A (sVol n),
      ae_restrict_of_ae (assembleRows_ae (fun i => s i n)), ae_restrict_of_ae hSAll]
      with y hRest hAssembly hSy
    change T (sVol n) y = convolveRows u (κ n) y
    rw [hRest, hAssembly]
    apply WithLp.ofLp_injective 2
    exact funext hSy

/-- The same weak symmetric jets give exactly closed mollified rows on the buffered regular set. -/
theorem the_spatial_weak_symmetric_jets_have_their_actual_mollified_closed_rows :
    ExpectedWholeB2416 := by
  intro O W hO hCompact _hW hWO b hb hBuffer ν u d hSym hWeak
  let r := cutoffRadius b
  let κ := mollifier b hb
  let U (n : ℕ) := convolveRows u (κ n)
  let H (n : ℕ) := convolveRows d (κ n)
  have hκ (n : ℕ) := mollifier_spec b hb n
  have hκc (n : ℕ) : HasCompactSupport (κ n) :=
    (mollifierBump b hb n).hasCompactSupport_normed (μ := (volume : Measure E3))
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (U n) ∧ ContDiff ℝ ∞ (H n) :=
    ⟨smooth_convolveRows hO hCompact u (hκ n).1 (hκc n),
      smooth_convolveRows hO hCompact d (hκ n).1 (hκc n)⟩
  refine ⟨r, κ, fun n => ⟨cutoffRadius_pos hb n, cutoffRadius_le hb n⟩, cutoffRadius_tendsto b,
    hκ, hSmooth, ?_, ?_⟩
  · intro n x hx i j
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    let f := rowProjection ν j u
    let g := rowProjection ν (i,j) d
    have hWeakScalar (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
        (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
        (∫ y, f y * fderiv ℝ φ y (basis i) ∂ν) = -(∫ y, g y * φ y ∂ν) := by
      have hLeft : (∫ y, f y * fderiv ℝ φ y (basis i) ∂ν) =
          ∫ y, u y j * fderiv ℝ φ y (basis i) ∂ν :=
        integral_congr_ae ((rowProjection_ae u j).mono fun y hy =>
          congrArg (· * fderiv ℝ φ y (basis i)) hy)
      have hRight : (∫ y, g y * φ y ∂ν) = ∫ y, d y (i,j) * φ y ∂ν :=
        integral_congr_ae ((rowProjection_ae d (i,j)).mono fun y hy => congrArg (· * φ y) hy)
      rw [hLeft, hRight]
      exact hWeak φ hφ hφc hφO i j
    have hInside : tsupport (fun y => κ n (x - y)) ⊆ O :=
      reflected_tsupport_subset (hκ n).2.2.1 (cutoffRadius_le hb n) x (hBuffer x hx)
    have hDerivative := (the_spatial_restricted_lp_has_its_actual_convolution_derivatives
      O hO hCompact f (κ n) (hκ n).1 (hκc n)).2.2 i g hWeakScalar x hInside
    change fderiv ℝ (fun z => ∫ y, rowProjection ν j u y * κ n (z - y) ∂ν) x (basis i) =
      ∫ y, rowProjection ν (i,j) d y * κ n (x - y) ∂ν at hDerivative
    have hH : (∫ y, rowProjection ν (i,j) d y * κ n (x - y) ∂ν) = H n x (i,j) :=
      congrFun (rowConvolve_eq d (κ n) (i,j)) x
    rw [rowConvolve_eq u (κ n) j, hH] at hDerivative
    refine ⟨hDerivative, ?_⟩
    change (∫ y, d y (i,j) * κ n (x - y) ∂ν) = ∫ y, d y (j,i) * κ n (x - y) ∂ν
    exact integral_congr_ae (hSym.mono fun y hy => congrArg (· * κ n (x - y)) (hy i j))
  · intro A hA hAW νA
    have hAO : A ⊆ O := hAW.trans hWO
    obtain ⟨uA, sU, huA, hsU, hLimU⟩ := vector_mollifier_limit hO hCompact u r κ
      (cutoffRadius_pos hb) (cutoffRadius_tendsto b) (fun n => (hκ n).1)
      (fun n => (hκ n).2.1) (fun n => (hκ n).2.2.1) (fun n => (hκ n).2.2.2) hA hAO
    obtain ⟨dA, sH, hdA, hsH, hLimH⟩ := vector_mollifier_limit hO hCompact d r κ
      (cutoffRadius_pos hb) (cutoffRadius_tendsto b) (fun n => (hκ n).1)
      (fun n => (hκ n).2.1) (fun n => (hκ n).2.2.1) (fun n => (hκ n).2.2.2) hA hAO
    exact ⟨uA, dA, sU, sH, huA, hdA, fun n => ⟨hsU n, hsH n⟩, hLimU, hLimH⟩

end KnotHolonomy.ProofExecution20261113.SpatialWeakSymmetricJetsHaveTheirActualMollifiedClosedRows
