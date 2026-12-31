import KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff BigOperators ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate

def ExpectedWholeB2369 : Prop :=
  ∀ (K : Representative) (c : Circle) (R : ℝ), 0 < R →
    let E := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let Z := WithLp 2 (E × ℝ)
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let W := tubeArclengthSpatialRegion K c R
    let μ := (volume : Measure E)
    let ν := μ.restrict W
    let jet := fun (α : E → E →L[ℝ] ℝ) (x : E) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ α x (b ij.1) (b ij.2)) : V)
    let rows := fun u : V =>
      (WithLp.toLp 2
        ((WithLp.toLp 2 (![u (1,2)-u (2,1),u (2,0)-u (0,2),u (0,1)-u (1,0)] : Fin 3 → ℝ) : E),
          -(∑ i : Fin 3, u (i,i))) : Z)
    ∀ (α : E → E →L[ℝ] ℝ) (χ : E → ℝ) (C : Set E),
      ContDiffOn ℝ ∞ α W → ContDiff ℝ ∞ χ → IsCompact C → C ⊆ W →
      (∀ x ∉ C, χ x = 0) →
      let u := fun x => (WithLp.toLp 2 (fun i : Fin 3 => α x (b i)) : E)
      let F := fun x => rows (jet α x)
      ∀ (hu : MemLp u 2 ν) (hj : MemLp (jet α) 2 ν)
        (A B : ℝ), 0 ≤ A → 0 ≤ B →
        (∀ x ∈ W, |χ x| ≤ A ∧ ‖fderiv ℝ χ x‖ ≤ B) →
        let a := fun i : Fin 3 => fun x => χ x * α x (b i)
        let J := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
          fderiv ℝ (a ij.2) x (b ij.1)) : V)
        let corr := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
          fderiv ℝ χ x (b ij.1) * α x (b ij.2)) : V)
        (∀ i, ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i)) ∧
        (∀ x ∈ W, J x = χ x • jet α x + corr x) ∧
        (∀ x ∉ W, J x = 0) ∧
        ∃ (hJ : MemLp J 2 μ) (hF : MemLp F 2 ν),
          ‖hJ.toLp J‖ ≤ A * ‖hF.toLp F‖ + 4 * B * ‖hu.toLp u‖ ∧
          ∀ (U : Set E), IsOpen U → ∀ hUW : U ⊆ W, (∀ x ∈ U, χ x = 1) →
            (∀ x ∈ U, J x = jet α x) ∧
            let hU := hj.mono_measure (Measure.restrict_mono hUW le_rfl)
            ‖hU.toLp (jet α)‖ ≤ A * ‖hF.toLp F‖ + 4 * B * ‖hu.toLp u‖

set_option backward.isDefEq.respectTransparency false

open OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
  (the_same_original_end_flat_scalar_curl_div_controls_its_actual_first_jet)
open private norm_toLp_norm from
  KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Jet3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Rows3 := WithLp 2 (E3 × ℝ)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ

private def curlRows : Jet3 →L[ℝ] E3 :=
  let coordinate (ij : Fin 3 × Fin 3) : Jet3 →L[ℝ] ℝ := EuclideanSpace.proj ij
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      (![coordinate (1,2) - coordinate (2,1), coordinate (2,0) - coordinate (0,2),
        coordinate (0,1) - coordinate (1,0)] : Fin 3 → Jet3 →L[ℝ] ℝ))

private def divRow : Jet3 →L[ℝ] ℝ :=
  -∑ i : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) (i,i)

private def spatialRows : Jet3 →L[ℝ] Rows3 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (curlRows.prod divRow)

private theorem curlRows_apply (v : Jet3) (i : Fin 3) :
    curlRows v i = (![v (1,2)-v (2,1),v (2,0)-v (0,2),v (0,1)-v (1,0)] : Fin 3 → ℝ) i := by
  fin_cases i <;> rfl

private theorem divRow_apply (v : Jet3) : divRow v = -(∑ i : Fin 3, v (i,i)) := by
  simp only [divRow, _root_.neg_apply, _root_.sum_apply]
  rfl

private theorem spatialRows_apply (v : Jet3) :
    spatialRows v = (WithLp.toLp 2
      ((WithLp.toLp 2 (![v (1,2)-v (2,1),v (2,0)-v (0,2),v (0,1)-v (1,0)] : Fin 3 → ℝ) : E3),
        -(∑ i : Fin 3, v (i,i))) : Rows3) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    exact curlRows_apply v
  · exact divRow_apply v

private theorem spatialRows_norm_le (v : Jet3) : ‖spatialRows v‖ ≤ 4 * ‖v‖ := by
  have hCurl :
      (v (1,2) - v (2,1)) ^ 2 + (v (2,0) - v (0,2)) ^ 2 + (v (0,1) - v (1,0)) ^ 2 ≤
        2 * ((v (1,2)) ^ 2 + (v (2,1)) ^ 2 + (v (2,0)) ^ 2 +
          (v (0,2)) ^ 2 + (v (0,1)) ^ 2 + (v (1,0)) ^ 2) := by
    nlinarith only [sq_nonneg (v (1,2) + v (2,1)), sq_nonneg (v (2,0) + v (0,2)),
      sq_nonneg (v (0,1) + v (1,0))]
  have hDiv : (-(v (0,0) + v (1,1) + v (2,2))) ^ 2 ≤
      3 * ((v (0,0)) ^ 2 + (v (1,1)) ^ 2 + (v (2,2)) ^ 2) := by
    nlinarith only [sq_nonneg (v (0,0) - v (1,1)), sq_nonneg (v (0,0) - v (2,2)),
      sq_nonneg (v (1,1) - v (2,2))]
  have hSq : ‖spatialRows v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖curlRows v‖ ^ 2 + ‖divRow v‖ ^ 2 ≤ _
    simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq, divRow_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, curlRows_apply]
    change (v (1,2) - v (2,1)) ^ 2 + (v (2,0) - v (0,2)) ^ 2 + (v (0,1) - v (1,0)) ^ 2 +
      (-(v (0,0) + v (1,1) + v (2,2))) ^ 2 ≤
      4 * (((v (0,0)) ^ 2 + (v (0,1)) ^ 2 + (v (0,2)) ^ 2) +
        ((v (1,0)) ^ 2 + (v (1,1)) ^ 2 + (v (1,2)) ^ 2) +
        ((v (2,0)) ^ 2 + (v (2,1)) ^ 2 + (v (2,2)) ^ 2))
    nlinarith only [hCurl, hDiv, sq_nonneg (v (0,0)), sq_nonneg (v (0,1)), sq_nonneg (v (0,2)),
      sq_nonneg (v (1,0)), sq_nonneg (v (1,1)), sq_nonneg (v (1,2)),
      sq_nonneg (v (2,0)), sq_nonneg (v (2,1)), sq_nonneg (v (2,2))]
  have hnorm : ‖spatialRows v‖ ≤ 2 * ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith only [hSq])
  exact hnorm.trans (by linarith only [norm_nonneg v])

private theorem dual_coordinate_norm_le (d : E3 →L[ℝ] ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin 3 => d (basis3 i)) : E3)‖ ≤ ‖d‖ := by
  let v : E3 := WithLp.toLp 2 (fun i : Fin 3 => d (basis3 i))
  have hv : (∑ i : Fin 3, v i • basis3 i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using basis3.sum_repr v
  have hValue : d v = ‖v‖ ^ 2 := by
    calc
      d v = d (∑ i : Fin 3, v i • basis3 i) := congrArg d hv.symm
      _ = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun i _ => by change d (basis3 i) * d (basis3 i) = _; ring)
  have hBound : ‖v‖ ^ 2 ≤ ‖d‖ * ‖v‖ := by
    have hh := d.le_opNorm v
    rwa [Real.norm_eq_abs, hValue, abs_of_nonneg (sq_nonneg ‖v‖)] at hh
  change ‖v‖ ≤ ‖d‖
  by_cases hp : 0 < ‖v‖
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hBound) hp
  · have hz : ‖v‖ = 0 := le_antisymm (le_of_not_gt hp) (norm_nonneg _)
    rw [hz]
    exact norm_nonneg _

private theorem outer_row_norm (d : E3 →L[ℝ] ℝ) (u : E3) :
    ‖(WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d (basis3 ij.1) * u ij.2) : Jet3)‖ ≤ ‖d‖ * ‖u‖ := by
  let v : E3 := WithLp.toLp 2 (fun i : Fin 3 => d (basis3 i))
  have hEq : ‖(WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => d (basis3 ij.1) * u ij.2) : Jet3)‖ ^ 2 =
      (‖v‖ * ‖u‖) ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, mul_pow]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hNorm := (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hEq
  rw [hNorm]
  exact mul_le_mul_of_nonneg_right (dual_coordinate_norm_le d) (norm_nonneg _)

private theorem coefficient_fderiv {α : E3 → E3 →L[ℝ] ℝ} {x v w : E3}
    (hα : DifferentiableAt ℝ α x) : fderiv ℝ (fun q => α q w) x v = fderiv ℝ α x v w := by
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have h := (ev.hasFDerivAt.comp x hα.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

private theorem l2_additive_majorant {X Y Z T : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedAddCommGroup T] {ν : Measure X}
    {F : X → Y} {u : X → Z} {Q : X → T} (hF : MemLp F 2 ν) (hu : MemLp u 2 ν) (hQ : MemLp Q 2 ν)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ᵐ x ∂ν, ‖Q x‖ ≤ A * ‖F x‖ + D * ‖u x‖) :
    ‖hQ.toLp Q‖ ≤ A * ‖hF.toLp F‖ + D * ‖hu.toLp u‖ := by
  let fMag := fun x : X => ‖F x‖
  let uMag := fun x : X => ‖u x‖
  let hFM : MemLp fMag 2 ν := hF.norm
  let huM : MemLp uMag 2 ν := hu.norm
  let hFWeight : MemLp (A • fMag) 2 ν := hFM.const_smul A
  let huWeight : MemLp (D • uMag) 2 ν := huM.const_smul D
  let hMajor := hFWeight.add huWeight
  calc
    ‖hQ.toLp Q‖ ≤ ‖hMajor.toLp (A • fMag + D • uMag)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono hMajor.eLpNorm_ne_top
        (eLpNorm_mono_ae_real hQ.aestronglyMeasurable h)
    _ = ‖A • hFM.toLp fMag + D • huM.toLp uMag‖ := by
      rw [MemLp.toLp_add hFWeight huWeight,
        show hFWeight.toLp _ = A • hFM.toLp _ from MemLp.toLp_const_smul _ hFM,
        show huWeight.toLp _ = D • huM.toLp _ from MemLp.toLp_const_smul _ huM]
    _ ≤ ‖A • hFM.toLp fMag‖ + ‖D • huM.toLp uMag‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, norm_toLp_norm hF, norm_toLp_norm hu, Real.norm_of_nonneg hA,
        Real.norm_of_nonneg hD]

set_option maxHeartbeats 4500000 in
theorem the_same_original_end_axis_arclength_cutoff_has_its_actual_flat_graph_estimate :
    ExpectedWholeB2369 := by
  intro K c R hR E V Z b W μ ν jet rows α χ C hα hχ hC hCW hχZero u F hu hj A B hA hB hSize a J corr
  have hW : IsOpen W := tubeArclengthSpatialRegion_isOpen K c R
  have hZero (i : Fin 3) (x : E) (hx : x ∉ C) : a i x = 0 := by
    change χ x * α x (b i) = 0
    rw [hχZero x hx, zero_mul]
  have hZeroNear (i : Fin 3) (x : E) (hx : x ∉ C) : a i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hZero i y hy
  have hCoef (i : Fin 3) : ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i) := by
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.intro hC (hZero i)⟩
    intro x
    by_cases hx : x ∈ W
    · have hSmoothOn : ContDiffOn ℝ ∞ (a i) W :=
        hχ.contDiffOn.mul (hα.clm_apply contDiffOn_const)
      exact (hSmoothOn x hx).contDiffAt (hW.mem_nhds hx)
    · have hConst : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x := contDiffAt_const
      exact hConst.congr_of_eventuallyEq (hZeroNear i x (fun h => hx (hCW h)))
  have hProduct (x : E) (hx : x ∈ W) : J x = χ x • jet α x + corr x := by
    apply PiLp.ext
    intro ij
    have hDα : DifferentiableAt ℝ α x :=
      ((hα x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hDχ : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
    have hEval : DifferentiableAt ℝ (fun y => α y (b ij.2)) x :=
      hDα.clm_apply (differentiableAt_const (b ij.2))
    change fderiv ℝ (fun y => χ y * α y (b ij.2)) x (b ij.1) =
      χ x * fderiv ℝ α x (b ij.1) (b ij.2) + fderiv ℝ χ x (b ij.1) * α x (b ij.2)
    rw [fderiv_fun_mul hDχ hEval, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, coefficient_fderiv hDα]
    ring
  have hOutside (x : E) (hx : x ∉ W) : J x = 0 := by
    apply PiLp.ext
    intro ij
    change fderiv ℝ (a ij.2) x (b ij.1) = 0
    rw [(hZeroNear ij.2 x (fun h => hx (hCW h))).fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  refine ⟨hCoef, hProduct, hOutside, ?_⟩
  let Q (x : E) : Z := rows (J x)
  obtain ⟨_, hJ, hQParent, hEnergy, _⟩ :=
    the_same_original_end_flat_scalar_curl_div_controls_its_actual_first_jet a hCoef
  have hQ : MemLp Q 2 μ := hQParent
  have hJμ : MemLp J 2 μ := hJ
  have hEnergyEq : ‖hJμ.toLp J‖ = ‖hQ.toLp Q‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEnergy.symm
  have hRows (v : V) : rows v = spatialRows v := (spatialRows_apply v).symm
  have hFAE : AEStronglyMeasurable F ν := by
    have h : F = spatialRows ∘ jet α := funext fun x => hRows (jet α x)
    rw [h]
    exact spatialRows.continuous.comp_aestronglyMeasurable hj.aestronglyMeasurable
  have hF : MemLp F 2 ν := MemLp.of_le_mul hj hFAE (Filter.Eventually.of_forall (fun x => by
    change ‖rows (jet α x)‖ ≤ 4 * ‖jet α x‖
    rw [hRows]
    exact spatialRows_norm_le _))
  have hQν : MemLp Q 2 ν := MemLp.restrict W hQ
  have hQSupport : Q.support ⊆ W := Function.support_subset_iff'.mpr (fun x hx => by
    change rows (J x) = 0
    rw [hOutside x hx, hRows, map_zero])
  have hQNorm : ‖hQ.toLp Q‖ = ‖hQν.toLp Q‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_restrict_eq_of_support_subset hQ.aestronglyMeasurable hQSupport]
  have hMajor : ∀ᵐ x ∂ν, ‖Q x‖ ≤ A * ‖F x‖ + (4 * B) * ‖u x‖ := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    have hCorr : ‖corr x‖ ≤ B * ‖u x‖ :=
      (outer_row_norm (fderiv ℝ χ x) (u x)).trans
        (mul_le_mul_of_nonneg_right (hSize x hx).2 (norm_nonneg _))
    have hTerm : ‖χ x • F x‖ ≤ A * ‖F x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hSize x hx).1 (norm_nonneg _)
    have hEq : Q x = χ x • F x + spatialRows (corr x) := by
      change rows (J x) = χ x • rows (jet α x) + _
      rw [hRows, hRows, hProduct x hx, map_add, map_smul]
    calc
      ‖Q x‖ = ‖χ x • F x + spatialRows (corr x)‖ := congrArg norm hEq
      _ ≤ ‖χ x • F x‖ + ‖spatialRows (corr x)‖ := norm_add_le _ _
      _ ≤ A * ‖F x‖ + (4 * B) * ‖u x‖ := by
        apply add_le_add hTerm
        calc
          ‖spatialRows (corr x)‖ ≤ 4 * ‖corr x‖ := spatialRows_norm_le _
          _ ≤ 4 * (B * ‖u x‖) := mul_le_mul_of_nonneg_left hCorr (by norm_num)
          _ = _ := by ring
  have hBound : ‖hJμ.toLp J‖ ≤ A * ‖hF.toLp F‖ + 4 * B * ‖hu.toLp u‖ :=
    (hEnergyEq.trans hQNorm).le.trans
      (l2_additive_majorant hF hu hQν hA (mul_nonneg (by norm_num) hB) hMajor)
  refine ⟨hJμ, hF, hBound, ?_⟩
  intro U hUOpen hUW hOne
  have hPlateau (x : E) (hx : x ∈ U) : J x = jet α x := by
    have hχOne : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hUOpen.mem_nhds hx] with y hy
      exact hOne y hy
    have hDχ : fderiv ℝ χ x = 0 := by
      rw [hχOne.fderiv_eq, fderiv_const_apply]
    have hCorr : corr x = 0 := by
      apply PiLp.ext
      intro ij
      change fderiv ℝ χ x (b ij.1) * α x (b ij.2) = 0
      rw [hDχ, _root_.zero_apply, zero_mul]
    rw [hProduct x (hUW hx), hOne x hx, one_smul, hCorr, add_zero]
  refine ⟨hPlateau, ?_⟩
  intro hU
  have hSame : J =ᵐ[μ.restrict U] jet α := (ae_restrict_mem hUOpen.measurableSet).mono hPlateau
  have hUbound : ‖hU.toLp (jet α)‖ ≤ ‖hJμ.toLp J‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, ← eLpNorm_congr_ae hSame]
    exact ENNReal.toReal_mono hJμ.eLpNorm_ne_top (eLpNorm_mono_measure J Measure.restrict_le_self)
  exact hUbound.trans hBound

end KnotHolonomy.ProofExecution20261113.OriginalEndAxisArclengthCutoffHasItsActualFlatGraphEstimate
