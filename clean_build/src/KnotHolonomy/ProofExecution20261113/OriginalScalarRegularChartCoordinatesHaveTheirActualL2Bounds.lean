import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

noncomputable section
open Set Function Manifold Bundle Filter MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartCoordinatesHaveTheirActualL2Bounds
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2330 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let E := Model 4;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4));
  S.GeometryConditions →
  ∀ p : P,
    let chart := extChartAt (𝓡 4) p;
    let x₀ := chart p;
    let localFrame := fun (i : Fin 4) (q : P) => LocalMetricFrame.frameField g p i q;
    let sign := if 0 < ASDGeometry.orientationForm G p (fun i => localFrame i p)
        then (1 : ℝ) else -1;
    let e' := fun (i : Fin 4) (q : P) => (if i = 0 then sign else (1 : ℝ)) • localFrame i q;
    let ρ := AdjointCoordinateDensity.density G g p;
    let V := (volume : Measure E);
    ∃ (A₀ : E ≃L[ℝ] E) (U : Set E) (Wphys : Set M) (ρaff : E → ℝ),
      let z := fun y : E => A₀ y + x₀;
      let W := z ⁻¹' U;
      let point := fun y : E => chart.symm (z y);
      let μc := (V.withDensity (fun y => ENNReal.ofReal (ρaff y))).restrict W;
      IsOpen U ∧ x₀ ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ chart.target ∧
      IsOpen W ∧ IsOpen Wphys ∧ p.val ∈ Wphys ∧
      Wphys = (fun y : E => (point y).val) '' W ∧
      Measurable ρaff ∧ ContinuousOn ρaff W ∧
      (∀ y ∈ W, ρaff y = |LinearMap.det (A₀ : E →ₗ[ℝ] E)| * ρ (z y) ∧ 0 < ρaff y) ∧
      ∀ Q : Set M, IsCompact Q → Q ⊆ Wphys →
        let L := W ∩ (fun y : E => (point y).val) ⁻¹' Q;
        IsCompact L ∧ L ⊆ W ∧
        ∃ c : ℝ, 0 < c ∧
        ∀ β : F,
          CovariantSobolev.SmoothTensor ℝ (tensor β) →
          (∀ q : P, ASDGeometry.hodgeAt G g q (β q) = β q) →
          (∀ q : P, q.val ∉ Q → β q = 0) →
          ∀ (h₀ : MemLp (readZero β) 2 μ) (h₁ : MemLp (readOne β) 2 μ),
            ∃ f : Fin 6 → E → ℝ,
              (∀ i : Fin 6, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ L ∧
                ∀ y ∈ W, f i y =
                  β (point y) ![e' (ASDGeometry.pairFirst i) (point y),
                    e' (ASDGeometry.pairSecond i) (point y)]) ∧
              let derivative := fun (i : Fin 6) (k : Fin 4) (y : E) => fderiv ℝ (f i) y (b k);
              (∀ (i : Fin 6) (k : Fin 4), tsupport (derivative i k) ⊆ L) ∧
              ∃ (hf : ∀ i : Fin 6, MemLp (f i) 2 V)
                (hd : ∀ (i : Fin 6) (k : Fin 4), MemLp (derivative i k) 2 V)
                (hw : ∀ i : Fin 6, MemLp (f i) 2 μc),
                (∀ i : Fin 6, ‖(hf i).toLp (f i)‖ +
                  (∑ k : Fin 4, ‖(hd i k).toLp (derivative i k)‖) + ‖(hw i).toLp (f i)‖ ≤
                  c * (‖h₀.toLp (readZero β)‖ + ‖h₁.toLp (readOne β)‖)) ∧
                ‖h₀.toLp (readZero β)‖ ^ 2 = ∑ i : Fin 6, ‖(hw i).toLp (f i)‖ ^ 2


open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open private chart_image_is_cell normalized_cell_measure pairSquare orderedSquare
  pair_entry_square_le same_physical_energies_in_local_axes
  from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
open private compact_density_lower_bound norm_volume_le
  from KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

private abbrev Four := Model 4

private theorem basis_evaluation_bounds_opNorm (D : Four →L[ℝ] ℝ) :
    ‖D‖ ≤ ∑ i : Fin 4, |D (EuclideanSpace.basisFun (Fin 4) ℝ i)| := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  apply D.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro v
  have hv : (∑ i : Fin 4, v i • b i) = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  have hD : D v = ∑ i : Fin 4, v i * D (b i) := by
    calc
      _ = D (∑ i : Fin 4, v i • b i) := congrArg D hv.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hD]
  calc
    _ ≤ ∑ i : Fin 4, |v i * D (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, |D (b i)| * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    _ = _ := (Finset.sum_mul ..).symm

private theorem opNorm_of_near_identity_directions (D : Four →L[ℝ] ℝ)
    (B : Four →L[ℝ] Four) (hB : ‖B - ContinuousLinearMap.id ℝ Four‖ ≤ 1 / 2) :
    ‖D‖ ≤ 2 * ∑ k : Fin 4, |D (B (EuclideanSpace.basisFun (Fin 4) ℝ k))| := by
  let R := D.comp (B - ContinuousLinearMap.id ℝ Four)
  have hD : D = D.comp B - R := by
    ext v
    simp [R]
  have hR : ‖R‖ ≤ ‖D‖ / 2 :=
    (D.opNorm_comp_le _).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hB) (norm_nonneg D))
  have hTriangle : ‖D‖ ≤ ‖D.comp B‖ + ‖R‖ := by
    calc
      ‖D‖ = ‖D.comp B - R‖ := congrArg norm hD
      _ ≤ _ := norm_sub_le _ _
  have hBasis := basis_evaluation_bounds_opNorm (D.comp B)
  simp only [ContinuousLinearMap.comp_apply] at hBasis
  linarith only [hTriangle, hR, hBasis]

private theorem one_coordinate_derivative_bound
    (D : Four →L[ℝ] ℝ) (B : Four →L[ℝ] Four)
    (hB : ‖B - ContinuousLinearMap.id ℝ Four‖ ≤ 1 / 2)
    (form : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (jet : Fin 4 → ℝ) (i j : Fin 4) (P₀ P₁ L : ℝ)
    (hL : 0 ≤ L)
    (hf : ∀ a d, |form a d| ≤ 2 * P₀)
    (hΓ : ∀ a d k, |Γ a d k| ≤ L) (hJet : ∀ k, |jet k| ≤ P₁)
    (hRow : ∀ k, jet k =
      D (B (EuclideanSpace.basisFun (Fin 4) ℝ k)) -
        ∑ l : Fin 4, (Γ k i l * form l j + Γ k j l * form i l)) :
    ‖D‖ ≤ 8 * P₁ + 128 * L * P₀ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hDirection (k : Fin 4) : |D (B (b k))| ≤ P₁ + 16 * L * P₀ := by
    let corr := fun l : Fin 4 => Γ k i l * form l j + Γ k j l * form i l
    have hcor : |∑ l : Fin 4, corr l| ≤ 16 * L * P₀ := by
      calc
        _ ≤ ∑ l : Fin 4, |corr l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin 4, (L * (2 * P₀) + L * (2 * P₀)) := by
          refine Finset.sum_le_sum fun l _ => ?_
          change |Γ k i l * form l j + Γ k j l * form i l| ≤ _
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (hΓ k i l) (hf l j) (abs_nonneg _) hL
          · rw [abs_mul]
            exact mul_le_mul (hΓ k j l) (hf i l) (abs_nonneg _) hL
        _ = _ := by simp [nsmul_eq_mul]; ring
    have h := hRow k
    change jet k = D (B (b k)) - ∑ l : Fin 4, corr l at h
    rw [show D (B (b k)) = jet k + ∑ l : Fin 4, corr l by linarith only [h]]
    exact (abs_add_le _ _).trans (add_le_add (hJet k) hcor)
  calc
    _ ≤ 2 * ∑ k : Fin 4, |D (B (b k))| := opNorm_of_near_identity_directions D B hB
    _ ≤ 2 * ∑ _k : Fin 4, (P₁ + 16 * L * P₀) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hDirection k) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem norm_of_two_memLp_rows
    {X Z Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedAddCommGroup Y]
    {μ : Measure X} {f : X → ℝ} {z : X → Z} {a : X → Y}
    (hf : AEStronglyMeasurable f μ) (hz : MemLp z 2 μ) (ha : MemLp a 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (‖z x‖ + ‖a x‖)) :
    ∃ H : MemLp f 2 μ, ‖H.toLp f‖ ≤ C * (‖hz.toLp z‖ + ‖ha.toLp a‖) := by
  let h₀ := hz.norm
  let h₁ := ha.norm
  let hSum := h₀.add h₁
  let hMajor := hSum.const_smul C
  have hMem : MemLp f 2 μ := hMajor.mono' hf h
  have hn₀ : ‖h₀.toLp (fun x => ‖z x‖)‖ = ‖hz.toLp z‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hz.aestronglyMeasurable]
  have hn₁ : ‖h₁.toLp (fun x => ‖a x‖)‖ = ‖ha.toLp a‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ ha.aestronglyMeasurable]
  refine ⟨hMem, ?_⟩
  calc
    _ ≤ ‖hMajor.toLp (C • ((fun x => ‖z x‖) + (fun x => ‖a x‖)))‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono hMajor.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h)
    _ = C * ‖h₀.toLp (fun x => ‖z x‖) + h₁.toLp (fun x => ‖a x‖)‖ := by
      rw [show hMajor.toLp _ = C • hSum.toLp _ from MemLp.toLp_const_smul C hSum,
        show hSum.toLp _ = h₀.toLp _ + h₁.toLp _ from MemLp.toLp_add h₀ h₁]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    _ ≤ _ := by
      rw [← hn₀, ← hn₁]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC

private theorem integral_norm_sq_eq_toLp_norm_sq
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {v : X → H} (hv : MemLp v 2 μ) :
    (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖hv.toLp v‖ ^ 2 := by
  let a := hv.toLp v
  calc
    _ = ∫ x, ‖a x‖ ^ 2 ∂μ := integral_congr_ae (hv.coeFn_toLp.symm.mono
      fun x hx => congrArg (fun y : H => ‖y‖ ^ 2) hx)
    _ = ∫ x, inner ℝ (a x) (a x) ∂μ := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ a a := (L2.inner_def a a).symm
    _ = _ := real_inner_self_eq_norm_sq a

private theorem native_pullback_norm_le
    {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup H]
    {μ : Measure X} {ν : Measure Y} {s : Set Y} {τ : X → Y}
    (hτ : MeasurePreserving τ μ (ν.restrict s)) {v : Y → H} (hv : MemLp v 2 ν) :
    let hp := (MemLp.mono_measure Measure.restrict_le_self hv).comp_measurePreserving hτ
    ‖hp.toLp (v ∘ τ)‖ ≤ ‖hv.toLp v‖ := by
  intro hp
  rw [Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_comp_measurePreserving (hv.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hτ]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_measure v Measure.restrict_le_self)


/-- The original regular affine chart has compact supported scalar coordinate
rows with exact weighted readout and controlled ordinary first partials. -/
theorem the_same_original_scalar_regular_chart_coordinates_have_their_actual_l2_bounds :
    ExpectedWholeB2330.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ E F Dref b e tensor readZero readOne hGeom p chart x₀ localFrame sign e' ρ V
  obtain ⟨A, A₀, _, _, _, _, hOrtho, hVolume, hSmall⟩ :=
    OriginalScalarRegularCellHasItsActualCodifferentialDefect.the_original_scalar_regular_cell_has_its_actual_codifferential_defect
      S hGeom p
  obtain ⟨U, lo, _, Γbound, hU, hCenter, hCompact, hTarget, hlo, _, hΓbound, hρ, hΓ,
    hNear, _, _, hCore⟩ := hSmall (1 / 2) (by norm_num)
  have hUtarget : U ⊆ chart.target := subset_closure.trans hTarget
  let native := chart.symm '' U
  obtain ⟨hNativeOpen, hpNative, _, hNativeClosure⟩ :=
    chart_image_is_cell p U hU hCenter hCompact hTarget
  let toAmbient (q : P) : M := q.val
  have hEmbedding : Topology.IsOpenEmbedding toAmbient :=
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  let Wphys := toAmbient '' native
  have hWphys : IsOpen Wphys := hEmbedding.isOpenMap _ hNativeOpen
  have hpWphys : p.val ∈ Wphys := ⟨p, hpNative, rfl⟩
  let aff := actualAffineCoordinateEquiv x₀ A₀
  let z (y : E) := A₀ y + x₀
  have hAff (y : E) : aff y = z y := add_comm _ _
  let W := z ⁻¹' U
  let point (y : E) := chart.symm (z y)
  have hWaff : W = aff ⁻¹' U := by
    rw [show (aff : E → E) = z from funext hAff]
  have hWOpen : IsOpen W := by
    rw [hWaff]
    exact hU.preimage aff.continuous
  have hPointImage : point '' W = native := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨z y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h := (hAff (aff.symm x)).symm.trans (aff.apply_symm_apply x)
      refine ⟨aff.symm x, ?_, ?_⟩
      · change z (aff.symm x) ∈ U
        rwa [h]
      · change chart.symm (z (aff.symm x)) = chart.symm x
        rw [h]
  have hWphysImage : Wphys = (fun y : E => (point y).val) '' W := by
    calc
      _ = toAmbient '' (point '' W) :=
        congrArg (fun s : Set P => toAmbient '' s) hPointImage.symm
      _ = _ := by rw [Set.image_image]
  let jac := |LinearMap.det A₀.toLinearEquiv.toLinearMap|
  have hJac : 0 < jac := abs_pos.mpr A₀.toLinearEquiv.isUnit_det'.ne_zero
  let ρaff := (aff ⁻¹' U).piecewise (fun y => jac * ρ (aff y)) (fun _ => jac * lo)
  have hAffOpen : IsOpen (aff ⁻¹' U) := hU.preimage aff.continuous
  have hDensityOn : ContinuousOn (fun y : E => jac * ρ (aff y)) (aff ⁻¹' U) :=
    continuousOn_const.mul ((AdjointCoordinateDensity.density_contDiffOn g p).continuousOn.comp
      aff.continuous.continuousOn (fun _ hy => hUtarget hy))
  have hρMeas : Measurable ρaff :=
    hDensityOn.measurable_piecewise continuousOn_const hAffOpen.measurableSet
  have hρCont : ContinuousOn ρaff W := by
    rw [hWaff]
    exact hDensityOn.congr fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have hρValue (y : E) (hy : y ∈ W) :
      ρaff y = jac * ρ (z y) ∧ 0 < ρaff y := by
    have hy' : y ∈ aff ⁻¹' U := hWaff ▸ hy
    rw [show ρaff y = jac * ρ (aff y) from Set.piecewise_eq_of_mem _ _ _ hy', hAff]
    exact ⟨rfl, mul_pos hJac (hlo.trans_le (hρ (z y) (subset_closure hy)).1)⟩
  let μc := (V.withDensity (fun y => ENNReal.ofReal (ρaff y))).restrict W
  let τ := (U.piecewise chart.symm (fun _ => p)) ∘ aff
  have hMP : MeasurePreserving τ μc (μ.restrict native) := by
    change MeasurePreserving τ ((V.withDensity (fun y => ENNReal.ofReal (ρaff y))).restrict W)
      (μ.restrict native)
    rw [restrict_withDensity hWOpen.measurableSet, hWaff]
    exact normalized_cell_measure p μ U A₀ ρ lo hU hUtarget hVolume
  have hAeW : ∀ᵐ y ∂μc, y ∈ W := ae_restrict_mem hWOpen.measurableSet
  have hτ (y : E) (hy : y ∈ W) : τ y = point y := by
    have hy' : aff y ∈ U := by
      change y ∈ aff ⁻¹' U
      rwa [← hWaff]
    change U.piecewise chart.symm (fun _ => p) (aff y) = chart.symm (z y)
    rw [Set.piecewise_eq_of_mem _ _ _ hy', hAff]
  refine ⟨A₀, U, Wphys, ρaff, hU, hCenter, hCompact, hTarget,
    hWOpen, hWphys, hpWphys, hWphysImage, hρMeas, hρCont, hρValue, ?_⟩
  intro Q hQ hQphys L
  let T := toAmbient ⁻¹' Q
  have hQrange : Q ⊆ range toAmbient := fun x hx => ⟨Classical.choose (hQphys hx),
    (Classical.choose_spec (hQphys hx)).2⟩
  have hTCompact : IsCompact T := hEmbedding.isInducing.isCompact_preimage' hQ hQrange
  have hTNative : T ⊆ native := by
    intro q hq
    obtain ⟨q', hq', heq⟩ := hQphys hq
    exact (Subtype.ext heq : q' = q) ▸ hq'
  have hNativeSource : native ⊆ chart.source := subset_closure.trans hNativeClosure
  have hNativeChart (q : P) (hq : q ∈ native) : chart q ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hq
    rwa [chart.right_inv (hUtarget hx)]
  let inverse (q : P) := aff.symm (chart q)
  have hImageL : inverse '' T = L := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqN := hTNative hq
      have hEq := (hAff (aff.symm (chart q))).symm.trans (aff.apply_symm_apply (chart q))
      refine ⟨?_, ?_⟩
      · change z (inverse q) ∈ U
        rw [show z (inverse q) = chart q from hEq]
        exact hNativeChart q hqN
      · change (chart.symm (z (inverse q))).val ∈ Q
        rw [show z (inverse q) = chart q from hEq, chart.left_inv (hNativeSource hqN)]
        exact hq
    · rintro ⟨hy, hyQ⟩
      refine ⟨point y, hyQ, ?_⟩
      change aff.symm (chart (chart.symm (z y))) = y
      calc
        _ = aff.symm (z y) := congrArg aff.symm (chart.right_inv (hUtarget hy))
        _ = y := by rw [← hAff y, aff.symm_apply_apply]
  have hL : IsCompact L := hImageL ▸ hTCompact.image_of_continuousOn
    (aff.symm.continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := 𝓡 4) p).mono (hTNative.trans hNativeSource)))
  have hLW : L ⊆ W := inter_subset_left
  obtain ⟨d, hd, hdρ⟩ := compact_density_lower_bound hL hLW hρCont (fun y hy => (hρValue y hy).2)
  let a := ((ENNReal.ofReal d) ^ (1 / 2 : ℝ)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  let C₀ := 10 + 128 * Γbound
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  let c := (5 * a + 1) * C₀
  have hc : 0 < c := mul_pos (by linarith only [ha]) hC₀
  refine ⟨hL, hLW, c, hc, ?_⟩
  intro β hSmooth hSelf hSupport h₀ h₁
  have hSupportT (q : P) (hq : q ∉ T) : β q = 0 := hSupport q hq
  obtain ⟨hForm, hSkew, _, _, _, _, _, hRows, _⟩ :=
    hCore β T hSmooth hSelf hTCompact hTNative hSupportT
  let form (i j : Fin 4) (y : E) :=
    if z y ∈ U then β (point y) ![e' i (point y), e' j (point y)] else 0
  let f (i : Fin 6) := form (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)
  let derivative (i : Fin 6) (k : Fin 4) (y : E) := fderiv ℝ (f i) y (b k)
  have hFormValue (y : E) (hy : y ∈ W) (i j : Fin 4) :
      form i j y = β (point y) ![e' i (point y), e' j (point y)] := ite_eq_left hy
  have hFormSupport (i j : Fin 4) : tsupport (form i j) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro y hy
    by_contra hyL
    by_cases hyW : y ∈ W
    · have hOut : (point y).val ∉ Q := fun h => hyL ⟨hyW, h⟩
      have hz : form i j y = 0 := by rw [hFormValue y hyW, hSupport (point y) hOut]; rfl
      exact hy hz
    · exact hy (ite_eq_right hyW)
  have hF (i : Fin 6) : ContDiff ℝ ∞ (f i) := (hForm _ _).1
  have hFSupp (i : Fin 6) : tsupport (f i) ⊆ L := hFormSupport _ _
  have hDF (i : Fin 6) (k : Fin 4) : Continuous (derivative i k) :=
    ((hF i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDSupp (i : Fin 6) (k : Fin 4) : tsupport (derivative i k) ⊆ L := by
    have hSubset : Function.support (derivative i k) ⊆ Function.support (fderiv ℝ (f i)) := by
      intro y hy
      contrapose! hy
      exact Function.notMem_support.mpr (by
        change fderiv ℝ (f i) y (b k) = 0
        rw [Function.notMem_support.mp hy, zero_apply])
    exact (closure_mono hSubset).trans ((tsupport_fderiv_subset ℝ).trans (hFSupp i))
  have hf (i : Fin 6) : MemLp (f i) 2 V := (hF i).continuous.memLp_of_hasCompactSupport (hForm _ _).2.1
  have hdv (i : Fin 6) (k : Fin 4) : MemLp (derivative i k) 2 V :=
    (hDF i k).memLp_of_hasCompactSupport (hL.of_isClosed_subset isClosed_closure (hDSupp i k))

  let row (y : E) (k i j : Fin 4) :=
    CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (point y)
      ![e' k (point y), e' i (point y), e' j (point y)]
  have hAxes (y : E) (hy : y ∈ W) :
      pairSquare (fun i j => form i j y) = ‖readZero β (point y)‖ ^ 2 ∧
      orderedSquare (row y) = ‖readOne β (point y)‖ ^ 2 := by
    let r := point y
    let J : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace (𝓡 4) r) ℝ :=
      FirstCovariantTensor.firstTensor ℝ g Dref (tensor β) hSmooth r
    have hJ : ⇑J = CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 r :=
      FirstCovariantTensor.firstTensor_full_value ℝ g Dref (tensor β) hSmooth r
    obtain ⟨hZero, hOne, _⟩ := same_physical_energies_in_local_axes
      g r (fun i => e' i r) (hOrtho (z y) (hUtarget hy)) (β r) J
    rw [hJ] at hOne
    constructor
    · calc
        _ = pairSquare (fun i j => β r ![e' i r, e' j r]) := by
          simp only [pairSquare, hFormValue y hy]
          rfl
        _ = pairSquare (fun i j => β r ![e r i, e r j]) := hZero.symm
        _ = _ := (EuclideanSpace.real_norm_sq_eq (readZero β r)).symm
    · calc
        _ = orderedSquare (fun i j k => J ![e' i r,e' j r,e' k r]) := by rw [hJ]
        _ = orderedSquare (fun i j k => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 r
              ![e r i,e r j,e r k]) := by rw [hJ]; exact hOne.symm
        _ = _ := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [orderedSquare, Fintype.sum_prod_type]
          rfl
  let κ (i : Fin 4) := if i = 0 then sign else (1 : ℝ)
  let Γ (i j k : Fin 4) (x : E) :=
    (κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k (chart.symm x)
  let B (y : E) := A₀.symm.toContinuousLinearMap.comp (A (z y))
  have hLocal (y : E) (hy : y ∈ W) (i : Fin 6) :
      ‖f i y‖ ≤ C₀ * (‖readZero β (point y)‖ + ‖readOne β (point y)‖) ∧
      ∀ k : Fin 4, ‖derivative i k y‖ ≤ C₀ * (‖readZero β (point y)‖ + ‖readOne β (point y)‖) := by
    let P₀ := ‖readZero β (point y)‖
    let P₁ := ‖readOne β (point y)‖
    have hP₀ : 0 ≤ P₀ := norm_nonneg _
    have hP₁ : 0 ≤ P₁ := norm_nonneg _
    obtain ⟨hZeroAxes, hOneAxes⟩ := hAxes y hy
    have hFormBound (i j : Fin 4) : |form i j y| ≤ 2 * P₀ := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      have h := pair_entry_square_le (fun i j => form i j y) (hSkew y) i j
      rw [hZeroAxes] at h
      exact h.trans (by dsimp only [P₀]; nlinarith only [sq_nonneg ‖readZero β (point y)‖])
    have hJetBound (i j k : Fin 4) : |row y i j k| ≤ P₁ := by
      apply (sq_le_sq₀ (abs_nonneg _) hP₁).mp
      rw [sq_abs]
      have h : (row y i j k) ^ 2 ≤ orderedSquare (row y) := by
        exact ((Finset.single_le_sum (fun l _ => sq_nonneg (row y i j l))
          (Finset.mem_univ k)).trans
          (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun m _ => sq_nonneg (row y i l m)))
            (Finset.mem_univ j))).trans
          (Finset.single_le_sum
            (fun l _ => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun d _ => sq_nonneg (row y l a d))))
            (Finset.mem_univ i))
      exact h.trans_eq hOneAxes
    let j := ASDGeometry.pairFirst i
    let k := ASDGeometry.pairSecond i
    have hPart : ‖fderiv ℝ (f i) y‖ ≤ 8 * P₁ + 128 * Γbound * P₀ :=
      one_coordinate_derivative_bound (fderiv ℝ (f i) y) (B y)
        (hNear (z y) (subset_closure hy)).le (fun a d => form a d y)
        (fun a d l => Γ a d l (z y)) (fun l => row y l j k) j k P₀ P₁ Γbound
        hΓbound hFormBound (hΓ (z y) (subset_closure hy)) (fun l => hJetBound l j k)
        (fun l => hRows y hy l j k)
    constructor
    · rw [Real.norm_eq_abs]
      apply (hFormBound j k).trans
      change 2 * P₀ ≤ (10 + 128 * Γbound) * (P₀ + P₁)
      nlinarith only [hP₀, hP₁, mul_nonneg hΓbound hP₀, mul_nonneg hΓbound hP₁]
    · intro d
      change ‖fderiv ℝ (f i) y (b d)‖ ≤ _
      have hOp := (fderiv ℝ (f i) y).le_opNorm (b d)
      rw [b.norm_eq_one d, mul_one] at hOp
      apply hOp.trans (hPart.trans ?_)
      change 8 * P₁ + 128 * Γbound * P₀ ≤ (10 + 128 * Γbound) * (P₀ + P₁)
      nlinarith only [hP₀, hP₁, mul_nonneg hΓbound hP₁]
  let z₀ := (readZero β) ∘ τ
  let a₁ := (readOne β) ∘ τ
  have hz₀ : MemLp z₀ 2 μc :=
    (MemLp.mono_measure Measure.restrict_le_self h₀).comp_measurePreserving hMP
  have ha₁ : MemLp a₁ 2 μc :=
    (MemLp.mono_measure Measure.restrict_le_self h₁).comp_measurePreserving hMP
  have hBounds (i : Fin 6) : ∀ᵐ y ∂μc,
      ‖f i y‖ ≤ C₀ * (‖z₀ y‖ + ‖a₁ y‖) ∧
      ∀ k : Fin 4, ‖derivative i k y‖ ≤ C₀ * (‖z₀ y‖ + ‖a₁ y‖) := by
    filter_upwards [hAeW] with y hy
    simpa only [z₀, a₁, Function.comp_apply, hτ y hy] using hLocal y hy i
  have hWeighted (i : Fin 6) :=
    norm_of_two_memLp_rows (hF i).continuous.aestronglyMeasurable hz₀ ha₁ hC₀.le
      ((hBounds i).mono fun _ h => h.1)
  choose hw hwBound using hWeighted
  have hWeightedD (i : Fin 6) (k : Fin 4) :=
    norm_of_two_memLp_rows (hDF i k).aestronglyMeasurable hz₀ ha₁ hC₀.le
      ((hBounds i).mono fun _ h => h.2 k)
  choose hwd hwdBound using hWeightedD
  let R := ‖h₀.toLp (readZero β)‖ + ‖h₁.toLp (readOne β)‖
  have hPullNorms : ‖hz₀.toLp z₀‖ + ‖ha₁.toLp a₁‖ ≤ R :=
    add_le_add (native_pullback_norm_le hMP h₀) (native_pullback_norm_le hMP h₁)
  have hWeightLe (f : E → ℝ) (h : MemLp f 2 μc)
      (hf : ‖h.toLp f‖ ≤ C₀ * (‖hz₀.toLp z₀‖ + ‖ha₁.toLp a₁‖)) :
      ‖h.toLp f‖ ≤ C₀ * R :=
    hf.trans (mul_le_mul_of_nonneg_left hPullNorms hC₀.le)
  have hVolumeLe (f : E → ℝ) (hV : MemLp f 2 V) (hW : MemLp f 2 μc)
      (hs : tsupport f ⊆ L) (hf : ‖hW.toLp f‖ ≤ C₀ * R) :
      ‖hV.toLp f‖ ≤ a * (C₀ * R) :=
    (norm_volume_le hWOpen hρMeas hLW hd.le hdρ hV (subset_closure.trans hs) hW).trans
      (mul_le_mul_of_nonneg_left hf ha)
  refine ⟨f, fun i => ⟨hF i, hFSupp i, fun y hy => hFormValue y hy _ _⟩,
    hDSupp, hf, hdv, hw, ?_, ?_⟩
  · intro i
    have hV := hVolumeLe (f i) (hf i) (hw i) (hFSupp i)
      (hWeightLe (f i) (hw i) (hwBound i))
    have hDV (k : Fin 4) := hVolumeLe (derivative i k) (hdv i k) (hwd i k) (hDSupp i k)
      (hWeightLe (derivative i k) (hwd i k) (hwdBound i k))
    have hDSum : (∑ k : Fin 4, ‖(hdv i k).toLp (derivative i k)‖) ≤ 4 * (a * (C₀ * R)) := by
      calc
        _ ≤ ∑ _k : Fin 4, a * (C₀ * R) := Finset.sum_le_sum fun k _ => hDV k
        _ = _ := by simp
    calc
      _ ≤ a * (C₀ * R) + 4 * (a * (C₀ * R)) + C₀ * R :=
        add_le_add (add_le_add hV hDSum) (hWeightLe (f i) (hw i) (hwBound i))
      _ = c * R := by dsimp only [c]; ring
  · have hOutside (q : P) (hq : q ∉ native) : ‖readZero β q‖ ^ 2 = 0 := by
      have hqT : q ∉ T := fun h => hq (hTNative h)
      have hq₀ : readZero β q = 0 := by
        apply PiLp.ext
        intro i
        change β q ![e q (ASDGeometry.pairFirst i), e q (ASDGeometry.pairSecond i)] = 0
        rw [hSupportT q hqT]
        rfl
      rw [hq₀, norm_zero, zero_pow (by norm_num)]
    have hMeas : AEStronglyMeasurable (fun q : P => ‖readZero β q‖ ^ 2) (Measure.map τ μc) := by
      rw [hMP.map_eq]
      exact ((h₀.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.aemeasurable.pow_const
        (2 : ℕ)).aestronglyMeasurable
    have hSquares (i : Fin 6) : Integrable (fun y => (f i y) ^ 2) μc := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hw i).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    calc
      ‖h₀.toLp (readZero β)‖ ^ 2 = ∫ q : P, ‖readZero β q‖ ^ 2 ∂μ :=
        (integral_norm_sq_eq_toLp_norm_sq h₀).symm
      _ = ∫ q in native, ‖readZero β q‖ ^ 2 ∂μ :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all μ hOutside)).symm
      _ = ∫ q : P, ‖readZero β q‖ ^ 2 ∂Measure.map τ μc := by rw [hMP.map_eq]
      _ = ∫ y : E, ‖readZero β (τ y)‖ ^ 2 ∂μc :=
        integral_map hMP.measurable.aemeasurable hMeas
      _ = ∫ y : E, ∑ i : Fin 6, (f i y) ^ 2 ∂μc := by
        apply integral_congr_ae
        filter_upwards [hAeW] with y hy
        rw [hτ y hy, ← (hAxes y hy).1]
        rfl
      _ = ∑ i : Fin 6, ∫ y : E, (f i y) ^ 2 ∂μc :=
        integral_finsetSum _ (fun i _ => hSquares i)
      _ = _ := Finset.sum_congr rfl fun i _ => by
        simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_eq_toLp_norm_sq (hw i)

end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartCoordinatesHaveTheirActualL2Bounds
