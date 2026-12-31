import KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus
import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit
  (actualLargeWeakLogInverseDilation)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead
open private exact_original_dilation_preimage from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus

def ExpectedB2890NativePaddedCutoffRead : Prop :=
  ∀ (c : E4) (s : ℝ) (K : Set E4) (m : Measure E4) (u : E4 → ℝ) (E : ℝ),
    0 < s → MeasurableSet K → Integrable u (volume : Measure E4) →
    (∀ x, 0 ≤ u x) →
    m = (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (u x)) →
    (∫ x, u x) ≤ E →
    let aff := fun y : E4 => c + s • y
    let inv := actualLargeWeakLogInverseDilation c s
    let scalar := fun y => s ^ 4 * u (aff y)
    let e := K.indicator scalar
    Integrable e (volume : Measure E4) ∧
    (∀ x, 0 ≤ e x) ∧ (∀ x ∉ K, e x = 0) ∧
    (∫ y, e y) ≤ E ∧
    (∀ B : Set E4, MeasurableSet B → MeasurableSet (aff '' B)) ∧
    (∀ B : Set E4, MeasurableSet B → B ⊆ K →
      (∫ y in B, e y) = ∫ x in aff '' B, u x) ∧
    (volume : Measure E4).withDensity (fun y => ENNReal.ofReal (e y)) =
      (Measure.map inv m).restrict K

theorem the_same_native_restricted_cutoff_has_its_exact_padded_density :
    ExpectedB2890NativePaddedCutoffRead := by
  intro c s K m u E hs hK hI hPos hm hBound aff inv scalar e
  obtain ⟨hSI, hAffine⟩ := the_actual_affine_quartic_mass_uses_its_own_image u c s hs hI
  have hSI' : Integrable scalar (volume : Measure E4) := hSI
  have hEI : Integrable e (volume : Measure E4) := hSI'.indicator hK
  have hSPos (x : E4) : 0 ≤ scalar x := mul_nonneg (pow_nonneg hs.le _) (hPos (aff x))
  have hEPos (x : E4) : 0 ≤ e x := by
    by_cases hx : x ∈ K
    · simpa only [e, Set.indicator_of_mem hx] using hSPos x
    · simp only [e, Set.indicator_of_notMem hx, le_refl]
  have hEZero (x : E4) (hx : x ∉ K) : e x = 0 := by
    simp only [e, Set.indicator_of_notMem hx]
  have hEInt : (∫ x, e x) ≤ E := by
    have hIndicator : (∫ x, e x) = ∫ x in K, scalar x := integral_indicator hK
    have hAffK : (∫ x in K, scalar x) = ∫ x in aff '' K, u x := hAffine K hK
    have hMono : (∫ x in aff '' K, u x) ≤ ∫ x, u x := by
      have hUniv : IntegrableOn u Set.univ (volume : Measure E4) := hI.integrableOn
      have hSub : ∀ᵐ x ∂(volume : Measure E4), x ∈ aff '' K → x ∈ Set.univ :=
        Eventually.of_forall fun _ _ => Set.mem_univ _
      simpa only [Measure.restrict_univ] using
        (setIntegral_mono_set hUniv (Eventually.of_forall hPos) hSub)
    exact (hIndicator.trans hAffK).trans_le (hMono.trans hBound)
  have hInv : Measurable inv := by
    change Measurable (fun x : E4 => s⁻¹ • (x-c))
    have hc : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
    exact hc.measurable
  have hImageMeas (B : Set E4) (hB : MeasurableSet B) : MeasurableSet (aff '' B) :=
    Eq.mp (congrArg MeasurableSet (exact_original_dilation_preimage c s hs B)) (hInv hB)
  have hIntegralRead (B : Set E4) (hB : MeasurableSet B) (hBK : B ⊆ K) :
      (∫ y in B, e y) = ∫ x in aff '' B, u x :=
    (setIntegral_congr_fun hB (fun x hx => Set.indicator_of_mem (hBK hx) _)).trans
      (hAffine B hB)
  refine ⟨hEI,hEPos,hEZero,hEInt,hImageMeas,hIntegralRead,?_⟩
  apply Measure.ext
  intro B hB
  have hBK : MeasurableSet (B ∩ K) := hB.inter hK
  have hIBar : (∫ x in B, e x) = ∫ x in B ∩ K, scalar x := by
    change (∫ x, K.indicator scalar x ∂((volume : Measure E4).restrict B)) = _
    rw [integral_indicator hK, Measure.restrict_restrict hK, Set.inter_comm K B]
  have hMap : inv ⁻¹' (B ∩ K) = aff '' (B ∩ K) :=
    exact_original_dilation_preimage c s hs (B ∩ K)
  have hEAe : ∀ᵐ x ∂((volume : Measure E4).restrict B), 0 ≤ e x :=
    Eventually.of_forall hEPos
  have hUAe : ∀ᵐ x ∂((volume : Measure E4).restrict (inv ⁻¹' (B ∩ K))), 0 ≤ u x :=
    Eventually.of_forall hPos
  calc
    _ = ∫⁻ x in B, ENNReal.ofReal (e x) := withDensity_apply _ hB
    _ = ENNReal.ofReal (∫ x in B, e x) :=
      (ofReal_integral_eq_lintegral_ofReal hEI.integrableOn hEAe).symm
    _ = ENNReal.ofReal (∫ x in inv ⁻¹' (B ∩ K), u x) := by
      rw [hIBar, hAffine (B ∩ K) hBK, hMap]
    _ = ∫⁻ x in inv ⁻¹' (B ∩ K), ENNReal.ofReal (u x) :=
      ofReal_integral_eq_lintegral_ofReal hI.integrableOn hUAe
    _ = _ := by rw [Measure.restrict_apply hB, Measure.map_apply hInv hBK,
      hm, withDensity_apply _ (hInv hBK)]

def ExpectedB2890NativeChildAffineComposition : Prop :=
  ∀ (c y : E4) (s t : ℝ),
    (fun x : E4 => (c + s • y) + (s * t) • x) =
      (fun z : E4 => c + s • z) ∘ (fun x : E4 => y + t • x)

theorem the_same_child_affine_map_is_its_exact_nested_map :
    ExpectedB2890NativeChildAffineComposition := by
  intro c y s t
  funext x
  simp only [Function.comp_apply, smul_add, smul_smul, add_assoc]


def ExpectedB2890NativePositiveAffineImageMeasurable : Prop :=
  ∀ (c : E4) (s : ℝ) (B : Set E4), 0 < s → MeasurableSet B →
    MeasurableSet ((fun x : E4 => c + s • x) '' B)

theorem the_native_positive_affine_image_is_measurable :
    ExpectedB2890NativePositiveAffineImageMeasurable := by
  intro c s B hs hB
  have hc : Continuous (fun x : E4 => s⁻¹ • (x-c)) := by fun_prop
  have hm : Measurable (actualLargeWeakLogInverseDilation c s) := hc.measurable
  exact Eq.mp (congrArg MeasurableSet (exact_original_dilation_preimage c s hs B)) (hm hB)

#print axioms the_native_positive_affine_image_is_measurable
#print axioms the_same_native_restricted_cutoff_has_its_exact_padded_density
#print axioms the_same_child_affine_map_is_its_exact_nested_map

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead.the_same_native_restricted_cutoff_has_its_exact_padded_density
  let shape := `KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead.the_same_child_affine_map_is_its_exact_nested_map
  let duties : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall,
      "the_actual_affine_quartic_mass_uses_its_own_image", 5),
    (`KnotHolonomy.ProofExecution20261113.OriginalSelectedWeakLogCellHasItsActualFullPhysicalAnnulus,
      "exact_original_dilation_preimage", 4)]
  let some r := env.find? root | throwError "B2890_STAGE_B_ROOT_MISSING"
  let some v := r.value? (allowOpaque := true) | throwError "B2890_STAGE_B_VALUE_MISSING"
  let hits ← IO.mkRef (#[] : Array (Name × Nat))
  let walk : BaseIO Unit := v.forEach fun ex => do
    if ex.isApp then
      if let .const f _ := ex.getAppFn then
        if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
          hits.modify (·.push (f, ex.getAppNumArgs'))
  liftM walk
  for (home, leaf, argc) in duties do
    let rows := (← hits.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let n := rows.foldl (fun m z => max m z.2) 0
    unless n == argc && (rows.filter (fun z => z.2 == n)).all
      (fun z => (env.getModuleIdxFor? z.1).map (fun idx => env.header.moduleNames[idx]!) == some home) do
       throwError "B2890_STAGE_B_ORIGINAL_APPLIED_ARGC {leaf} expected={argc} actual={n}"
    logInfo m!"B2890_STAGE_B_ACTUAL {leaf} argv={n} module={home}"
  for n in #[root,shape] do
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "B2890_STAGE_B_NONSTANDARD_AXIOMS {n} {ax}"
  logInfo m!"B2890_STAGE_B_STD3 {root} {shape}"

end KnotHolonomy.ProofExecution20261113.B2890NativePaddedCutoffRead
