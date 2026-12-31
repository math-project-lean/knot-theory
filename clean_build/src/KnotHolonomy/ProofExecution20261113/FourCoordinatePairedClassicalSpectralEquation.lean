import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralChart
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedClassicalSpectralEquation

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B622:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9960b3226dd6_B622_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B622" then
    IO.FS.withFile "B622_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates

private abbrev direction (i : Fin 4) (f : Field) (x : E4) : Coordinates :=
  fderiv ℝ f x (basis i)

private abbrev adjointValue (T : E4 → Operator) (φ : Field) (x : E4) : Coordinates :=
  (T x).adjoint (φ x)

private abbrev primal (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (f : Field) (x : E4) : Coordinates :=
  (∑ i : Fin 4, A i x (direction i f x)) + B x (f x)

private abbrev formalAdjoint (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : Field) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (adjointValue (A i) φ) x) + adjointValue B φ x

private theorem direction_continuous (i : Fin 4) {f : Field} (h : ContDiff ℝ ∞ f) :
    Continuous (direction i f) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem adjointValue_smooth {T : E4 → Operator} {φ : Field}
    (hT : ContDiff ℝ ∞ T) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (adjointValue T φ) := by
  let adjointReal : Operator →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
    (ContinuousLinearMap.restrictScalarsL ℂ Coordinates Coordinates ℝ ℝ).comp
      (starL' ℝ : Operator ≃L[ℝ] Operator).toContinuousLinearMap
  exact (adjointReal.contDiff.comp hT).clm_apply hφ

private theorem tsupport_subset_of_zero_off {F G : Type*} [Zero F] [Zero G]
    {f : E4 → F} {g : E4 → G} (h : ∀ x, x ∉ tsupport f → g x = 0) :
    tsupport g ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hc
  exact hx (h x hc)

private theorem adjointValue_support (T : E4 → Operator) (φ : Field) :
    tsupport (adjointValue T φ) ⊆ tsupport φ :=
  tsupport_subset_of_zero_off (fun x hx => by
    change (T x).adjoint (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero])

private theorem formalAdjoint_zero_off (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : Field) {U : Set E4} (hφU : tsupport φ ⊆ U) (x : E4) (hx : x ∉ U) :
    formalAdjoint A B φ x = 0 := by
  have hn : x ∉ tsupport φ := fun h => hx (hφU h)
  have hDir (i : Fin 4) : direction i (adjointValue (A i) φ) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hn (adjointValue_support (A i) φ (tsupport_fderiv_apply_subset ℝ (basis i) h)))
  have hZero : adjointValue B φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (adjointValue_support B φ h))
  simp only [formalAdjoint, hDir, Finset.sum_const_zero, neg_zero, hZero, add_zero]

private theorem compact_inner_integrable {v s : Field} (hv : Continuous v) (hs : Continuous s)
    (hC : HasCompactSupport v) : Integrable (fun x => inner ℂ (v x) (s x)) volume := by
  refine (hv.inner hs).integrable_of_hasCompactSupport ?_
  refine hC.of_isClosed_subset (isClosed_tsupport _) (tsupport_subset_of_zero_off ?_)
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]

private abbrev realHermitianPairing : Coordinates →L[ℝ] Coordinates →L[ℝ] ℂ :=
  (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := Coordinates)).toContinuousLinearMap

private theorem hermitian_parts {a v : Field} (ha : ContDiff ℝ ∞ a)
    (hv : ContDiff ℝ ∞ v) (hCompact : HasCompactSupport a) (i : Fin 4) :
    (∫ x : E4, inner ℂ (a x) (direction i v x)) =
      -(∫ x : E4, inner ℂ (direction i a x) (v x)) :=
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := realHermitianPairing) (v := basis i)
    (compact_inner_integrable (direction_continuous i ha) hv.continuous
      (HasCompactSupport.fderiv_apply ℝ hCompact (basis i)))
    (compact_inner_integrable ha.continuous (direction_continuous i hv) hCompact)
    (compact_inner_integrable ha.continuous hv.continuous hCompact)
    (fun x _ => ha.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)

private theorem primal_continuous {A : Fin 4 → E4 → Operator} {B : E4 → Operator} {v : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B) (hv : ContDiff ℝ ∞ v) :
    Continuous (primal A B v) := by
  exact (continuous_finsetSum _ (fun i _ =>
    (hA i).continuous.clm_apply (direction_continuous i hv))).add
    (hB.continuous.clm_apply hv.continuous)

private theorem formal_adjoint_integral {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    {v φ : Field} (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    (hv : ContDiff ℝ ∞ v) (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) :
    (∫ x : E4, inner ℂ (φ x) (primal A B v x)) =
      ∫ x : E4, inner ℂ (formalAdjoint A B φ x) (v x) := by
  let l (i : Fin 4) (x : E4) : ℂ := inner ℂ (φ x) (A i x (direction i v x))
  let r (i : Fin 4) (x : E4) : ℂ := inner ℂ (direction i (adjointValue (A i) φ) x) (v x)
  let z (x : E4) : ℂ := inner ℂ (φ x) (B x (v x))
  have hAdC (i : Fin 4) : HasCompactSupport (adjointValue (A i) φ) :=
    hCompact.of_isClosed_subset (isClosed_tsupport _) (adjointValue_support (A i) φ)
  have hAd (i : Fin 4) : ContDiff ℝ ∞ (adjointValue (A i) φ) :=
    adjointValue_smooth (hA i) hφ
  have hLeft (i : Fin 4) : Integrable (l i) volume :=
    compact_inner_integrable hφ.continuous
      ((hA i).continuous.clm_apply (direction_continuous i hv)) hCompact
  have hRight (i : Fin 4) : Integrable (r i) volume :=
    compact_inner_integrable (direction_continuous i (hAd i)) hv.continuous
      (HasCompactSupport.fderiv_apply ℝ (hAdC i) (basis i))
  have hZero : Integrable z volume :=
    compact_inner_integrable hφ.continuous (hB.continuous.clm_apply hv.continuous) hCompact
  have hL : Integrable (fun x : E4 => ∑ i : Fin 4, l i x) volume :=
    integrable_finsetSum Finset.univ (fun i _ => hLeft i)
  have hR : Integrable (fun x : E4 => -(∑ i : Fin 4, r i x)) volume :=
    (integrable_finsetSum Finset.univ (fun i _ => hRight i)).neg
  have hExpandL : (fun x => inner ℂ (φ x) (primal A B v x)) =
      fun x => (∑ i : Fin 4, l i x) + z x := by
    funext x
    simp only [primal, l, z, inner_add_right, inner_sum]
  have hExpandR : (fun x => inner ℂ (formalAdjoint A B φ x) (v x)) =
      fun x => -(∑ i : Fin 4, r i x) + z x := by
    funext x
    simp only [formalAdjoint, r, z, adjointValue, inner_add_left, inner_neg_left, sum_inner,
      ContinuousLinearMap.adjoint_inner_left]
  have hTerm (i : Fin 4) : (∫ x : E4, l i x) = -(∫ x : E4, r i x) := by
    calc
      _ = ∫ x : E4, inner ℂ (adjointValue (A i) φ x) (direction i v x) :=
        integral_congr_ae (Eventually.of_forall fun x =>
          ((A i x).adjoint_inner_left (direction i v x) (φ x)).symm)
      _ = _ := hermitian_parts (hAd i) hv (hAdC i) i
  have hSum : (∑ i : Fin 4, ∫ x : E4, l i x) = -(∑ i : Fin 4, ∫ x : E4, r i x) := by
    simp only [hTerm, Finset.sum_neg_distrib]
  rw [hExpandL, hExpandR, integral_add hL hZero, integral_add hR hZero, integral_neg,
    integral_finsetSum Finset.univ (fun i _ => hLeft i),
    integral_finsetSum Finset.univ (fun i _ => hRight i), hSum]

run_cmd recordBoundary "ORIGINAL_HERMITIAN_GREEN_FORMULA"

private theorem integral_inner_replace_on {U : Set E4} {f g t : Field}
    (h : f =ᵐ[(volume : Measure E4).restrict U] g) (ht : ∀ x, x ∉ U → t x = 0) :
    (∫ x : E4, inner ℂ (t x) (f x)) = ∫ x : E4, inner ℂ (t x) (g x) := by
  have hRest (k : Field) :
      (∫ x in U, inner ℂ (t x) (k x)) = ∫ x : E4, inner ℂ (t x) (k x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [ht x hx, inner_zero_left])
  calc
    _ = ∫ x in U, inner ℂ (t x) (f x) := (hRest f).symm
    _ = ∫ x in U, inner ℂ (t x) (g x) :=
      integral_congr_ae (h.mono fun x hfg => congrArg (inner ℂ (t x)) hfg)
    _ = _ := hRest g

private theorem continuous_zero_of_supported_inner_tests {U : Set E4} (hU : IsOpen U)
    {d : Field} (hd : Continuous d)
    (hTests : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x : E4, inner ℂ (φ x) (d x)) = 0) :
    ∀ x ∈ U, d x = 0 := by
  have hLoc : LocallyIntegrableOn d U volume :=
    (hd.locallyIntegrable (μ := volume)).locallyIntegrableOn U
  have hAe : ∀ᵐ x ∂(volume : Measure E4), x ∈ U → d x = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc (by
      intro ψ hψ hψC hψU
      let y : Coordinates := ∫ x : E4, ψ x • d x
      have hTestSupport : tsupport (fun x => ψ x • y) ⊆ tsupport ψ :=
        tsupport_subset_of_zero_off (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
      have hInt : Integrable (fun x => ψ x • d x) volume :=
        (hψ.continuous.smul hd).integrable_of_hasCompactSupport hψC.smul_right
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      change inner ℂ y y = 0
      calc
        _ = ∫ x : E4, inner ℂ y (ψ x • d x) :=
          ((innerSL ℂ y).integral_comp_comm hInt).symm
        _ = ∫ x : E4, inner ℂ (ψ x • y) (d x) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change realHermitianPairing y (ψ x • d x) =
              realHermitianPairing (ψ x • y) (d x)
            rw [map_smul, realHermitianPairing.map_smul₂]
        _ = 0 := hTests _ (hψ.smul contDiff_const) hψC.smul_right
          (hTestSupport.trans hψU))
  have hAeRest : d =ᵐ[(volume : Measure E4).restrict U] (fun _ => 0) :=
    (ae_restrict_iff' hU.measurableSet).mpr hAe
  intro x hx
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hAeRest hU hd.continuousOn
    continuous_const.continuousOn hx

private theorem pointwise_equation {U : Set E4} (hU : IsOpen U)
    {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ B)
    {lam : ℂ} {u uOpp v vOpp : Field}
    (hv : ContDiff ℝ ∞ v) (hvOpp : ContDiff ℝ ∞ vOpp)
    (hSame : v =ᵐ[(volume : Measure E4).restrict U] u)
    (hSameOpp : vOpp =ᵐ[(volume : Measure E4).restrict U] uOpp)
    (hWeak : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x : E4, inner ℂ (φ x) (lam • uOpp x)) =
        ∫ x : E4, inner ℂ (formalAdjoint A B φ x) (u x)) :
    ∀ x ∈ U, primal A B v x = lam • vOpp x := by
  let d : Field := fun x => primal A B v x - lam • vOpp x
  have hOppContinuous : Continuous (fun x => lam • vOpp x) :=
    hvOpp.continuous.const_smul lam
  have hd : Continuous d := (primal_continuous hA hB hv).sub hOppContinuous
  suffices hZero : ∀ x ∈ U, d x = 0 from fun x hx => sub_eq_zero.mp (hZero x hx)
  apply continuous_zero_of_supported_inner_tests hU hd
  intro φ hφ hφC hφU
  have hPrimalInt := compact_inner_integrable hφ.continuous
    (primal_continuous hA hB hv) hφC
  have hOtherInt := compact_inner_integrable hφ.continuous hOppContinuous hφC
  have hEq : (∫ x : E4, inner ℂ (φ x) (lam • vOpp x)) =
      ∫ x : E4, inner ℂ (φ x) (primal A B v x) := by
    calc
      _ = ∫ x : E4, inner ℂ (φ x) (lam • uOpp x) :=
        integral_inner_replace_on (hSameOpp.mono fun x e => congrArg (lam • ·) e)
          (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)))
      _ = ∫ x : E4, inner ℂ (formalAdjoint A B φ x) (u x) := hWeak φ hφ hφC hφU
      _ = ∫ x : E4, inner ℂ (formalAdjoint A B φ x) (v x) :=
        integral_inner_replace_on hSame.symm (formalAdjoint_zero_off A B φ hφU)
      _ = _ := (formal_adjoint_integral hA hB hv hφ hφC).symm
  simp only [d, inner_sub_right]
  rw [integral_sub hPrimalInt hOtherInt, hEq, sub_self]

run_cmd recordBoundary "ORIGINAL_AE_FIELDS_CLASSICAL_ON_SAME_OPEN_SET"

private theorem primal_const_smul {A : Fin 4 → E4 → Operator} {B : E4 → Operator}
    (c : ℂ) {v : Field} (hv : ContDiff ℝ ∞ v) (x : E4) :
    primal A B (fun y => c • v y) x = c • primal A B v x := by
  have hD : fderiv ℝ (fun y => c • v y) x = c • fderiv ℝ v x :=
    ((hv.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
  simp only [primal, direction, hD, smul_apply, map_smul,
    smul_add, Finset.smul_sum]

set_option linter.unusedTactic false in
theorem same_smooth_weighted_pair_representatives_satisfy_native_local_dirac_and_its_square :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let M := C →L[ℂ] C;
  let μ : Measure E4 := volume;
  let Act := fun (A : Fin 4 → E4 → M) (B : E4 → M) (ψ : E4 → C) (x : E4) =>
    (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
  let Adj := fun (A : Fin 4 → E4 → M) (B : E4 → M) (φ : E4 → C) (x : E4) =>
    -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
      (B x).adjoint (φ x);
  let Field := E4 → C;
  let Test := fun (U : Set E4) (phi : Field) =>
    ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧ tsupport phi ⊆ U;
  let LocalEqn := fun (U : Set E4) (A : Fin 4 → E4 → M) (B : E4 → M) (u f : Field) =>
    ∀ phi : Field, Test U phi →
      Integrable (fun x : E4 => inner ℂ (phi x) (f x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (Adj A B phi x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (phi x) (f x) ∂μ) =
        ∫ x : E4, inner ℂ (Adj A B phi x) (u x) ∂μ;
  ∀ (U : Set E4), IsOpen U →
    ∀ (A : Bool → Fin 4 → E4 → M) (B : Bool → E4 → M),
      (∀ (s : Bool) (i : Fin 4), ContDiff ℝ ∞ (A s i) ∧ HasCompactSupport (A s i)) →
      (∀ s : Bool, ContDiff ℝ ∞ (B s) ∧ HasCompactSupport (B s)) →
      ∀ (lam : ℝ) (u v : Bool → Field),
        (∀ s : Bool, ContDiff ℝ ∞ (v s)) →
        (∀ s : Bool, v s =ᵐ[μ.restrict U] u s) →
        (∀ s : Bool, LocalEqn U (A s) (B s) (u s)
          (fun x : E4 => (lam : ℂ) • u (Bool.not s) x)) →
        (∀ (s : Bool) (x : E4), x ∈ U →
          Act (A s) (B s) (v s) x = (lam : ℂ) • v (Bool.not s) x) ∧
        (∀ (s : Bool) (x : E4), x ∈ U →
          Act (A (Bool.not s)) (B (Bool.not s)) (Act (A s) (B s) (v s)) x =
            ((lam ^ 2 : ℝ) : ℂ) • v s x) := by
  intro C M μ Act Adj Field Test LocalEqn U hU A B hA hB lam u v hv hAE hWeak
  have hEquation (s : Bool) (x : E4) (hx : x ∈ U) :
      primal (A s) (B s) (v s) x = (lam : ℂ) • v (Bool.not s) x :=
    pointwise_equation hU (fun i => (hA s i).1) (hB s).1
      (hv s) (hv (Bool.not s)) (hAE s) (hAE (Bool.not s))
      (fun φ hφ hc hu => (hWeak s φ ⟨hφ, hc, hu⟩).2.2) x hx
  run_tac do liftM (recordBoundary "BOTH_ORIGINAL_FIRST_ORDER_IDENTITIES")
  refine ⟨hEquation, ?_⟩
  intro s x hx
  have hNear : primal (A s) (B s) (v s) =ᶠ[𝓝 x] fun y => (lam : ℂ) • v (Bool.not s) y := by
    filter_upwards [hU.mem_nhds hx] with y hy using hEquation s y hy
  have hDeriv := hNear.fderiv_eq (𝕜 := ℝ)
  change primal (A (Bool.not s)) (B (Bool.not s)) (primal (A s) (B s) (v s)) x =
    ((lam ^ 2 : ℝ) : ℂ) • v s x
  calc
    _ = primal (A (Bool.not s)) (B (Bool.not s))
        (fun y => (lam : ℂ) • v (Bool.not s) y) x := by
        simp only [primal, direction, hDeriv, hEquation s x hx]
    _ = (lam : ℂ) • primal (A (Bool.not s)) (B (Bool.not s)) (v (Bool.not s)) x :=
      primal_const_smul _ (hv (Bool.not s)) x
    _ = _ := by rw [hEquation (Bool.not s) x hx, Bool.not_not, smul_smul]; simp [pow_two]

run_cmd recordBoundary "SAME_ORDERED_SQUARE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedClassicalSpectralEquation
