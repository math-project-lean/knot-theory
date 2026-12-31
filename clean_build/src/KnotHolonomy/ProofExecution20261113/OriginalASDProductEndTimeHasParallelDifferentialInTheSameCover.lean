import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1201:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_354a0dcfe29d_B1201_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V := Model 4
private abbrev W := Model 3
private abbrev Pairing (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  A →L[ℝ] A →L[ℝ] ℝ

private abbrev fixedVector {n : ℕ} (v : Model n) (x : Model n) :
    TangentSpace (𝓡 n) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v

private def flatMetric {n : ℕ} (g : SmoothMetric (n := n) (Model n)) (x : Model n) :
    Pairing (Model n) := by
  let L : Model n →ₗ[ℝ] (Model n →L[ℝ] ℝ) := {
    toFun v := (g.tensor x (fixedVector v x)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
    map_add' v w := by
      apply ContinuousLinearMap.ext
      intro z
      change g.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v + w))
        (fixedVector z x) = _
      simp only [map_add, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
    map_smul' c v := by
      apply ContinuousLinearMap.ext
      intro z
      change g.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (c • v))
        (fixedVector z x) = _
      simp only [map_smul, smul_apply, RingHom.id_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] }
  exact L.toContinuousLinearMap

private theorem flatMetric_apply {n : ℕ} (g : SmoothMetric (n := n) (Model n))
    (x v w : Model n) :
    flatMetric g x v w = g.tensor x (fixedVector v x) (fixedVector w x) := rfl

private theorem fixedVector_smooth {n : ℕ} (v x : Model n) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, fixedVector v y⟩ : TangentBundle (𝓡 n) (Model n))) x :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

private theorem flatMetric_smooth {n : ℕ} (g : SmoothMetric (n := n) (Model n)) :
    ContDiff ℝ ∞ (flatMetric g) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  rw [show (fun x => flatMetric g x v w) =
      (fun x => g.tensor x (fixedVector v x) (fixedVector w x)) from funext fun x => flatMetric_apply g x v w]
  have hp := LeviCivitaSmooth.metric_pairing_contMDiffOn g univ isOpen_univ
    (fixedVector v) (fixedVector w)
    (fun x _ => (fixedVector_smooth v x).contMDiffWithinAt)
    (fun x _ => (fixedVector_smooth w x).contMDiffWithinAt)
  exact (contMDiffOn_univ.mp hp).contDiff.contDiffOn

private theorem flatMetric_symm {n : ℕ} (g : SmoothMetric (n := n) (Model n))
    (x v w : Model n) : flatMetric g x v w = flatMetric g x w v :=
  g.symmetric x _ _

private theorem flatMetric_nonneg {n : ℕ} (g : SmoothMetric (n := n) (Model n))
    (x v : Model n) : 0 ≤ flatMetric g x v v := by
  change 0 ≤ g.tensor x (fixedVector v x) (fixedVector v x)
  by_cases h : fixedVector v x = 0
  · simp [h]
  · exact (g.positive x _ h).le

run_cmd recordBoundary "SAME_SOURCE_AND_ANGULAR_METRIC_BILINEAR_READS"

private theorem fixedVector_bracket (u v x : V) :
    _root_.VectorField.mlieBracket (𝓡 4) (fixedVector u) (fixedVector v) x = 0 := by
  rw [← _root_.VectorField.mlieBracketWithin_univ,
    _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change _root_.VectorField.lieBracketWithin ℝ (fun _ : V => u) (fun _ : V => v) univ x = 0
  simp [_root_.VectorField.lieBracketWithin]

private theorem fixedVector_connection (g : SmoothMetric (n := 4) V) (x v w : V) :
    CovariantSobolev.leviCivitaFormula g (fixedVector w) (fixedVector v) x =
      fixedVector (originalCoverChristoffelLinear g x v w) x := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  have hc (a : V) :
      (fun y : V => NormedSpace.fromTangentSpace (𝕜 := ℝ) y (fixedVector a y)) =
        fun _ => a := by
    funext y
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hh := original_model_levi_civita_coordinates g (fixedVector w) (fixedVector v) x
  rw [hc w] at hh
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (CovariantSobolev.leviCivitaFormula g (fixedVector w) (fixedVector v) x) =
    originalCoverChristoffelLinear g x v w
  rw [original_cover_christoffel_linear_value]
  simpa only [originalCoverChristoffel, hc, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_const_apply, zero_apply, PiLp.zero_apply, zero_add] using hh

private theorem flatMetric_koszul (g : SmoothMetric (n := 4) V) (x v w z : V) :
    2 * flatMetric g x (originalCoverChristoffelLinear g x v w) z =
      fderiv ℝ (fun y => flatMetric g y w z) x v +
      fderiv ℝ (fun y => flatMetric g y z v) x w -
      fderiv ℝ (fun y => flatMetric g y v w) x z := by
  have k := LeviCivitaKoszul.koszul g x (fixedVector v) (fixedVector w) (fixedVector z)
    ((fixedVector_smooth v x).mdifferentiableAt (by simp))
    ((fixedVector_smooth w x).mdifferentiableAt (by simp))
    ((fixedVector_smooth z x).mdifferentiableAt (by simp))
  rw [fixedVector_connection g x v w, fixedVector_bracket v z x, fixedVector_bracket w v x,
    fixedVector_bracket z w x] at k
  simp only [map_zero, sub_zero, add_zero, mvfderiv_eq_fderiv] at k
  change flatMetric g x (originalCoverChristoffelLinear g x v w) z =
      (fderiv ℝ (fun y => flatMetric g y w z) x v +
       fderiv ℝ (fun y => flatMetric g y z v) x w -
       fderiv ℝ (fun y => flatMetric g y v w) x z) / 2 at k
  linarith

run_cmd recordBoundary "LITERAL_FIXED_CHART_CHRISTOFFEL_KOSZUL"

private abbrev Snd : (W × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ W ℝ
private abbrev Fst : (W × ℝ) →L[ℝ] W := ContinuousLinearMap.fst ℝ W ℝ

private theorem twice_clm_apply
    (A : V → Pairing W) (a b : V → W) {x : V}
    (hA : DifferentiableAt ℝ A x) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (v : V) :
    fderiv ℝ (fun y => A y (a y) (b y)) x v =
      fderiv ℝ A x v (a x) (b x) + A x (fderiv ℝ a x v) (b x) +
      A x (a x) (fderiv ℝ b x v) := by
  rw [fderiv_clm_apply (hA.clm_apply ha) hb, fderiv_clm_apply hA ha]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

private theorem time_pullback
    (gc : SmoothMetric (n := 4) V) (ga : SmoothMetric (n := 3) W)
    (U : Set V) (coord : V → W × ℝ)
    (hU : IsOpen U) (hSmooth : ContDiffOn ℝ ∞ coord U)
    (hBij : ∀ x ∈ U, Function.Bijective (fderiv ℝ coord x))
    (hMetric : ∀ x ∈ U, ∀ v w : V,
      flatMetric gc x v w = flatMetric ga (coord x).1 (fderiv ℝ coord x v).1
        (fderiv ℝ coord x w).1 + (fderiv ℝ coord x v).2 * (fderiv ℝ coord x w).2) :
    let time := fun x => (coord x).2;
    ContDiffOn ℝ ∞ time U ∧
    (∀ x ∈ U, ∀ v w : V,
      (fderiv ℝ (fderiv ℝ time) x) v w =
        fderiv ℝ time x (originalCoverChristoffelLinear gc x v w)) ∧
    ∀ x ∈ U, ∀ v : V, (fderiv ℝ time x v)^2 ≤ flatMetric gc x v v := by
  intro time
  let D := fderiv ℝ coord
  let H := fderiv ℝ D
  have hTime : ContDiffOn ℝ ∞ time U := hSmooth.snd
  have hD : ContDiffOn ℝ ∞ D U := hSmooth.fderiv_of_isOpen hU (by simp)
  have hTime1 (x : V) (hx : x ∈ U) : fderiv ℝ time x = Snd.comp (D x) := by
    have h := ((hSmooth x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact (Snd.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  refine ⟨hTime, ?_, ?_⟩
  · intro x hx v w
    have hc := (hSmooth x hx).contDiffAt (hU.mem_nhds hx)
    have hDAt : DifferentiableAt ℝ D x :=
      ((hD x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hs (r s : V) : H x r s = H x s r := by
      exact (hc.isSymmSndFDerivAt (by simp)) r s
    let A : V → Pairing W := fun y => flatMetric ga (coord y).1
    let a (r : V) (y : V) : W := (D y r).1
    let b (r : V) (y : V) : ℝ := (D y r).2
    have dA : HasFDerivAt A ((fderiv ℝ (flatMetric ga) (coord x).1).comp (Fst.comp (D x))) x :=
      ((flatMetric_smooth ga).differentiable (by simp) _).hasFDerivAt.comp x
        (Fst.hasFDerivAt.comp x (hc.differentiableAt (by simp)).hasFDerivAt)
    have dD (r : V) : HasFDerivAt (fun y => D y r) ((H x).flip r) x := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hDAt.hasFDerivAt.clm_apply (hasFDerivAt_const r x)
    have da (r : V) : HasFDerivAt (a r) (Fst.comp ((H x).flip r)) x :=
      Fst.hasFDerivAt.comp x (dD r)
    have db (r : V) : HasFDerivAt (b r) (Snd.comp ((H x).flip r)) x :=
      Snd.hasFDerivAt.comp x (dD r)
    have hTime2 (r s : V) : (fderiv ℝ (fderiv ℝ time) x) r s = (H x r s).2 := by
      have hGerm : fderiv ℝ time =ᶠ[𝓝 x] (fun y => Snd.comp (D y)) := by
        filter_upwards [hU.mem_nhds hx] with y hy using hTime1 y hy
      rw [hGerm.fderiv_eq (𝕜 := ℝ)]
      have hP := (ContinuousLinearMap.compL ℝ V (W × ℝ) ℝ Snd).hasFDerivAt.comp x hDAt.hasFDerivAt
      exact congrArg (fun f : V →L[ℝ] V →L[ℝ] ℝ => f r s) hP.fderiv
    have dMul (s t : V) : fderiv ℝ (fun y => b s y * b t y) x =
        b s x • Snd.comp ((H x).flip t) + b t x • Snd.comp ((H x).flip s) :=
      ((db s).mul (db t)).fderiv
    have hdg (r s t : V) :
        fderiv ℝ (fun y => flatMetric gc y s t) x r =
          fderiv ℝ A x r (a s x) (a t x) +
          A x (H x r s).1 (a t x) + A x (a s x) (H x r t).1 +
          ((H x r s).2 * b t x + b s x * (H x r t).2) := by
      have hGerm : (fun y => flatMetric gc y s t) =ᶠ[𝓝 x]
          (fun y => A y (a s y) (a t y) + b s y * b t y) := by
        filter_upwards [hU.mem_nhds hx] with y hy using hMetric y hy s t
      have dAdd : fderiv ℝ (fun y => A y (a s y) (a t y) + b s y * b t y) x =
          fderiv ℝ (fun y => A y (a s y) (a t y)) x +
          fderiv ℝ (fun y => b s y * b t y) x :=
        fderiv_fun_add (g := fun y => b s y * b t y)
          ((dA.differentiableAt.clm_apply (da s).differentiableAt).clm_apply
            (da t).differentiableAt) (((db s).mul (db t)).differentiableAt)
      rw [hGerm.fderiv_eq (𝕜 := ℝ), dAdd,
        add_apply,
        twice_clm_apply A (a s) (a t) dA.differentiableAt (da s).differentiableAt
          (da t).differentiableAt, (da s).fderiv, (da t).fderiv,
        dMul s t]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        add_apply, smul_apply,
        Snd, Fst, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
      ring
    obtain ⟨z, hz⟩ := (hBij x hx).2 ((0 : W), (1 : ℝ))
    have hzA : a z x = 0 := congrArg Prod.fst hz
    have hzB : b z x = 1 := congrArg Prod.snd hz
    have hzM : fderiv ℝ A x z = 0 := by
      rw [dA.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (flatMetric ga) (coord x).1 (a z x) = 0
      rw [hzA, map_zero]
    let G := originalCoverChristoffelLinear gc x v w
    have hG : flatMetric gc x G z = (D x G).2 := by
      rw [hMetric x hx G z]
      change A x (a G x) (a z x) + b G x * b z x = b G x
      rw [hzA, map_zero, zero_add, hzB, mul_one]
    have k := flatMetric_koszul gc x v w z
    change 2 * flatMetric gc x G z = _ at k
    rw [hG, hdg v w z, hdg w z v, hdg z v w, hzA, hzB, hzM] at k
    simp only [map_zero, zero_apply, zero_add, add_zero, mul_one, one_mul] at k
    have hcomm : A x (a w x) (H x v z).1 = A x (H x v z).1 (a w x) :=
      flatMetric_symm ga (coord x).1 (a w x) (H x v z).1
    have hcomm' : A x (a v x) (H x w z).1 = A x (H x w z).1 (a v x) :=
      flatMetric_symm ga (coord x).1 (a v x) (H x w z).1
    rw [hcomm, hs w v, ← hs v z, ← hs w z, hcomm'] at k
    rw [hTime1 x hx, hTime2]
    change (H x v w).2 = (D x G).2
    linarith
  · intro x hx v
    rw [hTime1 x hx, hMetric x hx v v]
    change ((D x v).2)^2 ≤ flatMetric ga (coord x).1 (D x v).1 (D x v).1 +
      (D x v).2 * (D x v).2
    rw [pow_two]
    exact le_add_of_nonneg_left (flatMetric_nonneg ga (coord x).1 (D x v).1)

run_cmd recordBoundary "SAME_PRODUCT_METRIC_DERIVATIVE_AND_TIME_HESSIAN"

theorem same_actual_product_end_time_has_zero_covariant_hessian_in_its_same_cover_metric :
let V := Model 4;
let W := Model 3;
∀ (gc : SmoothMetric (n := 4) V) (ga : SmoothMetric (n := 3) W)
  (U : Set V) (coord : V → W × ℝ),
    IsOpen U → ContDiffOn ℝ ∞ coord U →
    (∀ x ∈ U, Function.Bijective (fderiv ℝ coord x)) →
    let split := fun (x : V) (u : V) => fderiv ℝ coord x u;
    let ambient := fun (x u v : V) =>
      gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
    (∀ x ∈ U, ∀ v w : V,
      ambient x v w =
        ga.tensor (coord x).1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord x).1).symm (split x v).1)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord x).1).symm (split x w).1) +
        (split x v).2 * (split x w).2) →
    let time := fun x => (coord x).2;
    ContDiffOn ℝ ∞ time U ∧
    (∀ x ∈ U, ∀ v w : V,
      (fderiv ℝ (fderiv ℝ time) x) v w =
        fderiv ℝ time x (originalCoverChristoffelLinear gc x v w)) ∧
    ∀ x ∈ U, ∀ v : V, (fderiv ℝ time x v)^2 ≤ ambient x v v := by
  intro V W gc ga U coord hU hSmooth hBij split ambient hMetric time
  exact time_pullback gc ga U coord hU hSmooth hBij hMetric
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
