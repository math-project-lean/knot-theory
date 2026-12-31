import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryMetricHasTheSameSmoothModelChartGerm
import KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1219:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev V4 := Model 4
private abbrev V3 := Model 3
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev frame := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private def gram (g : SmoothMetric (n := 4) V4) (x : V4) : M4 :=
  fun i j => originalCoverMetricLinear g x (frame i) (frame j)

open Lean in
local macro "old_gram_eq" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
  let nm := (Name.mkNum (`_private ++ mod) 0).append (mod ++ `cover_gram_is_metric_gram)
  return mkIdent nm

private theorem gram_det_pos (g : SmoothMetric (n := 4) V4) (x : V4) :
    0 < (gram g x).det := by
  have he : gram g x = CovariantSobolev.metricGram g x := by
    ext i j
    have e := congrFun (congrFun (old_gram_eq g x) i) j
    change originalCoverMetricLinear g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      CovariantSobolev.metricGram g x i j at e
    simpa only [gram, frame, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using e
  rw [he]
  exact (CFCMetricReadout.metricGram_posDef g x).det_pos

private theorem smooth_det {O : Set V4} {a : V4 → M4}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O) :
    ContDiffOn ℝ ∞ (fun x => (a x).det) O := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  have hProd (s : Finset (Fin 4)) :
      ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, a x (σ i) i) O := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : V4 => (1 : ℝ)) O)
    | insert i s hi hs =>
        simpa only [Finset.prod_insert hi] using (ha (σ i) i).mul hs
  exact hProd Finset.univ

private theorem smooth_adjugate {O : Set V4} {a : V4 → M4}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (a x).adjugate i j) O := by
  classical
  let row : Fin 4 → ℝ := Pi.single i 1
  simp only [Matrix.adjugate_apply]
  change ContDiffOn ℝ ∞ (fun x => ((a x).updateRow j row).det) O
  apply smooth_det
  intro k l
  by_cases h : k = j
  · subst k
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : V4 => row l) O)
  · simpa only [Matrix.updateRow_ne h] using ha k l

private theorem metric_symmetric (g : SmoothMetric (n := 4) V4) (x a b : V4) :
    originalCoverMetricLinear g x a b = originalCoverMetricLinear g x b a :=
  g.symmetric x _ _

private theorem metric_nonzero (g : SmoothMetric (n := 4) V4) (x a : V4)
    (h : originalCoverMetricLinear g x a a = 0) : a = 0 := by
  by_contra hne
  have h' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm a ≠ 0 := by
    intro hz
    let E := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
    exact hne (E.injective (hz.trans E.map_zero.symm))
  exact (g.positive x _ h').ne' h

set_option maxHeartbeats 3100000 in
private theorem smooth_metric_dual (g : SmoothMetric (n := 4) V4)
    (dt : V4 → V4 →L[ℝ] ℝ) (O : Set V4) (hd : ContDiffOn ℝ ∞ dt O) :
    ∃ T : V4 → V4, ContDiffOn ℝ ∞ T O ∧
      ∀ x ∈ O, ∀ w, originalCoverMetricLinear g x (T x) w = dt x w := by
  classical
  let adj : V4 → M4 := fun x => @Inv.inv M4 Matrix.inv (gram g x)
  let values : V4 → Fin 4 → ℝ := fun x i => dt x (frame i)
  let T : V4 → V4 := fun x => ∑ i, ((adj x).mulVec (values x) i) • frame i
  have hA (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gram g x i j) O :=
    (original_cover_metric_pairing_smooth g (frame i) (frame j)).contDiffOn
  have hi (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => adj x i j) O := by
    have hn : ∀ x ∈ O, (gram g x).det ≠ 0 := fun x _ => (gram_det_pos g x).ne'
    change ContDiffOn ℝ ∞ (fun x => (@Inv.inv M4 Matrix.inv (gram g x)) i j) O
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    exact ((smooth_det hA).inv hn).mul (smooth_adjugate hA i j)
  have hValues (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => values x i) O :=
    hd.clm_apply contDiffOn_const
  have hCoeff (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => (adj x).mulVec (values x) i) O := by
    change ContDiffOn ℝ ∞ (fun x => ∑ j, adj x i j * values x j) O
    exact ContDiffOn.sum (fun j _ => (hi i j).mul (hValues j))
  refine ⟨T, ?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun x : V4 => ∑ i : Fin 4, (adj x).mulVec (values x) i • frame i) O
    exact ContDiffOn.sum fun i _ => (hCoeff i).smul (contDiffOn_const :
      ContDiffOn ℝ ∞ (fun _ : V4 => frame i) O)
  · intro x _ w
    have hInv : IsUnit (gram g x).det := isUnit_iff_ne_zero.mpr (gram_det_pos g x).ne'
    have hframe (j : Fin 4) :
        originalCoverMetricLinear g x (T x) (frame j) = dt x (frame j) := by
      have hvec : (gram g x).mulVec ((adj x).mulVec (values x)) = values x := by
        rw [Matrix.mulVec_mulVec]
        change ((gram g x) * (@Inv.inv M4 Matrix.inv (gram g x))).mulVec (values x) = values x
        rw [Matrix.mul_nonsing_inv _ hInv, Matrix.one_mulVec]
      rw [metric_symmetric]
      calc
        _ = (gram g x).mulVec ((adj x).mulVec (values x)) j := by
          simp only [T, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, gram, mul_comm]
        _ = _ := congrFun hvec j
    have hMaps : (originalCoverMetricLinear g x (T x)).toLinearMap = (dt x).toLinearMap :=
      frame.ext fun i => hframe i
    exact DFunLike.congr_fun hMaps w

run_cmd recordBoundary "SMOOTH_NATIVE_GRAM_DUAL"

open Lean in
local macro "original_koszul" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
  let nm := (Name.mkNum (`_private ++ mod) 0).append (mod ++ `flatMetric_koszul)
  return mkIdent nm

private theorem metric_compatibility (g : SmoothMetric (n := 4) V4) (x v a w : V4) :
    fderiv ℝ (fun y => originalCoverMetricLinear g y a w) x v =
      originalCoverMetricLinear g x (originalCoverChristoffelLinear g x v a) w +
      originalCoverMetricLinear g x a (originalCoverChristoffelLinear g x v w) := by
  let m := originalCoverMetricLinear g
  let Γ := originalCoverChristoffelLinear g
  have hK (a w : V4) :
      2 * m x (Γ x v a) w = fderiv ℝ (fun y => m y a w) x v +
        fderiv ℝ (fun y => m y w v) x a - fderiv ℝ (fun y => m y v a) x w :=
    original_koszul g x v a w
  have hs (a w : V4) : (fun y => m y a w) = (fun y => m y w a) :=
    funext fun y => metric_symmetric g y a w
  have h1 := hK a w
  have h2 := hK w a
  rw [hs w a, hs a v, hs v w] at h2
  change fderiv ℝ (fun y => m y a w) x v = _
  rw [metric_symmetric g x a (Γ x v w)]
  linarith

private theorem moving_first_derivative
    (g : SmoothMetric (n := 4) V4) (T : V4 → V4) {x : V4}
    (hT : DifferentiableAt ℝ T x) (v w : V4) :
    fderiv ℝ (fun y => originalCoverMetricLinear g y (T y) w) x v =
      originalCoverMetricLinear g x (fderiv ℝ T x v) w +
      fderiv ℝ (fun y => originalCoverMetricLinear g y (T x) w) x v := by
  let m := originalCoverMetricLinear g
  have hm : DifferentiableAt ℝ m x := (original_cover_metric_linear_smooth g).differentiable (by simp) x
  have hw : DifferentiableAt ℝ (fun _ : V4 => w) x := differentiableAt_const _
  have htx : DifferentiableAt ℝ (fun _ : V4 => T x) x := differentiableAt_const _
  change fderiv ℝ (fun y => m y (T y) w) x v =
    m x (fderiv ℝ T x v) w + fderiv ℝ (fun y => m y (T x) w) x v
  rw [fderiv_clm_apply (hm.clm_apply hT) hw, fderiv_clm_apply hm hT,
    fderiv_clm_apply (hm.clm_apply htx) hw, fderiv_clm_apply hm htx]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]

private theorem dual_is_parallel
    (g : SmoothMetric (n := 4) V4) (O : Set V4) (hO : IsOpen O)
    (time : V4 → ℝ) (hTime : ContDiffOn ℝ ∞ time O)
    (hH : ∀ x ∈ O, ∀ v w,
      (fderiv ℝ (fderiv ℝ time) x) v w =
        fderiv ℝ time x (originalCoverChristoffelLinear g x v w))
    (T : V4 → V4) (hT : ContDiffOn ℝ ∞ T O)
    (hDual : ∀ x ∈ O, ∀ w, originalCoverMetricLinear g x (T x) w = fderiv ℝ time x w) :
    ∀ x ∈ O, ∀ v, fderiv ℝ T x v + originalCoverChristoffelLinear g x v (T x) = 0 := by
  intro x hx v
  let m := originalCoverMetricLinear g
  let Γ := originalCoverChristoffelLinear g
  have hD := ((hT x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hdtSmooth : ContDiffOn ℝ ∞ (fderiv ℝ time) O := hTime.fderiv_of_isOpen hO (by simp)
  have hdt : DifferentiableAt ℝ (fderiv ℝ time) x :=
    ((hdtSmooth x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hZero (w : V4) : m x (fderiv ℝ T x v + Γ x v (T x)) w = 0 := by
    have horig : (fun y => m y (T y) w) =ᶠ[𝓝 x] (fun y => fderiv ℝ time y w) := by
      filter_upwards [hO.mem_nhds hx] with y hy using hDual y hy w
    have hEq := DFunLike.congr_fun (horig.fderiv_eq (𝕜 := ℝ)) v
    have hRight : fderiv ℝ (fun y => fderiv ℝ time y w) x v =
        (fderiv ℝ (fderiv ℝ time) x) v w := by
      rw [fderiv_clm_apply hdt (differentiableAt_const w)]
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
    change fderiv ℝ (fun y => originalCoverMetricLinear g y (T y) w) x v = _ at hEq
    rw [moving_first_derivative g T hD, metric_compatibility g, hRight, hH x hx v w, ← hDual x hx] at hEq
    change originalCoverMetricLinear g x (fderiv ℝ T x v + Γ x v (T x)) w = 0
    rw [map_add, add_apply]
    linarith
  exact metric_nonzero g x _ (hZero _)

open Lean in
local macro "old_roundtrip" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `boundary_chart_roundtrip))

open Lean in
local macro "old_same_cast" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `cast_is_same_vector))

open Lean in
local macro "old_product" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `actual_product_at_cover))

private abbrev Boundary (K : Representative) (e : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_original_outward_time_has_its_unit_parallel_full_axis_direction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk) (e : Bool),
    let C := S.atlas.charts s;
    let V := Model 4;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let em := ASDGeometry.openEndMap (d := disk) e;
    let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
    let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
    ∃ gc : SmoothMetric (n := 4) V,
      let g := S.metricData.metric;
      let m := fun (x u v : V) =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
        m z.val u v = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
      (∀ k : ℤ, MapsTo (ASDAdjoint.deckCoordinates ν k) O O ∧
        Set.EqOn (time ∘ ASDAdjoint.deckCoordinates ν k) time O) ∧
      (∀ x ∈ O, ∀ u v : V,
        (fderiv ℝ (fderiv ℝ time) x) u v =
          fderiv ℝ time x (originalCoverChristoffelLinear gc x u v) ∧
        (fderiv ℝ time x v)^2 ≤ m x v v) ∧
      ∃ T : V → V,
        ContDiffOn ℝ ∞ T O ∧
        (∀ x ∈ O, ∀ v : V, m x (T x) v = fderiv ℝ time x v) ∧
        (∀ x ∈ O, m x (T x) (T x) = 1 ∧ fderiv ℝ time x (T x) = 1) ∧
        (∀ x ∈ O, ∀ v : V,
          fderiv ℝ T x v + originalCoverChristoffelLinear gc x v (T x) = 0) ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ O →
          ∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val → em p = F z.val →
            ∀ hp : em p ∉ Set.range (Completion.surfaceMap disk),
              ∃ h : ASDGeometry.endPoint G e p hp = ASDAdjoint.coverPoint ν C.chart z,
                Eq.mp (congrArg (fun q : P => TangentSpace (𝓡 4) q) h)
                  (ASDGeometry.endVector G e p hp (0,1)) =
                  ASDAdjoint.coverTangent ν C.chart z (T z.val) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro hS s e C V U F em O time
  obtain ⟨gc,hOld⟩ :=
    OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
      S hS s e
  obtain ⟨hPull,hO,hSmooth,hDeck,hH⟩ := hOld
  let m := originalCoverMetricLinear gc
  let dt := fderiv ℝ time
  have hdt : ContDiffOn ℝ ∞ dt O := hSmooth.fderiv_of_isOpen hO (by simp)
  obtain ⟨T,hT,hDual⟩ := smooth_metric_dual gc dt O hdt
  run_tac liftM (recordBoundary "ACTUAL_TIME_AND_SMOOTH_DUAL")
  have hOff (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (hzO : z.val ∈ O)
      (p₀ : UnitS3 × Completion.PositiveTime) (hpTime : 1 < p₀.2.val) (hEq : em p₀ = F z.val)
      (hp : em p₀ ∉ range (Completion.surfaceMap disk)) :
      m z.val (T z.val) (T z.val) = 1 ∧
        ∃ h : ASDGeometry.endPoint G e p₀ hp = ASDAdjoint.coverPoint ν C.chart z,
          Eq.mp (congrArg (fun q : P => TangentSpace (𝓡 4) q) h)
            (ASDGeometry.endVector G e p₀ hp (0,1)) =
            ASDAdjoint.coverTangent ν C.chart z (T z.val) := by
    let p : Boundary K e × Completion.PositiveTime :=
      (ASDGeometry.endBoundaryPoint G e p₀ hp,p₀.2)
    obtain ⟨N,b,t,a,_,hzN,_,hb,ht,hVals,_,_,hBij,hRead⟩ :=
      OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates.same_actual_off_axis_end_uses_the_literal_boundary_chart_and_outward_time
        S s e z.val z.property p hpTime hEq.symm
    let c := extChartAt (𝓡 3) a
    let split : V → V3 × ℝ := fun y => (c (b y),(t y).val)
    let ep : V → UnitS3 × Completion.PositiveTime := fun y => ((b y).val,t y)
    let inc : Boundary K e → UnitS3 := Subtype.val
    let sb (w : V) : TangentSpace (𝓡 3) (b z.val) :=
      mfderiv 𝓘(ℝ,V) (𝓡 3) b z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w)
    let st (w : V) : ℝ := dt z.val w
    let native (w : V) : TangentSpace Completion.ambientEndModel (ep z.val) :=
      (mfderiv (𝓡 3) (𝓡 3) inc (b z.val) (sb w),st w)
    obtain ⟨aT,haT⟩ := (hBij z.val hzN).2 (0,1)
    change fderiv ℝ split z.val aT = (0,1) at haT
    have hTime : st aT = 1 :=
      ((hRead z.val hzN aT).2.1).symm.trans (congrArg Prod.snd haT)
    have hzFirst :
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b z.val)))
          (mfderiv (𝓡 3) 𝓘(ℝ,V3) c (b z.val) (sb aT)) = 0 :=
      ((hRead z.val hzN aT).1).symm.trans (congrArg Prod.fst haT)
    have hzChart : mfderiv (𝓡 3) 𝓘(ℝ,V3) c (b z.val) (sb aT) = 0 := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b z.val))).injective
      simpa only [map_zero] using hzFirst
    have hzSpace : sb aT = 0 := by
      have hB := old_roundtrip a (b z.val) (hVals z.val hzN).2.2.1 (sb aT)
      change (show V3 from mfderiv 𝓘(ℝ,V3) (𝓡 3) c.symm (c (b z.val))
        (mfderiv (𝓡 3) 𝓘(ℝ,V3) c (b z.val) (sb aT))) = (show V3 from sb aT) at hB
      rw [hzChart, map_zero] at hB
      exact hB.symm
    have hNative : (show V3 × ℝ from native aT) = (0,1) := by
      simp only [native, hzSpace, map_zero, hTime]
    have hDu (w : V) :
        (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em (ep z.val) (native w)) =
          (show V4 from ASDGeometry.uniformizingDerivative G ν C.chart z.val w) := by
      obtain ⟨hE,hd⟩ := (hRead z.val hzN w).2.2
      exact (old_same_cast hE _).symm.trans hd
    have hPair (w : V) : m z.val aT w = dt z.val w := by
      have hProd := old_product G S.metricData hS.metric.2.2 C.chart z e (b z.val) (t z.val)
        (hVals z.val hzN).1 (hVals z.val hzN).2.1 aT w (sb aT) (sb w) (st aT) (st w)
        (hDu aT) (hDu w)
      have hzTensor : KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
          (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (b z.val) 0 (sb w) = 0 := by
        change BoundaryConeMetric.tensor (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
          (b z.val) 0 (sb w) = 0
        simp only [map_zero, zero_apply]
      exact (hPull z aT w).trans (by
        rw [hProd, hzSpace, hzTensor, hTime, zero_add, one_mul])
    have hEqT : aT = T z.val := by
      apply sub_eq_zero.mp
      apply metric_nonzero gc z.val
      have hPairT (w : V) : m z.val (T z.val) w = dt z.val w := hDual z.val hzO w
      have hDifference (w : V) : m z.val (aT - T z.val) w = 0 := by
        rw [map_sub, sub_apply, hPair, hPairT, sub_self]
      exact hDifference _
    have hEp : ep z.val = p₀ := Prod.ext (congrArg Subtype.val hb) ht
    have hOut :
        (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em p₀ (0,1)) =
          (show V4 from ASDGeometry.uniformizingDerivative G ν C.chart z.val aT) := by
      have hOut' := hDu aT
      change (show V4 from mfderiv Completion.ambientEndModel (𝓡 4) em (ep z.val)
        (show V3 × ℝ from native aT)) = _ at hOut'
      rw [hNative] at hOut'
      let ray (p : UnitS3 × Completion.PositiveTime) : V4 :=
        mfderiv Completion.ambientEndModel (𝓡 4) em p (0,1)
      exact (congrArg ray hEp.symm).trans hOut'
    refine ⟨?_, ?_⟩
    · exact (hDual z.val hzO _).trans (hEqT ▸ hTime)
    · have hpoint : ASDGeometry.endPoint G e p₀ hp = ASDAdjoint.coverPoint ν C.chart z :=
        Subtype.ext hEq
      refine ⟨hpoint, ?_⟩
      let w : V4 := ASDGeometry.uniformizingDerivative G ν C.chart z.val aT
      have hVal : (show V4 from ASDGeometry.endVector G e p₀ hp (0,1)) =
          (show V4 from ASDAdjoint.coverTangent ν C.chart z aT) := by
        calc
          _ = (show V4 from ASDGeometry.inclusionDerivativeInverse G
              (ASDGeometry.endPoint G e p₀ hp) w) :=
            congrArg (fun y : V4 => (show V4 from ASDGeometry.inclusionDerivativeInverse G
              (ASDGeometry.endPoint G e p₀ hp) y)) hOut
          _ = _ := congrArg (fun q : P => (show V4 from ASDGeometry.inclusionDerivativeInverse G q w)) hpoint
      exact (old_same_cast hpoint _).trans (hEqT ▸ hVal)
  run_tac liftM (recordBoundary "ACTUAL_OFF_AXIS_TIME_DIRECTION")
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hDense : O ⊆ closure (Ω ∩ O) := by
    intro x hx
    exact hO.closure_inter
      ⟨KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actual_full_source_subset_closure_off_axis
        ν C.chart hx.1,hx⟩
  have hUnit : Set.EqOn (fun x => m x (T x) (T x)) (fun _ => 1) O := by
    apply Set.EqOn.of_subset_closure (s := Ω ∩ O)
    · intro x hx
      obtain ⟨p,hp,hEq⟩ := hx.2.2
      exact (hOff ⟨x,hx.1⟩ hx.2 p hp hEq (hEq.symm ▸ hx.1.2)).1
    · exact (((original_cover_metric_linear_smooth gc).contDiffOn.clm_apply hT).clm_apply hT).continuousOn
    · exact continuousOn_const
    · exact inter_subset_right
    · exact hDense
  have hParallel := dual_is_parallel gc O hO time hSmooth (fun x hx v w => (hH x hx v w).1)
    T hT hDual
  refine ⟨gc, ?_⟩
  intro g mExact
  refine ⟨hPull,hO,hSmooth,hDeck,hH,T,hT,hDual,?_,hParallel,?_⟩
  · intro x hx
    exact ⟨hUnit hx,(hDual x hx _).symm.trans (hUnit hx)⟩
  · intro z hz p hpTime hEq hp
    exact (hOff z hz p hpTime hEq hp).2

run_cmd recordBoundary "ACTUAL_FULL_AXIS_UNIT_PARALLEL_TIME"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndHasItsActualUnitParallelTimeDirection
