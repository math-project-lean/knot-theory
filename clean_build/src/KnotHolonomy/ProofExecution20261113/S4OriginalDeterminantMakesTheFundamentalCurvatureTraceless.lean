import KnotHolonomy.ProofExecution20261113.S4ActualCyclicConnectionLawSuppliesAxisCurvature
import KnotHolonomy.ProofExecution20261113.S4OriginalBivectorCurvatureInTheSameNormalHeatPatch

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalDeterminantMakesTheFundamentalCurvatureTraceless

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B784:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B744_AND_B765_IMPORTS"

private abbrev S4 := S4StereographicMetric.S4
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev C2 := ASDSectors.SU2Model

local instance gaugeChartedSpace : ChartedSpace KMat KMat := chartedSpaceSelf _

private theorem chartColumn_smoothAt (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (u₀ : C2) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x => Bundle.TotalSpace.mk' C2 x
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ x u₀)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let _ : MemTrivializationAtlas e :=
    (inferInstance : MemTrivializationAtlas (S4LocalTwistedCharts.fundamentalChart E a))
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' C2 x u₀) p := by
    rw [Bundle.contMDiffAt_section]
    exact contMDiffAt_const
  have h := hf.clm_bundle_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  congr 1
  rw [e.symmL_apply hx, e.symmL_apply hx]

private theorem constantChartGerm (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (u₀ : C2) :
    ∃ σ : (x : S4) → E.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
        (fun x => Bundle.TotalSpace.mk' C2 x (σ x)) ∧
      (∀ᶠ x in 𝓝 p, σ x = (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ x u₀) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (e.open_baseSet.mem_nhds hp)
  let σ : (x : S4) → E.Fiber x := fun x => χ x • e.symmL ℂ x u₀
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · simpa [σ, e] using χ.contMDiffAt.smul_section (chartColumn_smoothAt E a x (hχ hx) u₀)
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hn : y ∉ support χ := fun hs => hy (subset_closure hs)
        simpa [Function.mem_support] using hn
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := C2)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [σ, hy, Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [σ, hx, e]

private theorem mvfderiv_germ_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : S4} {f : S4 → Y} {a : Y} (he : f =ᶠ[𝓝 p] fun _ => a) :
    mvfderiv (𝓡 4) f p = 0 := by
  unfold mvfderiv
  rw [he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, Y)), mfderiv_const]
  simp

private theorem rankTwoDetColumns (x y : C2) :
    (x 0 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 1 - x 1 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 0) +
      ((EuclideanSpace.basisFun (Fin 2) ℂ 0) 0 * y 1 - (EuclideanSpace.basisFun (Fin 2) ℂ 0) 1 * y 0) =
      x 0 + y 1 := by
  simp [EuclideanSpace.basisFun_apply]

private theorem rankTwoDetUnit :
    (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 1 -
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) 1 * (EuclideanSpace.basisFun (Fin 2) ℂ 1) 0 = 1 := by
  simp [EuclideanSpace.basisFun_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem trace_mvfderiv_germ_zero {p : S4} {f : S4 → KMat}
    (hZero : (fun q : S4 => Matrix.trace (f q)) =ᶠ[𝓝 p] fun _ => (0 : ℂ))
    (v : TangentSpace (𝓡 4) p) :
    Matrix.trace (mvfderiv (𝓡 4) f p v) = 0 := by
  let L : KMat →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  by_cases hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, KMat) f p
  · have hL : MDifferentiableAt 𝓘(ℝ, KMat) 𝓘(ℝ, ℂ) L (f p) :=
      L.hasFDerivAt.differentiableAt.mdifferentiableAt
    have h := mvfderiv_comp_apply p hL hf v
    rw [mvfderiv_eq_fderiv, L.hasFDerivAt.fderiv] at h
    change mvfderiv (𝓡 4) (fun q => Matrix.trace (f q)) p v =
      Matrix.trace (mvfderiv (𝓡 4) f p v) at h
    rw [mvfderiv_germ_const hZero, _root_.zero_apply] at h
    exact h.symm
  · have hz : mvfderiv (𝓡 4) f p = 0 := by
      unfold mvfderiv
      rw [mfderiv_zero_of_not_mdifferentiableAt hf]
      simp
    rw [hz, _root_.zero_apply, Matrix.trace_zero]

set_option linter.unusedTactic false in
theorem the_original_determinant_makes_the_fundamental_curvature_traceless :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
    (a : S4StereographicMetric.S4),
  let S4 := S4StereographicMetric.S4;
  let C2 := ASDSectors.SU2Model;
  let chart := S4LocalTwistedCharts.fundamentalChart E a;
  (∀ p ∈ chart.baseSet, ∀ v w : C2,
    E.determinant p ![chart.symmL ℂ p v, chart.symmL ℂ p w] =
      v 0 * w 1 - v 1 * w 0) →
  (∀ (σ τ : (p : S4) → E.Fiber p),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun p => Bundle.TotalSpace.mk' C2 p (σ p)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, C2)) ∞
      (fun p => Bundle.TotalSpace.mk' C2 p (τ p)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      mvfderiv (𝓡 4) (fun x => E.determinant x ![σ x, τ x]) p v =
        E.determinant p ![A σ p v, τ p] + E.determinant p ![σ p, A τ p v]) →
  ∀ (p : S4) (hp : p ∈ chart.baseSet),
    (∀ v : TangentSpace (𝓡 4) p,
      Matrix.trace (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v) = 0) ∧
    ∀ v w : TangentSpace (𝓡 4) p,
      Matrix.trace
        (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
          E A hA hC a p hp (exteriorPower.ιMulti ℝ 2 ![v,w])) = 0 := by
  intro E A hA hC a S4 C2 chart hDet hDetLeibniz
  have hGammaTrace (p : S4) (hp : p ∈ chart.baseSet) (v : TangentSpace (𝓡 4) p) :
      Matrix.trace (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v) = 0 := by
    let e : Fin 2 → C2 := EuclideanSpace.basisFun (Fin 2) ℂ
    let frame : Fin 2 → (x : S4) → E.Fiber x := fun j x => chart.symmL ℂ x (e j)
    have hSections (j : Fin 2) := constantChartGerm E a p hp (e j)
    choose σ hσ hg using hSections
    have hDer (j : Fin 2) : A (σ j) p = A (frame j) p := by
      apply A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hσ j).contMDiffAt.mdifferentiableAt (by simp))
        ((chartColumn_smoothAt E a p hp (e j)).mdifferentiableAt (by simp)) Filter.univ_mem
      exact hg j
    have hdetGerm : (fun x => E.determinant x ![σ 0 x, σ 1 x]) =ᶠ[𝓝 p] fun _ => (1 : ℂ) := by
      filter_upwards [hg 0, hg 1, chart.open_baseSet.mem_nhds hp] with x hx0 hx1 hx
      change E.determinant x ![σ 0 x, σ 1 x] = 1
      rw [hx0, hx1, hDet x hx]
      exact rankTwoDetUnit
    have h := hDetLeibniz (σ 0) (σ 1) (hσ 0) (hσ 1) p v
    rw [mvfderiv_germ_const hdetGerm, _root_.zero_apply, hDer 0, hDer 1,
      (hg 0).self_of_nhds, (hg 1).self_of_nhds] at h
    let w₀ := chart.continuousLinearMapAt ℂ p (A (frame 0) p v)
    let w₁ := chart.continuousLinearMapAt ℂ p (A (frame 1) p v)
    have he₀ : chart.symmL ℂ p w₀ = A (frame 0) p v :=
      chart.symmL_continuousLinearMapAt hp _
    have he₁ : chart.symmL ℂ p w₁ = A (frame 1) p v :=
      chart.symmL_continuousLinearMapAt hp _
    change (0 : ℂ) = E.determinant p ![A (frame 0) p v, chart.symmL ℂ p (e 1)] +
      E.determinant p ![chart.symmL ℂ p (e 0), A (frame 1) p v] at h
    rw [← he₀, ← he₁, hDet p hp, hDet p hp, rankTwoDetColumns] at h
    have htrace : Matrix.trace (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v) = w₀ 0 + w₁ 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rfl
    exact htrace.trans h.symm
  run_tac do liftM (recordBoundary "ORIGINAL_DETERMINANT_GIVES_TRACELESS_GAMMA")
  intro p hp
  refine ⟨hGammaTrace p hp, ?_⟩
  intro v w
  let X : (q : S4) → TangentSpace (𝓡 4) q := FiberBundle.extend S4StereographicMetric.E4 v
  let Y : (q : S4) → TangentSpace (𝓡 4) q := FiberBundle.extend S4StereographicMetric.E4 w
  let γ (U : (q : S4) → TangentSpace (𝓡 4) q) (q : S4) : KMat :=
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (U q)
  have hTraceDerivative (U : (q : S4) → TangentSpace (𝓡 4) q)
      (z : TangentSpace (𝓡 4) p) :
      Matrix.trace (mvfderiv (𝓡 4) (γ U) p z) = 0 := by
    refine trace_mvfderiv_germ_zero ?_ z
    filter_upwards [chart.open_baseSet.mem_nhds hp] with q hq
    exact hGammaTrace q hq (U q)
  have hCurvature := (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact
    E A hA hC a p hp).1 v w
  change S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a p hp (exteriorPower.ιMulti ℝ 2 ![v,w]) =
    mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
      S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
        (_root_.VectorField.mlieBracket (𝓡 4) X Y p) +
      γ X p * γ Y p - γ Y p * γ X p at hCurvature
  rw [hCurvature]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  rw [hTraceDerivative Y (X p), hTraceDerivative X (Y p), hGammaTrace p hp,
    Matrix.trace_mul_comm (γ X p) (γ Y p)]
  simp

run_cmd recordBoundary "ORIGINAL_B210_CURVATURE_TRACE_ZERO"

end KnotHolonomy.ProofExecution20261113.S4OriginalDeterminantMakesTheFundamentalCurvatureTraceless
