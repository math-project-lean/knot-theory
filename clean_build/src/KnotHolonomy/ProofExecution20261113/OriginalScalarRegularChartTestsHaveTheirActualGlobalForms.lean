import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor

noncomputable section
open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsHaveTheirActualGlobalForms

universe u

def ExpectedWholeB2292 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := Model 4;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let T := E [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (p : P) (a : E → T),
    let chart := extChartAt (𝓡 4) p;
    ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
    let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,E) (fun x : P => chart x) q;
    let C := chart.symm '' tsupport a;
    let Q : Set M := Subtype.val '' C;
    ∃ β : F,
      IsCompact C ∧ IsCompact Q ∧
      (∀ q : P, q.val ∉ Q → β q = 0) ∧
      CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) ∧
      (∀ q : P, q ∈ chart.source → β q = (a (chart q)).compContinuousLinearMap (j q)) ∧
      ∀ (z : E), z ∈ chart.target → ∀ (i k : Fin 4),
        β (chart.symm z) ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i, KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
          a z ![EuclideanSpace.basisFun (Fin 4) ℝ i,EuclideanSpace.basisFun (Fin 4) ℝ k]


open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

local notation "E4" => Model 4

set_option maxHeartbeats 1200000 in
private theorem contDiffOn_evaluate_scalar_twoForm
    {U : Set E4} {a : E4 → E4 [⋀^Fin 2]→L[ℝ] ℝ} {v : E4 → Fin 2 → E4}
    (ha : ContDiffOn ℝ ∞ a U)
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z => v z i) U) :
    ContDiffOn ℝ ∞ (fun z => a z (v z)) U := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let coeff (z : E4) (i : Fin 2) (k : Fin 4) := (v z i) k
  let term (r : Fin 2 → Fin 4) (z : E4) :=
    (∏ i, coeff z i (r i)) * a z (fun i => B (r i))
  have hCoeff (i : Fin 2) (k : Fin 4) : ContDiffOn ℝ ∞ (fun z => coeff z i k) U := by
    let L : E4 →L[ℝ] ℝ := EuclideanSpace.proj k
    have hL : ContDiffOn ℝ ∞ (fun z => L (v z i)) U :=
      L.contDiff.fun_comp_contDiffOn (hv i)
    exact hL.congr (fun _ _ => rfl)
  have hTerm (r : Fin 2 → Fin 4) : ContDiffOn ℝ ∞ (term r) U := by
    have hProd : ContDiffOn ℝ ∞ (fun z => ∏ i, coeff z i (r i)) U :=
      contDiffOn_prod (fun i _ => hCoeff i (r i))
    have hEval : ContDiffOn ℝ ∞ (fun z => a z (fun i => B (r i))) U :=
      (ContinuousAlternatingMap.apply ℝ E4 ℝ (fun i => B (r i))).contDiff.comp_contDiffOn ha
    exact hProd.mul hEval
  have hSum : ContDiffOn ℝ ∞ (fun z => ∑ r : Fin 2 → Fin 4, term r z) U :=
    ContDiffOn.sum (fun r _ => hTerm r)
  apply hSum.congr
  intro z _
  have hExpand : v z = fun i => ∑ k, coeff z i k • B k := by
    funext i
    simpa only [coeff, B, EuclideanSpace.basisFun_repr] using (B.sum_repr (v z i)).symm
  calc
    a z (v z) = a z (fun i => ∑ k, coeff z i k • B k) := congrArg (a z) hExpand
    _ = ∑ r : Fin 2 → Fin 4, a z (fun i => coeff z i (r i) • B (r i)) :=
      (a z).map_sum (fun (i : Fin 2) (k : Fin 4) => coeff z i k • B k)
    _ = ∑ r : Fin 2 → Fin 4, term r z := by
      apply Finset.sum_congr rfl
      intro r _
      simpa only [term, smul_eq_mul] using
        (a z).map_smul_univ (fun i => coeff z i (r i)) (fun i => B (r i))

section DifferenceOfCharts

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

private theorem chart_transition_contDiffOn (p b : M) :
    ContDiffOn ℝ ∞ ((extChartAt (𝓡 4) p) ∘ (extChartAt (𝓡 4) b).symm)
      ((extChartAt (𝓡 4) b).target ∩
        (extChartAt (𝓡 4) b).symm ⁻¹' (extChartAt (𝓡 4) p).source) := by
  have hp : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (extChartAt (𝓡 4) p)
      (extChartAt (𝓡 4) p).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (x := p))
  exact (hp.comp ((contMDiffOn_extChartAt_symm (I := 𝓡 4) b).mono Set.inter_subset_left)
    (fun _ hx => hx.2)).contDiffOn

set_option maxHeartbeats 900000 in
private theorem chart_transition_reads_actual_frame (p b : M) (z : E4)
    (hz : z ∈ (extChartAt (𝓡 4) b).target)
    (hp : (extChartAt (𝓡 4) b).symm z ∈ (extChartAt (𝓡 4) p).source) (i : Fin 4) :
    (mfderiv (𝓡 4) 𝓘(ℝ,E4) (fun x : M => extChartAt (𝓡 4) p x)
      ((extChartAt (𝓡 4) b).symm z)) (chartFrame b z i) =
    (fderiv ℝ ((extChartAt (𝓡 4) p) ∘ (extChartAt (𝓡 4) b).symm) z)
      (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let ep := extChartAt (𝓡 4) p
  let eb := extChartAt (𝓡 4) b
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hp' : (eb.symm z) ∈ (chartAt E4 p).source := by
    simpa only [eb, extChartAt_source] using hp
  have hEp : MDifferentiableAt (𝓡 4) 𝓘(ℝ,E4) ep (eb.symm z) :=
    (contMDiffAt_extChartAt' (n := ∞) hp').mdifferentiableAt (by simp)
  have hEb : MDifferentiableAt 𝓘(ℝ,E4) (𝓡 4) eb.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) b z hz).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hz)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply z hEp hEb v
  rw [mfderiv_eq_fderiv] at hc
  exact hc.symm

private theorem actual_chart_derivative_on_its_frame (p : M) (z : E4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) (i : Fin 4) :
    (mfderiv (𝓡 4) 𝓘(ℝ,E4) (fun x : M => extChartAt (𝓡 4) p x)
      ((extChartAt (𝓡 4) p).symm z)) (chartFrame p z i) =
      EuclideanSpace.basisFun (Fin 4) ℝ i := by
  let ep := extChartAt (𝓡 4) p
  let u := EuclideanSpace.basisFun (Fin 4) ℝ i
  have hFrame : nativeChartCoordinateField (𝓡 4) p u (ep.symm z) = chartFrame p z i :=
    nativeChartCoordinateField_inverseChart (𝓡 4) p u hz
  have hInv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 4) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hInv
  have hValue := DFunLike.congr_fun hInv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
  simp only [ContinuousLinearMap.comp_apply] at hValue
  rw [← hFrame,
    nativeChartCoordinateField_inverseChart (𝓡 4) p u hz]
  exact hValue

end DifferenceOfCharts

set_option maxHeartbeats 1800000 in
set_option linter.style.haveILetI false in
/-- A compactly supported scalar coordinate 2-form pulls back to the original
regular chart and extends by zero as a smooth global form. -/
theorem the_original_scalar_regular_chart_tests_have_their_actual_global_forms :
    ExpectedWholeB2292.{u} := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E F T p a chart ha hSupp hTarget j C Q
  let β : F := fun q =>
    if q ∈ chart.source then (a (chart q)).compContinuousLinearMap (j q) else 0
  have hC : IsCompact C :=
    hSupp.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono hTarget)
  have hQ : IsCompact Q := hC.image continuous_subtype_val
  have hPull (q : P) (hq : q ∈ chart.source) :
      β q = (a (chart q)).compContinuousLinearMap (j q) := by
    simp [β, hq]
  have hZero (q : P) (hq : q ∉ C) : β q = 0 := by
    by_cases hq' : q ∈ chart.source
    · have hz : chart q ∉ tsupport a :=
        fun ht => hq ⟨chart q, ht, chart.left_inv hq'⟩
      rw [hPull q hq', image_eq_zero_of_notMem_tsupport hz]
      ext v
      simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    · simp [β, hq']
  have hSmooth : CovariantSobolev.SmoothTensor ℝ
      (fun q => (β q).toContinuousMultilinearMap) := by
    apply (original_smooth_iff_chart (n := 4) (M := P) (p := 2) ℝ _).mpr
    intro b index z hz
    let eb := extChartAt (𝓡 4) b
    let W := eb.target ∩ eb.symm ⁻¹' chart.source
    let Z := eb.target ∩ eb.symm ⁻¹' Cᶜ
    let τ : E → E := chart ∘ eb.symm
    have hOpenW : IsOpen W := (continuousOn_extChartAt_symm (I := 𝓡 4) b).isOpen_inter_preimage
      (isOpen_extChartAt_target b) (isOpen_extChartAt_source p)
    have hOpenZ : IsOpen Z := (continuousOn_extChartAt_symm (I := 𝓡 4) b).isOpen_inter_preimage
      (isOpen_extChartAt_target b) hC.isClosed.isOpen_compl
    apply ContDiffAt.contDiffWithinAt
    by_cases hSource : eb.symm z ∈ chart.source
    · have hzW : z ∈ W := ⟨hz, hSource⟩
      have hτ : ContDiffOn ℝ ∞ τ W := chart_transition_contDiffOn p b
      have hD : ContDiffOn ℝ ∞ (fderiv ℝ τ) W := hτ.fderiv_of_isOpen hOpenW (by simp)
      let v (x : E) (i : Fin 2) :=
        fderiv ℝ τ x (EuclideanSpace.basisFun (Fin 4) ℝ (index i))
      have hAt := ((contDiffOn_evaluate_scalar_twoForm (ha.comp_contDiffOn hτ)
        (v := v) (fun i => hD.clm_apply contDiffOn_const)) z hzW).contDiffAt (hOpenW.mem_nhds hzW)
      apply hAt.congr_of_eventuallyEq
      filter_upwards [hOpenW.mem_nhds hzW] with x hx
      change β (eb.symm x) (fun i => chartFrame b x (index i)) = a (τ x) (v x)
      rw [hPull _ hx.2]
      change a (τ x) (fun i => j (eb.symm x) (chartFrame b x (index i))) = a (τ x) (v x)
      apply congrArg (a (τ x))
      funext i
      exact chart_transition_reads_actual_frame p b x hx.1 hx.2 (index i)
    · have hzZ : z ∈ Z := ⟨hz, by
        rintro ⟨x, hx, h⟩
        exact hSource (h ▸ chart.map_target (hTarget hx))⟩
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hOpenZ.mem_nhds hzZ] with x hx
      change β (eb.symm x) (fun i => chartFrame b x (index i)) = 0
      rw [hZero _ hx.2]
      rfl
  refine ⟨β, hC, hQ, fun q hq => hZero q (fun h => hq ⟨q, h, rfl⟩), hSmooth, hPull, ?_⟩
  intro z hz i k
  rw [hPull _ (chart.map_target hz)]
  change a (chart (chart.symm z))
    (fun t => j (chart.symm z) (![chartFrame p z i, chartFrame p z k] t)) = _
  rw [chart.right_inv hz]
  apply congrArg (a z)
  funext t
  fin_cases t
  · exact actual_chart_derivative_on_its_frame p z hz i
  · exact actual_chart_derivative_on_its_frame p z hz k

end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartTestsHaveTheirActualGlobalForms
