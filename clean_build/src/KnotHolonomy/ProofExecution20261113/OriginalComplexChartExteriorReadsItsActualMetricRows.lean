import KnotHolonomy.ProofExecution20261113.OriginalScalarChartPullbackHasItsActualCyclicJet

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalScalarChartPullbackHasItsActualCyclicJet

namespace KnotHolonomy.ProofExecution20261113.OriginalComplexChartExteriorReadsItsActualMetricRows

/- Postcomposition acts on the values of the form, with the source
   still over the reals. The compositions on the target of the chart
   need only agree there, since the derivative is local. -/
private theorem complex_on_open_target
    (A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U)
    (hZA : ∀ y ∈ U, Z y = Complex.ofRealCLM.compContinuousAlternatingMap (A y)) :
    ContDiffOn ℝ ∞ Z U ∧
    ∀ z ∈ U, ∀ v : Fin 3 → Model 4,
      extDeriv Z z v = (extDeriv A z v : ℂ) := by
  let R := Model 4 [⋀^Fin 2]→L[ℝ] ℝ
  let C := Model 4 [⋀^Fin 2]→L[ℝ] ℂ
  let B : R →ₗ[ℝ] C :=
    ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ (Model 4) ℝ ℂ Complex.ofRealCLM
  let L := B.mkContinuous ‖Complex.ofRealCLM‖
    (fun d => Complex.ofRealCLM.norm_compContinuousAlternatingMap_le d)
  have hL (d : R) (v : Fin 2 → Model 4) : L d v = Complex.ofRealCLM (d v) := rfl
  have hZ : ContDiffOn ℝ ∞ Z U := by
    apply (L.contDiff.comp_contDiffOn hA).congr
    intro y hy
    exact hZA y hy
  refine ⟨hZ, ?_⟩
  intro z hz v
  have hnear : Z =ᶠ[𝓝 z] L ∘ A := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hZA y hy
  have hd : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hchain : fderiv ℝ Z z = L.comp (fderiv ℝ A z) :=
    hnear.fderiv_eq.trans (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change extDeriv Z z v = Complex.ofRealCLM (extDeriv A z v)
  unfold extDeriv
  rw [hchain, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.comp_apply, hL, map_zsmul]

/- The original frame is orthonormal for the physical metric. Its
   chart image is used only for evaluating the differential form. -/
private theorem metric_frame_inner
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
      g.tensor q (CovariantSobolev.metricFrame g q i)
        (CovariantSobolev.metricFrame g q j) = if i = j then 1 else 0 := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q i j
  let b := CFCMetricReadout.originalMetricONB g q
  let toNative := PhysicalTangentMetric.PhysicalTangent.toNative g q
  have hread (k : Fin 4) : toNative (b k) = CovariantSobolev.metricFrame g q k := by
    change toNative (CFCMetricReadout.originalMetricONB g q k) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) k]
    exact toNative.apply_symm_apply _
  have h := b.inner_eq_ite i j
  rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g] at h
  change g.tensor q (toNative (b i)) (toNative (b j)) = _ at h
  rw [hread, hread] at h
  exact h

/- Reordering a pair in slots one and two reverses the sign. This is
   needed for the second and fourth rows, where deleting a vector
   leaves the other three in increasing index order. -/
private theorem omitted_in_signed_order
    (d : Model 4 [⋀^Fin 3]→L[ℝ] ℂ) (v : Fin 4 → Model 4) (j : Fin 4) :
    ‖d (j.removeNth v)‖ =
      ‖![d ![v 1,v 2,v 3],d ![v 0,v 3,v 2],
         d ![v 0,v 1,v 3],d ![v 0,v 2,v 1]] j‖ := by
  have hswap (a b c : Model 4) : d ![a,c,b] = -d ![a,b,c] := by
    have ht : (![a,b,c] : Fin 3 → Model 4) ∘ Equiv.swap 1 2 = ![a,c,b] := by
      funext i
      fin_cases i <;> rfl
    rw [← ht]
    exact d.map_swap (v := ![a,b,c]) (i := 1) (j := 2) (by decide)
  fin_cases j
  · have ht : (0 : Fin 4).removeNth v = ![v 1,v 2,v 3] := by
      funext i
      fin_cases i <;> rfl
    change ‖d ((0 : Fin 4).removeNth v)‖ = ‖d ![v 1,v 2,v 3]‖
    rw [ht]
  · have ht : (1 : Fin 4).removeNth v = ![v 0,v 2,v 3] := by
      funext i
      fin_cases i <;> rfl
    change ‖d ((1 : Fin 4).removeNth v)‖ = ‖d ![v 0,v 3,v 2]‖
    rw [ht, hswap (v 0) (v 2) (v 3), norm_neg]
  · have ht : (2 : Fin 4).removeNth v = ![v 0,v 1,v 3] := by
      funext i
      fin_cases i <;> rfl
    change ‖d ((2 : Fin 4).removeNth v)‖ = ‖d ![v 0,v 1,v 3]‖
    rw [ht]
  · have ht : (3 : Fin 4).removeNth v = ![v 0,v 1,v 2] := by
      funext i
      fin_cases i <;> rfl
    change ‖d ((3 : Fin 4).removeNth v)‖ = ‖d ![v 0,v 2,v 1]‖
    rw [ht, hswap (v 0) (v 1) (v 2), norm_neg]

/-- The complex native coordinates read the four real cyclic first-jet
    components in the metric frame. The sum of their squares is the
    sum over the four omissions of that very frame. -/
theorem complex_chart_exterior_reads_its_actual_metric_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
  ∀ q : P,
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β p);
    let c := chartAt (Model 4) q;
    let t := extChartAt (𝓡 4) q;
    let z := c q;
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y;
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y);
    let f : TangentSpace (𝓡 4) q → Model 4 := fun v => mfderiv (𝓡 4) (𝓡 4) c q v;
    let E₀ := e q;
    let e₀ : Fin 4 → Model 4 := fun j => mfderiv (𝓡 4) (𝓡 4) c q (E₀ j);
    let J := CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q;
    IsOpen t.target ∧ z ∈ t.target ∧
    ContDiffOn ℝ ∞ a₀ t.target ∧ ContDiffAt ℝ ∞ a₀ z ∧
    (∀ i j, g.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
    (∀ v : Fin 2 → TangentSpace (𝓡 4) q, a₀ z (f ∘ v) = (β q v : ℂ)) ∧
    (∀ u v w : TangentSpace (𝓡 4) q, extDeriv a₀ z ![f u,f v,f w] =
      ((J ![u,v,w] + J ![v,w,u] + J ![w,u,v] : ℝ) : ℂ)) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![e₀ 1,e₀ 2,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv a₀ z ![e₀ 0,e₀ 1,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (W (readOne β q) j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) =
      ∑ j : Fin 4, (W (readOne β q) j) ^ 2 := by
  classical
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro V₃ F e Dref tensor readOne W β hβ q α c t z L a₀ f E₀ e₀ J
  let E : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
    fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm t.target y
  let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun y => (β (t.symm y)).compContinuousLinearMap (E y)
  obtain ⟨hA, _, hvalue, _, hjet⟩ :=
    scalar_chart_pullback_has_its_actual_cyclic_jet G g β hβ q
  have hopen : IsOpen t.target := isOpen_extChartAt_target q
  have hz : z ∈ t.target := t.map_source (mem_extChartAt_source q)
  have heq (y : Model 4) (hy : y ∈ t.target) : L y = E y := by
    dsimp only [L, E]
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hopen.mem_nhds hy)]
  have hread (y : Model 4) (hy : y ∈ t.target) :
      a₀ y = Complex.ofRealCLM.compContinuousAlternatingMap (A y) := by
    change (α (t.symm y)).compContinuousLinearMap (L y) = _
    rw [heq y hy]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  obtain ⟨hsmooth, hD⟩ := complex_on_open_target A a₀ t.target hopen hA hread
  have hcenter (v : Fin 2 → TangentSpace (𝓡 4) q) :
      a₀ z (f ∘ v) = (β q v : ℂ) := by
    rw [hread z hz]
    exact congrArg Complex.ofReal (hvalue v)
  have hcyclic (u v w : TangentSpace (𝓡 4) q) :
      extDeriv a₀ z ![f u,f v,f w] =
        ((J ![u,v,w] + J ![v,w,u] + J ![w,u,v] : ℝ) : ℂ) := by
    rw [hD z hz]
    exact congrArg Complex.ofReal (hjet u v w)
  have hrow (a b c : Fin 4) :
      extDeriv a₀ z ![e₀ a,e₀ b,e₀ c] =
        ((readOne β q (a,b,c) + readOne β q (b,c,a) + readOne β q (c,a,b) : ℝ) : ℂ) :=
    hcyclic (E₀ a) (E₀ b) (E₀ c)
  have hW (j : Fin 4) :
      ![extDeriv a₀ z ![e₀ 1,e₀ 2,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv a₀ z ![e₀ 0,e₀ 1,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (W (readOne β q) j : ℂ) := by
    fin_cases j
    · exact hrow 1 2 3
    · exact hrow 0 3 2
    · exact hrow 0 1 3
    · exact hrow 0 2 1
  refine ⟨hopen, hz, hsmooth, hsmooth.contDiffAt (hopen.mem_nhds hz),
    metric_frame_inner G g q, hcenter, hcyclic, hW, ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  rw [omitted_in_signed_order (extDeriv a₀ z) e₀ j, hW j, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
  ∀ q : P,
    let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β p);
    let c := chartAt (Model 4) q;
    let t := extChartAt (𝓡 4) q;
    let z := c q;
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y;
    let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun y => (α (t.symm y)).compContinuousLinearMap (L y);
    let f : TangentSpace (𝓡 4) q → Model 4 := fun v => mfderiv (𝓡 4) (𝓡 4) c q v;
    let E₀ := e q;
    let e₀ : Fin 4 → Model 4 := fun j => mfderiv (𝓡 4) (𝓡 4) c q (E₀ j);
    let J := CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q;
    IsOpen t.target ∧ z ∈ t.target ∧
    ContDiffOn ℝ ∞ a₀ t.target ∧ ContDiffAt ℝ ∞ a₀ z ∧
    (∀ i j, g.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
    (∀ v : Fin 2 → TangentSpace (𝓡 4) q, a₀ z (f ∘ v) = (β q v : ℂ)) ∧
    (∀ u v w : TangentSpace (𝓡 4) q, extDeriv a₀ z ![f u,f v,f w] =
      ((J ![u,v,w] + J ![v,w,u] + J ![w,u,v] : ℝ) : ℂ)) ∧
    (∀ j : Fin 4,
      ![extDeriv a₀ z ![e₀ 1,e₀ 2,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv a₀ z ![e₀ 0,e₀ 1,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (W (readOne β q) j : ℂ)) ∧
    (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) =
      ∑ j : Fin 4, (W (readOne β q) j) ^ 2 := complex_chart_exterior_reads_its_actual_metric_rows

end KnotHolonomy.ProofExecution20261113.OriginalComplexChartExteriorReadsItsActualMetricRows
