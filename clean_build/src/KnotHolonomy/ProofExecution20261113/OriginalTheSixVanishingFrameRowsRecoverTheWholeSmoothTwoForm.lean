import KnotHolonomy.ProofExecution20261113.OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalTwoReducibleEndsHaveTrivialActualLowScalarKernel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSixVanishingFrameRowsRecoverTheWholeSmoothTwoForm

universe u

section Alternating

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

private theorem diagonal_zero
    (T : X [⋀^Fin 2]→L[ℝ] ℝ) (x : X) :
    T ![x,x] = 0 :=
  T.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)

private theorem reversed_zero
    (T : X [⋀^Fin 2]→L[ℝ] ℝ) (x y : X)
    (h : T ![x,y] = 0) :
    T ![y,x] = 0 := by
  have hs : (![x,y] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> simp
  have hneg : T (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = -T ![x,y] :=
    T.toAlternatingMap.map_swap ![x,y] (by decide : (0 : Fin 2) ≠ 1)
  rw [hs, h, neg_zero] at hneg
  exact hneg

/-- The fifth slot uses (3,1). Its opposite (1,3) comes from the
swap identity, just as for each of the other five slots. -/
private theorem all_ordered_pairs_zero
    (T : X [⋀^Fin 2]→L[ℝ] ℝ)
    (e : Fin 4 → X)
    (h : ∀ k : Fin 6,
      T ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)] = 0) :
    ∀ i j : Fin 4, T ![e i,e j] = 0 := by
  have h01 : T ![e 0,e 1] = 0 := h 0
  have h02 : T ![e 0,e 2] = 0 := h 1
  have h03 : T ![e 0,e 3] = 0 := h 2
  have h23 : T ![e 2,e 3] = 0 := h 3
  have h31 : T ![e 3,e 1] = 0 := h 4
  have h12 : T ![e 1,e 2] = 0 := h 5
  intro i j
  fin_cases i <;> fin_cases j
  · exact diagonal_zero T (e 0)
  · exact h01
  · exact h02
  · exact h03
  · exact reversed_zero T _ _ h01
  · exact diagonal_zero T (e 1)
  · exact h12
  · exact reversed_zero T _ _ h31
  · exact reversed_zero T _ _ h02
  · exact reversed_zero T _ _ h12
  · exact diagonal_zero T (e 2)
  · exact h23
  · exact reversed_zero T _ _ h03
  · exact h31
  · exact reversed_zero T _ _ h23
  · exact diagonal_zero T (e 3)

/-- Use the same basis in both slots of the underlying multilinear map.
This also handles an arbitrary input tuple, without any assumption that
the two entries of the tuple are distinct. -/
private theorem vanishes_on_basis_pairs
    (T : X [⋀^Fin 2]→L[ℝ] ℝ)
    (b : Module.Basis (Fin 4) ℝ X)
    (h : ∀ i j : Fin 4, T ![b i,b j] = 0) :
    T = 0 := by
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => b)
  intro d
  have hd : (fun i : Fin 2 => b (d i)) = ![b (d 0),b (d 1)] := by
    funext i
    fin_cases i <;> rfl
  change T (fun i : Fin 2 => b (d i)) = 0
  rw [hd]
  exact h (d 0) (d 1)

private theorem vanishes_from_six_coordinates
    (T : X [⋀^Fin 2]→L[ℝ] ℝ)
    (b : Module.Basis (Fin 4) ℝ X)
    (e : Fin 4 → X)
    (hb : ∀ i, b i = e i)
    (h : (WithLp.toLp 2 (fun k : Fin 6 =>
      T ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)]) :
        EuclideanSpace ℝ (Fin 6)) = 0) :
    T = 0 := by
  have hcomponent (k : Fin 6) :
      T ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v k) h
  apply vanishes_on_basis_pairs T b
  intro i j
  rw [hb i, hb j]
  exact all_ordered_pairs_zero T e hcomponent i j

end Alternating

section PhysicalBasis

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

/-- Transport the orthonormal basis back to the native tangent space.
No smoothness of this frame as a function of the base point is needed. -/
private theorem zero_in_metric_frame
    (g : SmoothMetric (n := 4) P) (q : P)
    (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (h : (WithLp.toLp 2 (fun k : Fin 6 =>
      T ![CovariantSobolev.metricFrame g q (ASDGeometry.pairFirst k),
        CovariantSobolev.metricFrame g q (ASDGeometry.pairSecond k)]) :
        EuclideanSpace ℝ (Fin 6)) = 0) :
    T = 0 := by
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let b := (CFCMetricReadout.originalMetricONB g q).toBasis.map e
  have hb (i : Fin 4) : b i = CovariantSobolev.metricFrame g q i := by
    change e (CFCMetricReadout.originalMetricONB g q i) = _
    have hi : CFCMetricReadout.originalMetricONB g q i =
        e.symm (CovariantSobolev.metricFrame g q i) :=
      congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
    rw [hi, e.apply_symm_apply]
  exact vanishes_from_six_coordinates T b (CovariantSobolev.metricFrame g q) hb h

end PhysicalBasis

section LocalRead

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/-- Use full support on the open source itself. Only the function valued
in the fixed model fiber needs to be continuous. -/
private theorem continuous_chart_zero
    [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [Measure.IsOpenPosMeasure μ]
    (p : P)
    (A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (hc : ContinuousOn A (extChartAt (𝓡 4) p).target)
    (hae : ∀ᵐ q ∂μ, q ∈ (extChartAt (𝓡 4) p).source →
      A (extChartAt (𝓡 4) p q) = 0) :
    ∀ q ∈ (extChartAt (𝓡 4) p).source, A (extChartAt (𝓡 4) p q) = 0 := by
  let c := extChartAt (𝓡 4) p
  have ho : IsOpen c.source := isOpen_extChartAt_source p
  have hsource : ContinuousOn c c.source :=
    continuousOn_extChartAt p
  have hmap : MapsTo c c.source c.target := fun _ hq => c.map_source hq
  have hcomp : ContinuousOn (A ∘ c) c.source :=
    hc.comp hsource hmap
  have hz : A ∘ c =ᵐ[μ.restrict c.source]
      (fun _ : P => (0 : Model 4 [⋀^Fin 2]→L[ℝ] ℝ)) := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem ho.measurableSet] with q hq hs
    exact hq hs
  have heq := Measure.eqOn_open_of_ae_eq hz ho hcomp continuousOn_const
  intro q hq
  exact heq hq

/-- Transport the zero equality in the dependent fiber before applying
the inverse derivative. In particular we do not cast a derivative to a
different tangent space by choosing an auxiliary trivialization. -/
private theorem zero_after_pullback
    (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    {q r : P} (hr : r = q)
    (L : Model 4 →L[ℝ] TangentSpace (𝓡 4) r)
    (hq : β q = 0) :
    (β r).compContinuousLinearMap L = 0 := by
  have hrzero : β r = 0 := by
    subst r
    exact hq
  apply ContinuousAlternatingMap.ext
  intro t
  exact congrArg (fun T : TangentSpace (𝓡 4) r [⋀^Fin 2]→L[ℝ] ℝ =>
    T (L ∘ t)) hrzero

private theorem zero_from_reconstruction
    (q : P) (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (A : Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (j : TangentSpace (𝓡 4) q →L[ℝ] Model 4)
    (hr : ∀ t : Fin 2 → TangentSpace (𝓡 4) q, A (j ∘ t) = T t)
    (hz : A = 0) :
    T = 0 := by
  apply ContinuousAlternatingMap.ext
  intro t
  exact (hr t).symm.trans
    (congrArg (fun B : Model 4 [⋀^Fin 2]→L[ℝ] ℝ => B (j ∘ t)) hz)

end LocalRead

/-- The a.e. statement and the continuity argument both use the original
measure on the complement. The chart only supplies a common target
space for the values and an exact reconstruction at its center. -/
private theorem everywhere_of_ae_zero :
    ∀ {K : Representative} {disk : ImmersedDisk K}
      (G : Completion.Geometry disk) (_g : ASDGeometry.Metric G),
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (μ : Measure P) [Measure.IsOpenPosMeasure μ]
      (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∀ᵐ q ∂μ, β q = 0) →
      ∀ p : P, β p = 0 := by
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro μ hfull β hs hae p
  let _ : BorelSpace P := ⟨rfl⟩
  let c := extChartAt (𝓡 4) p
  let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
    fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z
  let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun z => (β (c.symm z)).compContinuousLinearMap (E z)
  have hchart :=
    OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint.one_fixed_regular_chart_reads_the_physical_cyclic_jet_at_every_point
      G g β hs p
  have hsm : ContDiffOn ℝ ∞ A c.target := hchart.1
  have hlocal : ∀ᵐ q ∂μ, q ∈ c.source → A (c q) = 0 := by
    filter_upwards [hae] with q hq
    intro hsource
    exact zero_after_pullback β (c.left_inv hsource) (E (c q)) hq
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hzero : A (c p) = 0 :=
    continuous_chart_zero μ p A hsm.continuousOn hlocal p hp
  let j : TangentSpace (𝓡 4) p →L[ℝ] Model 4 :=
    mfderiv (𝓡 4) (𝓡 4) c p
  have hread : ∀ t : Fin 2 → TangentSpace (𝓡 4) p,
      A (c p) (j ∘ t) = β p t :=
    (hchart.2 p hp).2.1
  exact zero_from_reconstruction p (β p) (A (c p)) j hread hzero

theorem the_six_vanishing_frame_rows_recover_the_whole_smooth_two_form :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
    (∀ᵐ q ∂μ, readZero β q = 0) → ∀ q : P, β q = 0 := by
  intro K disk ν omega S hS G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ F e tensor readZero β hs hz
  let _ : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  let _ : BorelSpace P := ⟨rfl⟩
  let _ : Measure.IsOpenPosMeasure μ :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G g μ hS.volume
  have hae : ∀ᵐ q ∂μ, β q = 0 := by
    filter_upwards [hz] with q hq
    exact zero_in_metric_frame g q (β q) hq
  exact everywhere_of_ae_zero G g μ β hs hae

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
    (∀ᵐ q ∂μ, readZero β q = 0) → ∀ q : P, β q = 0 := the_six_vanishing_frame_rows_recover_the_whole_smooth_two_form.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSixVanishingFrameRowsRecoverTheWholeSmoothTwoForm
