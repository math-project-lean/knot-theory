import KnotHolonomy.ProofExecution20261113.OriginalTheScalarCartanRowsRequireOnlyRegularSmoothnessAndAnAxisExtension
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisRepresentativeOnlyNeedsTheSameAlmostEverywhereScalarRows

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open MeasureTheory KnotHolonomy.FullContracts20261013.CovariantSobolev

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalAlmostEverywhereRowsGiveTheSameRegularAndAxisRepresentatives

universe u

private theorem overlap
    {O V : Set (Model 4)} (ho : IsOpen O) (hv : IsOpen V)
    {F H B : Model 4 → Fin 4 → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun x => F x i) O)
    (hh : ∀ i, ContDiffOn ℝ ∞ (fun x => H x i) V)
    (ef : ∀ᵐ x ∂volume.restrict O, ∀ i, F x i = B x i)
    (eh : ∀ᵐ x ∂volume.restrict V, ∀ i, H x i = B x i) :
    EqOn F H (O ∩ V) := by
  intro x hx
  funext i
  have e : (fun z => F z i) =ᵐ[volume.restrict (O ∩ V)] (fun z => H z i) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show O ∩ V ⊆ O from inter_subset_left) ef,
      ae_restrict_of_ae_restrict_of_subset
      (show O ∩ V ⊆ V from inter_subset_right) eh] with z h₁ h₂
    exact (h₁ i).trans (h₂ i).symm
  exact Measure.eqOn_open_of_ae_eq e (ho.inter hv)
    ((hf i).continuousOn.mono inter_subset_left)
    ((hh i).continuousOn.mono inter_subset_right) hx

private theorem glue_rows (T : Set (Model 4)) (B : Model 4 → Fin 4 → ℝ)
    (h : ∀ x ∈ T, ∃ O : Set (Model 4), IsOpen O ∧ x ∈ O ∧ O ⊆ T ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = B w i)) :
    ∃ F : Model 4 → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => F w i) T) ∧
      (∀ᵐ w ∂volume.restrict T, ∀ i, F w i = B w i) := by
  classical
  choose O hO using (fun x : T => h x.val x.property)
  choose H hH using (fun x : T => (hO x).2.2.2)
  let F : Model 4 → Fin 4 → ℝ := fun x => if hx : x ∈ T then H ⟨x,hx⟩ x else 0
  have agree (x : T) : EqOn F (H x) (O x) := by
    intro z hz
    have hzt := (hO x).2.2.1 hz
    let y : T := ⟨z,hzt⟩
    unfold F
    rw [dite_eq_left hzt]
    exact overlap (B := B) (F := H y) (H := H x) (hO y).1 (hO x).1
      (hH y).1 (hH x).1 (hH y).2 (hH x).2 ⟨(hO y).2.1,hz⟩
  refine ⟨F, ?_, ?_⟩
  · intro i
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    let x : T := ⟨z,hz⟩
    refine ⟨O x, (hO x).1, (hO x).2.1, ?_⟩
    exact (((hH x).1 i).mono (show T ∩ O x ⊆ O x from inter_subset_right)).congr
      fun w hw => congrFun (agree x hw.2) i
  · have cover : T ⊆ ⋃ x : T, O x := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩, (hO ⟨z,hz⟩).2.1⟩
    obtain ⟨I,hI,hsub⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover
      O (fun x => (hO x).1) cover
    apply ae_restrict_of_ae_restrict_of_subset hsub
    apply (ae_restrict_biUnion_iff O hI _).2
    intro x _
    filter_upwards [ae_restrict_mem (μ := volume) (hO x).1.measurableSet,
      (hH x).2] with z hz he
    intro i
    exact (congrFun (agree x hz) i).trans (he i)

private def synthesize (a : Fin 4 → ℝ) : Model 4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, a i • (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)

private theorem synthesize_apply (a : Fin 4 → ℝ) (x : Model 4) :
    synthesize a x = ∑ i : Fin 4, a i * x i := by
  unfold synthesize
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change a i • (x i : ℝ) = a i * x i
  exact smul_eq_mul _ _

private theorem synthesize_smooth
    (U : Set (Model 4)) (H : Model 4 → Fin 4 → ℝ)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U) :
    ContDiffOn ℝ ∞ (fun w => synthesize (H w)) U := by
  let term : Fin 4 → Model 4 → Model 4 →L[ℝ] ℝ :=
    fun i w => H w i • (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ContDiffOn ℝ ∞ (term i) U := by
    intro i _
    exact (hH i).smul contDiffOn_const
  exact ContDiffOn.sum (f := term) hs

private theorem expand_covector
    (L : Model 4 →L[ℝ] ℝ) (x : Model 4) :
    L x = ∑ i : Fin 4, L (EuclideanSpace.basisFun (Fin 4) ℝ i) * x i := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hx : ∑ i : Fin 4, x i • b i = x := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
  calc
    L x = L (∑ i : Fin 4, x i • b i) := congrArg L hx.symm
    _ = ∑ i : Fin 4, L (b i) * x i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]

private theorem covector_of_basis_values
    (L : Model 4 →L[ℝ] ℝ) (a : Fin 4 → ℝ)
    (ha : ∀ i, L (EuclideanSpace.basisFun (Fin 4) ℝ i) = a i) :
    synthesize a = L := by
  apply ContinuousLinearMap.ext
  intro x
  rw [synthesize_apply, expand_covector L x]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t * x i) (ha i).symm

theorem local_almost_everywhere_rows_give_the_same_regular_and_axis_representatives :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ∀ x ∈ (c p).target, ∃ O : Set (Model 4),
      IsOpen O ∧ x ∈ O ∧ O ⊆ (c p).target ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = β ((c p).symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
    0 < ν →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
        ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
          (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
            H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i)))) →
    let r := fun (q : P) (i : Fin 4) => β q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := by
  intro K disk ν omega S hS hFrames G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro c β hrows hν hWeak hAxis r
  refine OriginalTheScalarCartanRowsRequireOnlyRegularSmoothnessAndAnAxisExtension.the_scalar_cartan_rows_require_only_regular_smoothness_and_an_axis_extension.{u}
    S hS hFrames β ?_ hν hWeak ?_
  · intro p
    exact glue_rows (c p).target
      (fun w i => β ((c p).symm w)
        (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i)) (hrows p)
  · refine OriginalTheActualAxisRepresentativeOnlyNeedsTheSameAlmostEverywhereScalarRows.the_actual_axis_representative_only_needs_the_same_almost_everywhere_scalar_rows.{u}
      S hS β hν ?_
    intro s C D φ j E x₀
    obtain ⟨r₁,hr,hball⟩ := hAxis s
    let W := Metric.ball x₀ r₁
    obtain ⟨hsub,H,hH,he⟩ := hball
    refine ⟨r₁,hr,hsub,fun x => synthesize (H x),synthesize_smooth W H hH,?_⟩
    filter_upwards [he] with x hx
    intro h v
    let z : D := ⟨x,h⟩
    let L : Model 4 →L[ℝ] ℝ := (β (φ z)).comp (j z)
    have hL : synthesize (H x) = L := covector_of_basis_values L (H x)
      (fun i => (hx h i).symm)
    exact DFunLike.congr_fun hL v

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let c := fun p : P => extChartAt (𝓡 4) p;
    ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ p : P, ∀ x ∈ (c p).target, ∃ O : Set (Model 4),
      IsOpen O ∧ x ∈ O ∧ O ⊆ (c p).target ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = β ((c p).symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
    0 < ν →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
        ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
          (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
            H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i)))) →
    let r := fun (q : P) (i : Fin 4) => β q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i) := local_almost_everywhere_rows_give_the_same_regular_and_axis_representatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLocalAlmostEverywhereRowsGiveTheSameRegularAndAxisRepresentatives
