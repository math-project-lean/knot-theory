import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalScalarCartanRowIsRegularInTheActualMetricChart
import KnotHolonomy.ProofExecution20261113.OriginalLocalAlmostEverywhereRowsGiveTheSameRegularAndAxisRepresentatives
import KnotHolonomy.ProofExecution20261113.OriginalSmoothRepresentativesOfTheFourRowsGiveOneActualPhysicalCovector
import KnotHolonomy.ProofExecution20261113.OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric
import KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Classical _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.Elementwise
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113

open private glue_rows from KnotHolonomy.ProofExecution20261113.OriginalLocalAlmostEverywhereRowsGiveTheSameRegularAndAxisRepresentatives
open private chart_primitive from KnotHolonomy.ProofExecution20261113.OriginalOneClosedChartRepresentativeAndTheActualAxisLiftsProduceThePhysicalPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularRepresentativeCarriesEveryLocalScalarPrimitive

universe u

private theorem transfer_test_integral
    (W : Set (Model 4)) (ho : IsOpen W)
    (f g : Model 4 → ℝ) (he : ∀ᵐ z ∂volume.restrict W, f z = g z)
    (ψ : Model 4 → ℝ) (hψ : tsupport ψ ⊆ W) (v : Model 4) :
    (∫ z, f z * fderiv ℝ ψ z v) = (∫ z, g z * fderiv ℝ ψ z v) := by
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with z hz
  by_cases h : z ∈ W
  · exact congrArg (fun t : ℝ => t * fderiv ℝ ψ z v) (hz h)
  · have hzero : z ∉ tsupport ψ := fun ht => h (hψ ht)
    simp [fderiv_of_notMem_tsupport ℝ hzero]

theorem the_same_regular_representative_carries_every_local_scalar_primitive :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
        let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
        Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
  (∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let row := fun (i : Fin 4) (z : Model 4) =>
      β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i)
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    ((∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
        ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j)))) →
  let chart := fun p : P => extChartAt (𝓡 4) p;
  ∃ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ᵐ q ∂μ, ∀ v, α q v = β q v) ∧
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) ∧
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ e hGeom hFrame β htest hchart chart
  have hrows : ∀ p : P, ∃ H : Model 4 → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) (chart p).target) ∧
      (∀ᵐ w ∂volume.restrict (chart p).target, ∀ i, H w i = β ((chart p).symm w)
        (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i)) := by
    intro p
    exact glue_rows (chart p).target
      (fun w i => β ((chart p).symm w)
        (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))
      (OriginalEveryPhysicalScalarCartanRowIsRegularInTheActualMetricChart.every_physical_scalar_cartan_row_is_regular_in_the_actual_metric_chart.{u}
        S hGeom hFrame p β htest (hchart p))
  obtain ⟨α, he, hsmooth⟩ :=
    OriginalSmoothRepresentativesOfTheFourRowsGiveOneActualPhysicalCovector.smooth_representatives_of_the_four_rows_give_one_actual_physical_covector.{u}
      S hGeom hFrame β hrows
  refine ⟨α, he, hsmooth, ?_⟩
  intro q
  let c := chart q
  let a : Model 4 → Model 4 →L[ℝ] ℝ := fun z => (α (c.symm z)).comp (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm z)
  have ho : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) q
  have hq : c q ∈ c.target := mem_extChartAt_target q
  have ha : ContDiffOn ℝ ∞ a c.target := hsmooth q
  refine chart_primitive α q c.target a ho hq (Subset.refl _) ha ?_ (fun _ _ _ => rfl)
  refine OriginalAllSixWeakRowsForceTheDifferentialOfTheSameLocalRepresentativeToBeSymmetric.all_six_weak_rows_force_the_differential_of_the_same_local_representative_to_be_symmetric
    c.target ho a ha ?_
  intro b ψ hψ hc ht i j
  let J := fun x : P => ∀ v, α x v = β x v
  have hsrc : ∀ᵐ x ∂S.measure.restrict c.source, J x := ae_restrict_of_ae he
  have htarget : ∀ᵐ z ∂volume.restrict c.target, J (c.symm z) :=
    ((OriginalTheSamePhysicalNullSetsInEveryRegularChart.the_same_physical_null_sets_in_every_regular_chart.{u}
      S hGeom hFrame q).2.1 J).mp hsrc
  let row := fun (k : Fin 4) (z : Model 4) =>
    β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame q z k)
  have hrow (k : Fin 4) : ∀ᵐ z ∂volume.restrict c.target, a z (b k) = row k z := by
    filter_upwards [htarget] with z hz
    exact hz (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame q z k)
  have htransfer (l k : Fin 4) :
      (∫ z, a z (b k) * fderiv ℝ ψ z (b l)) =
      (∫ z, row k z * fderiv ℝ ψ z (b l)) :=
    transfer_test_integral c.target ho (fun z => a z (b k)) (row k) (hrow k) ψ ht (b l)
  exact (htransfer i j).trans (((hchart q).2 ψ hψ hc ht i j).2.trans (htransfer j i).symm)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ β : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
        let T := fun q => ∑ k : Fin 4, mvfderiv (𝓡 4) χ q (e q k) * β q (e q k);
        Integrable T μ ∧ (∫ q, T q ∂μ) = 0) →
  (∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let row := fun (i : Fin 4) (z : Model 4) =>
      β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i)
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    ((∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
        ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j)))) →
  let chart := fun p : P => extChartAt (𝓡 4) p;
  ∃ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ᵐ q ∂μ, ∀ v, α q v = β q v) ∧
    (∀ p : P, ContDiffOn ℝ ∞ (fun z => (α ((chart p).symm z)).comp
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (chart p).symm z)) (chart p).target) ∧
    (∀ q : P, ∃ (V : Set P) (u : P → ℝ),
      IsOpen V ∧ q ∈ V ∧ ∀ x ∈ V,
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ u x ∧
          mfderiv (𝓡 4) 𝓘(ℝ,ℝ) u x = α x) := the_same_regular_representative_carries_every_local_scalar_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularRepresentativeCarriesEveryLocalScalarPrimitive
