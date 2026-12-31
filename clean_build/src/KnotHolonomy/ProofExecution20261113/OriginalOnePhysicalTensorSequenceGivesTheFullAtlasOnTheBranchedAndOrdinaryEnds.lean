import KnotHolonomy.ProofExecution20261113.OriginalActualPhysicalRowsAlreadySupplyAllOrdinaryAndBranchedWindows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open CovariantSobolev CobordismPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTensorSequenceGivesTheFullAtlasOnTheBranchedAndOrdinaryEnds

universe u

private theorem axis_center_window
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk) :
    let C := S.atlas.charts s
    let c := C.chart.chart.symm (Completion.surfaceMap disk s)
    ASDGeometry.normalProjection c = 0 ∧
      ∃ R : ℝ, 0 < R ∧
        Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource S.completion ν C.chart := by
  intro C c
  have ht : Completion.surfaceMap disk s ∈ C.chart.chart.target := S.atlas.covers_surface s
  have hs : c ∈ C.chart.chart.source := C.chart.chart.map_target ht
  have he : C.chart.chart c = Completion.surfaceMap disk s := C.chart.chart.right_inv ht
  have hz := (C.chart.surface_iff c hs).1 ⟨s, he.symm⟩
  have hc : ASDGeometry.normalProjection c = 0 := (original_normal_projection_zero_iff c).2 hz
  have hfixed : ASDGeometry.normalUniformizingCoordinates ν c = c := by
    have hZero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
      norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
    rw [ASDGeometry.normalUniformizingCoordinates, hc, hZero, map_zero, add_zero]
    ext i
    fin_cases i <;>
      simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left, hz.1, hz.2]
  have hmem : c ∈ ASDGeometry.uniformizingSource S.completion ν C.chart := by
    change ASDGeometry.normalUniformizingCoordinates ν c ∈ C.chart.chart.source
    rwa [hfixed]
  exact ⟨hc, Metric.nhds_basis_closedBall.mem_iff.mp
    ((ASDGeometry.uniformizingSource_isOpen S.completion ν C.chart).mem_nhds hmem)⟩

private theorem fixed_recovery :
    Function.LeftInverse originalModelAdjointCoefficientRecovery originalModelCommutatorBilinear := by
  intro v
  exact original_model_adjoint_coefficient_recovery_value
    AdjointModelIdentification.modelIdentification v

theorem one_physical_tensor_sequence_gives_the_full_atlas_on_the_branched_and_ordinary_ends :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    letI : MeasurableSpace P := borel _
    let gmet := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas gmet μ S.reference.val.val S.nativeAdjoint
        1 k (fun _ => 1) a A
    S.GeometryConditions → 0 < ν → ∀ x : ℕ → S.Configuration,
    ∀ A : ℕ → ASDAdjoint.CovariantTensor E 1, (∀ n, Phys (x n) (A n)) →
    (∀ s : Completion.Surface disk, ∃ R Aloc, SameOriginalChartRows S x (.inr s) R Aloc) ∧
    ∀ p₀ : M,
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (D : Set M) (O : Set X),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        p₀ ∈ D ∧ IsOpen D ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V k I C χ
  let _ : MeasurableSpace P := borel _
  intro gmet μ ctr M proj valid₀ Phys hg hν x A hA
  have hbranch : ∀ s : Completion.Surface disk,
      ∃ R Aloc, SameOriginalChartRows S x (.inr s) R Aloc := by
    intro s
    obtain ⟨hc, R, hR, hU⟩ := axis_center_window S s
    obtain ⟨Y, hY⟩ := hg.coverConnection s
    let Z := originalModelAdjointCoefficientRecovery
    let e := S4StereographicMetric.basis
    let D := fun (n : ℕ) (j : Fin 4) (z : Model 4) =>
      Z (Y z (e j)) + originalActualOffAxisCoverTensor E J (C s) 1 (A n) z ![e j]
    refine ⟨R, D, hR, hc, hU, ?_⟩
    intro n
    refine ⟨A n, Y, Z, hA n, hY, fixed_recovery, ?_, rfl⟩
    intro j z hz
    exact (OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient.same_original_model_skew_map_is_its_recovered_adjoint_action
      (Y z (e j)) (hY.2.1 z (hU (Metric.ball_subset_closedBall hz)) (e j))).symm
  exact ⟨hbranch,
    OriginalActualPhysicalRowsAlreadySupplyAllOrdinaryAndBranchedWindows.actual_physical_rows_already_supply_all_ordinary_and_branched_windows
      S hg hν x A hA hbranch⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    letI : MeasurableSpace P := borel _
    let gmet := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas gmet μ S.reference.val.val S.nativeAdjoint
        1 k (fun _ => 1) a A
    S.GeometryConditions → 0 < ν → ∀ x : ℕ → S.Configuration,
    ∀ A : ℕ → ASDAdjoint.CovariantTensor E 1, (∀ n, Phys (x n) (A n)) →
    (∀ s : Completion.Surface disk, ∃ R Aloc, SameOriginalChartRows S x (.inr s) R Aloc) ∧
    ∀ p₀ : M,
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (D : Set M) (O : Set X),
        let b₀ := ctr i
        let Wloc := Metric.ball b₀ R
        p₀ ∈ D ∧ IsOpen D ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc := one_physical_tensor_sequence_gives_the_full_atlas_on_the_branched_and_ordinary_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTensorSequenceGivesTheFullAtlasOnTheBranchedAndOrdinaryEnds
