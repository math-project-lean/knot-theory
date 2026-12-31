import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalChartRowsAlreadyGiveTheEntireNormalizedGeometricCover
import KnotHolonomy.ProofExecution20261113.OriginalOneActualPhysicalLiftAlreadyFixesAllOrdinaryRowsOnTheEnds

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

namespace KnotHolonomy.ProofExecution20261113.OriginalActualPhysicalRowsAlreadySupplyAllOrdinaryAndBranchedWindows

universe u

theorem actual_physical_rows_already_supply_all_ordinary_and_branched_windows :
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
    (∀ s : Completion.Surface disk, ∃ R Aloc, SameOriginalChartRows S x (.inr s) R Aloc) →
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
  intro gmet μ ctr M proj valid₀ Phys hg hν x A hA hbranch
  refine OriginalTheOriginalChartRowsAlreadyGiveTheEntireNormalizedGeometricCover.the_original_chart_rows_already_give_the_entire_normalized_geometric_cover
    S hg hν x ?_
  rintro (a | s)
  ·
    let χ₁ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U₁ := χ₁.target ∩ (χ₁.symm ⁻¹' T.baseSet)
    have hU : IsOpen U₁ :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 4) a) T.open_baseSet
    have ha : χ₁ a ∈ U₁ := by
      refine ⟨mem_extChartAt_target a, ?_⟩
      change χ₁.symm (χ₁ a) ∈ T.baseSet
      rw [χ₁.left_inv (mem_extChartAt_source a)]
      exact mem_baseSet_trivializationAt V (ASDAdjoint.Fiber E) a
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
    have hclosed : Metric.closedBall (χ₁ a) (R / 2) ⊆ U₁ :=
      fun _ hz => hRU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
    obtain ⟨r, hs, hc, _⟩ :=
      OriginalOrdinaryFrameRecoversItsActualReferenceOneForm.the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
    let bRef := ASDDomains.coefficientBasis
    let D := fun (n : ℕ) (j : Fin 4) (z : Model 4) => r j z +
      ∑ l, CovariantWeakSobolev.tensorCoefficient V bRef (A n) a ![j] l z • bRef l
    exact ⟨R / 2, D, half_pos hR, hclosed, r, A, hA, hs, hc, rfl⟩
  · exact hbranch s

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
    (∀ s : Completion.Surface disk, ∃ R Aloc, SameOriginalChartRows S x (.inr s) R Aloc) →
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
        α '' Metric.closedBall (0 : X) 1 ⊆ Wloc := actual_physical_rows_already_supply_all_ordinary_and_branched_windows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualPhysicalRowsAlreadySupplyAllOrdinaryAndBranchedWindows
