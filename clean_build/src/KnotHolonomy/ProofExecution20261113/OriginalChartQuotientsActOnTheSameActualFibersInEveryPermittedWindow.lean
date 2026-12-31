import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxHeartbeats 46000000
open OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
set_option maxHeartbeats 63000000

namespace KnotHolonomy.ProofExecution20261113.OriginalChartQuotientsActOnTheSameActualFibersInEveryPermittedWindow

universe u

private theorem pull_back_family
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (B : W ≃ₗᵢ[ℂ] SU2Model) (u : ℕ → SU2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∃ d : ℕ → ℕ → W →L[ℂ] W, ∀ m n v,
      B (d m n v) = op (star (u m : Matrix2) * (u n : Matrix2)) (B v) := by
  intro op
  let f := fun m n => op (star (u m : Matrix2) * (u n : Matrix2))
  let d := fun m n => B.symm.conjStarAlgEquiv (f m n)
  refine ⟨d, ?_⟩
  intro m n v
  change B (B.symm (f m n (B v))) = f m n (B v)
  exact B.apply_symm_apply _

private theorem select_one_lift_for_all_indices
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (active : Prop) (good : Model 4 → Prop)
    (realizes : Model 4 → (W ≃ₗᵢ[ℂ] SU2Model) → Prop)
    (u : ℕ → Model 4 → SU2)
    (supply : active → ∃ y, good y ∧ ∃ B, realizes y B) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∃ d : ℕ → ℕ → W →L[ℂ] W, active →
      ∃ y, good y ∧ ∃ B, realizes y B ∧
        ∀ m n v, B (d m n v) = op (star (u m y : Matrix2) * (u n y : Matrix2)) (B v) := by
  intro op
  by_cases h : active
  · obtain ⟨y, hy, B, hB⟩ := supply h
    obtain ⟨d, hd⟩ := pull_back_family B (fun m => u m y)
    exact ⟨d, fun _ => ⟨y, hy, B, hB, hd⟩⟩
  · exact ⟨fun _ _ => 0, fun hp => (h hp).elim⟩

private theorem anchor_action
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type*}
    (a b : Γ → V) (Z : Γ → (W →L[ℂ] W))
    (hA : ∀ γ v, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A v) = A (Z γ v))
    (hB : ∀ γ v, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B v) = B (Z γ v))
    (d : W →L[ℂ] W) (M : Matrix2) (g : SU2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ v, B (d v) = op M (B v)) →
    (∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
      (∀ γ, a γ = σ (b γ)) →
      (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
      (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
      (∀ X Y, T₂ (X * Y) = T₂ X * T₂ Y) →
      (g : Matrix2) = T₂ M) →
    ∀ v, op (g : Matrix2) (A v) = A (d v) := by
  intro op hd hread
  obtain ⟨_, _, _, _, _, _, _, _, _, universal⟩ :=
    every_universal_reading_in_a_second_unitary_frame_recovers_the_same_fiber_endomorphism_and_determinant
      A B a b Z hA hB
  have htransport := (universal M g hread).2
  intro v
  calc
    op (g : Matrix2) (A v) = A (B.symm (op M (B v))) := htransport v
    _ = A (B.symm (B (d v))) := congrArg (fun w => A (B.symm w)) (hd v).symm
    _ = A (d v) := congrArg A (B.symm_apply_apply _)

private theorem physical_families_on_closed_supports :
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
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (U : I → ℕ → Model 4 → SU2),
      let q := fun i => proj i ∘ α i
      let lifts := fun i (K : Set M) => (α i ⁻¹' valid i) ∩ q i ⁻¹' K
      (∀ i,
        SameOriginalChartRows S x i (R i) (A₀ i) ∧ 0 < t i ∧
        (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i) ∧
        ∀ K : Set M, IsCompact K → K ⊆ closure (O i) →
          lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∃ D : I → ℕ → ℕ → ∀ p : P, E.Fiber p →L[ℂ] E.Fiber p,
        ∀ i (p : P), p.val ∈ closure (O i) →
          ∃ y ∈ B₂, q i y = p.val ∧
            ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i y) p A ∧
              ∀ m n v, A (D i m n p v) =
                op (star (U i m y : Matrix2) * (U i n y : Matrix2)) (A v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M B₂ Frame hG
  intro x R A₀ L t α O U q lifts hcharts op
  have family (i : I) (p : P) :
      ∃ d : ℕ → ℕ → E.Fiber p →L[ℂ] E.Fiber p, p.val ∈ closure (O i) →
        ∃ y ∈ B₂, q i y = p.val ∧
          ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i y) p A ∧
            ∀ m n v, A (d m n v) =
              op (star (U i m y : Matrix2) * (U i n y : Matrix2)) (A v) := by
    obtain ⟨hr, ht, ha, him, hs⟩ := hcharts i
    have hlift :=
      (actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
        S hG x i (R i) (A₀ i) (L i) (t i) (α i) (O i) hr ht ha him hs).2.1
    have supply : p.val ∈ closure (O i) →
        ∃ y, (y ∈ B₂ ∧ q i y = p.val) ∧
          ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i y) p A := by
      intro hp
      obtain ⟨y, hy, heq, A, hA⟩ := hlift p hp
      exact ⟨y, ⟨hy, heq⟩, A, hA⟩
    obtain ⟨d, hd⟩ :=
      select_one_lift_for_all_indices (W := E.Fiber p) (p.val ∈ closure (O i))
        (fun y => y ∈ B₂ ∧ q i y = p.val)
        (fun y => Frame i (α i y) p) (U i) supply
    refine ⟨d, ?_⟩
    intro hp
    obtain ⟨y, ⟨hy, heq⟩, A, hA, hv⟩ := hd hp
    exact ⟨y, hy, heq, A, hA, hv⟩
  choose d hd using family
  exact ⟨fun i m n p => d i p m n, hd⟩

theorem one_family_of_physical_endomorphisms_realizes_all_actual_active_gauge_quotients_in_every_anchor :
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
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (U : I → ℕ → Model 4 → SU2),
      let q := fun i => proj i ∘ α i
      let lifts := fun i (K : Set M) => (α i ⁻¹' valid i) ∩ q i ⁻¹' K
      (∀ i,
        SameOriginalChartRows S x i (R i) (A₀ i) ∧ 0 < t i ∧
        (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i) ∧
        ∀ K : Set M, IsCompact K → K ⊆ closure (O i) →
          lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      let Read := fun i γ z => obs i γ (α i z)
      let Reads := fun i j m n (z : Model 4) (g : SU2) =>
        ∀ y ∈ B₂, q j y = q i z →
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, Read i γ z = σ (Read j γ y)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
      ∃ D : I → ℕ → ℕ → ∀ p : P, E.Fiber p →L[ℂ] E.Fiber p,
        (∀ i (p : P), p.val ∈ closure (O i) →
          ∃ y ∈ B₂, q i y = p.val ∧
            ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i y) p A ∧
              ∀ m n v, A (D i m n p v) =
                op (star (U i m y : Matrix2) * (U i n y : Matrix2)) (A v)) ∧
        ∀ i (X : Set (Model 4)), IsOpen X → X ⊆ B₂ →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
            ∃ p : P, q i z = p.val ∧
              ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A ∧
                ∀ j, p.val ∈ closure (O j) → ∀ m n g, Reads i j m n z g →
                  ∀ v, op (g : Matrix2) (A v) = A (D j m n p v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M B₂ Frame hG
  intro x R A₀ L t α O U q lifts hcharts op Read Reads
  obtain ⟨D, hD⟩ :=
    physical_families_on_closed_supports S hG x R A₀ L t α O U hcharts
  refine ⟨D, hD, ?_⟩
  intro i X hX hsub
  obtain ⟨hr, ht, ha, him, hs⟩ := hcharts i
  have hevent :=
    (actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
      S hG x i (R i) (A₀ i) (L i) (t i) (α i) (O i) hr ht ha him hs).2.2
  filter_upwards [hevent X hX hsub] with z hz
  obtain ⟨p, hp, A, hA⟩ := hz
  refine ⟨p, hp, A, hA, ?_⟩
  intro j hj
  obtain ⟨y, hy, hq, B, hB, hv⟩ := hD j p hj
  have hsame : q j y = q i z := hq.trans hp.symm
  let Z := fun γ : ASDAdjoint.Section E =>
    ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p)
  let a := fun γ : ASDAdjoint.Section E => Read i γ z
  let b := fun γ : ASDAdjoint.Section E => Read j γ y
  have ha' : ∀ γ v, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A v) =
      A (Z γ v) := hA
  have hb' : ∀ γ v, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B v) =
      B (Z γ v) := hB
  intro m n g hread
  let Q : Matrix2 := star (U j m y : Matrix2) * (U j n y : Matrix2)
  have hchosen : ∀ v, B (D j m n p v) = op Q (B v) := hv m n
  exact anchor_action A B a b Z ha' hb' (D j m n p) Q g hchosen
    (hread y hy hsame)

end KnotHolonomy.ProofExecution20261113.OriginalChartQuotientsActOnTheSameActualFibersInEveryPermittedWindow
