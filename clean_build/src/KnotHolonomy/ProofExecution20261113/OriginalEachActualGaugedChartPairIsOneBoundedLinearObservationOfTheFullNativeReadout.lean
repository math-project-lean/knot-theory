import KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
import KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalPairsInOneActualFrameSupplyTheSixRescaledAlignedChartReadings
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)

open OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open private split_actual_matrix_reading from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom
open private section_at_pair from
  KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalPairsInOneActualFrameSupplyTheSixRescaledAlignedChartReadings
open scoped Classical
set_option maxHeartbeats 421000000
set_option maxRecDepth 98000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEachActualGaugedChartPairIsOneBoundedLinearObservationOfTheFullNativeReadout

universe u

private theorem recover_conjugate_from_matrix
    (A : Matrix2 →L[ℝ] V) (hA : ∀ x : V, A (matrixRead x) = x)
    (g : SU2) (x : V) :
    A ((g : Matrix2) * matrixRead x * star (g : Matrix2)) = actualAd g x := by
  have h : matrixRead (actualAd g x) =
      (g : Matrix2) * matrixRead x * star (g : Matrix2) :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 g x
  rw [← h]
  exact hA _

private theorem lift_matrix_observers
    (L : SU2 → ActualReadVector →L[ℝ] Matrix2)
    (c : ℝ) (hc : 0 ≤ c)
    (hL : ∀ g y, ‖L g y‖ ≤ c * ‖y‖) :
    ∃ J₀ : SU2 → ActualReadVector →L[ℝ] V,
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g, ‖J₀ g‖ ≤ C₀) ∧
      ∀ (g : SU2) (y : ActualReadVector) (x : V),
        L g y = (g : Matrix2) * matrixRead x * star (g : Matrix2) →
        J₀ g y = actualAd g x := by
  obtain ⟨A, hA⟩ := split_actual_matrix_reading
  refine ⟨fun g => A.comp (L g), ⟨‖A‖ * c, mul_nonneg A.opNorm_nonneg hc, ?_⟩, ?_⟩
  · intro g
    have hbound : ‖L g‖ ≤ c := (L g).opNorm_le_bound hc (hL g)
    exact (A.opNorm_comp_le (L g)).trans
      (mul_le_mul_of_nonneg_left hbound A.opNorm_nonneg)
  · intro g y x h
    change A (L g y) = actualAd g x
    rw [h]
    exact recover_conjugate_from_matrix A hA g x

private theorem observers_over_physical_point :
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
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    ∀ (i : I) (y : Model 4) (p : P),
      y ∈ valid i → proj i y = p.val →
      ∀ B, Frame i y p B →
      ∀ k l : Fin 4, ∃ L : SU2 → ActualReadVector →L[ℝ] V,
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g, ‖L g‖ ≤ C₀) ∧
        ∀ (g : SU2) (Y : ASDClosedGraph.TwoForm E),
          L g (readOriginalFullCurvature S Y p) = actualAd g (read i Y y k l) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid Frame i y p hy hp B hB k l
  have above : Sum.elim
      (fun a : P => (χ a).symm y = p)
      (fun s => ∃ hz : y ∈ atCover S s,
        ASDAdjoint.coverPoint ν (C s).chart ⟨y,hz⟩ = p) i := by
    cases i with
    | inl a =>
      exact Subtype.ext hp
    | inr s =>
      change ASDGeometry.uniformizingMap G ν (C s).chart y = p.val at hp
      have hz : y ∈ atCover S s := by
        refine ⟨hy, ?_⟩
        change ASDGeometry.uniformizingMap G ν (C s).chart y ∉ range (Completion.surfaceMap disk)
        rw [hp]
        exact p.property
      exact ⟨hz, Subtype.ext hp⟩
  obtain ⟨v, hv⟩ := section_at_pair S i y p above k l
  obtain ⟨M, c, hc, hM, _, hentry⟩ :=
    one_family_of_bounded_linear_observations_recovers_all_actual_unitary_matrix_entries_on_a_tangent_pair
      S p v B
  obtain ⟨L, hbound, hrecover⟩ := lift_matrix_observers M c hc hM
  refine ⟨L, hbound, ?_⟩
  intro g Y
  apply hrecover
  apply hentry
  obtain ⟨γ, hγ, hread⟩ := hv Y
  have hr : read i Y y k l = obs i γ y := by
    cases i <;> exact hread
  intro w
  rw [hr, ← hγ]
  exact hB γ w

private theorem read_without_complement_point :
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
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    ∀ (i : I) (y : Model 4), (¬ ∃ p : P, proj i y = p.val) →
      ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4), read i Y y k l = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj read i y h Y k l
  cases i with
  | inl a =>
    exact (h ⟨(χ a).symm y, rfl⟩).elim
  | inr s =>
    have haxis : y ∉ atCover S s := by
      intro hy
      exact h ⟨ASDAdjoint.coverPoint ν (C s).chart ⟨y,hy⟩, rfl⟩
    change (if hy : y ∈ atCover S s then actualOrdered S s Y ⟨y,hy⟩ k l else 0) = 0
    exact dite_eq_right haxis

theorem the_actual_two_form_readings_have_simultaneous_linear_observers_on_the_regular_and_the_axis_chart_even_at_the_missing_points :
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
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    ∀ (i : I) (α : E4 → E4) (D : Set E4) (fallback : P),
      let q := proj i ∘ α
      MapsTo α D (valid i) →
      (∀ z ∈ D, ∀ p : P, q z = p.val → ∃ B, Frame i (α z) p B) →
      ∃ (ρ : E4 → P) (J₀ : E4 → Fin 4 → Fin 4 → SU2 → ActualReadVector →L[ℝ] V),
        (∀ z ∈ D, ∀ p : P, q z = p.val → ρ z = p) ∧
        (∀ z ∈ D, (¬ ∃ p : P, q z = p.val) → ρ z = fallback ∧ ∀ k l g, J₀ z k l g = 0) ∧
        (∀ z ∈ D, ∀ k l, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g, ‖J₀ z k l g‖ ≤ C₀) ∧
        ∀ z ∈ D, ∀ (k l : Fin 4) (g : SU2) (Y : ASDClosedGraph.TwoForm E),
          J₀ z k l g (readOriginalFullCurvature S Y (ρ z)) = actualAd g (read i Y (α z) k l) ∧
          ‖J₀ z k l g (readOriginalFullCurvature S Y (ρ z))‖ = ‖read i Y (α z) k l‖ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid Frame i α D fallback q hmap hframe
  have pointwise : ∀ z : E4,
      ∃ (r : P) (L : Fin 4 → Fin 4 → SU2 → ActualReadVector →L[ℝ] V),
        z ∈ D →
        (∀ p : P, q z = p.val → r = p) ∧
        ((¬ ∃ p : P, q z = p.val) → r = fallback ∧ ∀ k l g, L k l g = 0) ∧
        (∀ k l, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g, ‖L k l g‖ ≤ C₀) ∧
        ∀ (k l : Fin 4) (g : SU2) (Y : ASDClosedGraph.TwoForm E),
          L k l g (readOriginalFullCurvature S Y r) = actualAd g (read i Y (α z) k l) := by
    intro z
    by_cases hz : z ∈ D
    · by_cases hex : ∃ p : P, q z = p.val
      · obtain ⟨p, hp⟩ := hex
        obtain ⟨B, hB⟩ := hframe z hz p hp
        have hpairs := observers_over_physical_point S i (α z) p (hmap hz) hp B hB
        choose L hL using hpairs
        refine ⟨p, L, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · intro p' hp'
          exact Subtype.ext (hp.symm.trans hp')
        · intro h
          exact (h ⟨p, hp⟩).elim
        · exact fun k l => (hL k l).1
        · exact fun k l => (hL k l).2
      · refine ⟨fallback, fun _ _ _ => 0, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · intro p hp
          exact (hex ⟨p, hp⟩).elim
        · exact fun _ => ⟨rfl, fun _ _ _ => rfl⟩
        · intro k l
          refine ⟨0, le_rfl, ?_⟩
          intro g
          exact le_of_eq ContinuousLinearMap.opNorm_zero
        · intro k l g Y
          have hzero : read i Y (α z) k l = 0 :=
            read_without_complement_point S i (α z) hex Y k l
          simp only [hzero, map_zero, _root_.zero_apply]
    · exact ⟨fallback, fun _ _ _ => 0, fun h => (hz h).elim⟩
  choose ρ J₀ h using pointwise
  refine ⟨ρ, J₀, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => (h z hz).1
  · exact fun z hz => (h z hz).2.1
  · exact fun z hz => (h z hz).2.2.1
  · intro z hz k l g Y
    have heq := (h z hz).2.2.2 k l g Y
    refine ⟨heq, ?_⟩
    rw [heq]
    exact (actualAd g).norm_map _

end KnotHolonomy.ProofExecution20261113.OriginalEachActualGaugedChartPairIsOneBoundedLinearObservationOfTheFullNativeReadout
