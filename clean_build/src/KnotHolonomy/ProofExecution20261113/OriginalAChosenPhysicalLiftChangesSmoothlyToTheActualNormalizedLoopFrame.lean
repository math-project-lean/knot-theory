import KnotHolonomy.ProofExecution20261113.OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open private normalizedActualAdjoint_read_smoothAt from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private matrixOperator matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
set_option maxHeartbeats 52000000
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame

universe u

/-- Inverting the given change is smooth on its original domain. The inverse
used in the calculus theorem agrees there with the bundled isometric inverse. -/
private theorem inverse_change_smooth
    (D : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V)
    (hτ : ContDiffOn ℝ ∞
      (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D) :
    ContDiffOn ℝ ∞
      (fun z => (τ z).symm.toContinuousLinearEquiv.toContinuousLinearMap) D := by
  let A := fun z => (τ z).toContinuousLinearEquiv
  let F := fun z => (A z : V →L[ℝ] V)
  have hF : ContDiffOn ℝ ∞ F D := hτ
  have hinv : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse ∘ F) D := by
    intro z hz
    exact (contDiffAt_map_inverse (A z)).comp_contDiffWithinAt z (hF z hz)
  apply hinv.congr
  intro z _
  change ((A z).symm : V →L[ℝ] V) =
    ContinuousLinearMap.inverse (A z : V →L[ℝ] V)
  rw [ContinuousLinearMap.inverse_equiv]

/-- Recover one smooth change between the two readings. Its action is
specified on every fiber vector, including vectors given without a section. -/
private theorem change_between_readings
    (D : Set E4) (τ N : E4 → V ≃ₗᵢ[ℝ] V)
    (hτ : ContDiffOn ℝ ∞
      (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D)
    (hN : ContDiffOn ℝ ∞
      (fun z => (N z).toContinuousLinearEquiv.toContinuousLinearMap) D) :
    ∃ σ : E4 → V ≃ₗᵢ[ℝ] V,
      ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
      ∀ z, ∀ v : V, σ z (τ z v) = N z v := by
  let σ := fun z => (τ z).symm.trans (N z)
  refine ⟨σ, ?_, ?_⟩
  · have hi := inverse_change_smooth D τ hτ
    exact hN.clm_comp hi
  · intro z v
    change N z ((τ z).symm (τ z v)) = N z v
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- Smoothness of the normalized reading along the specified inverse chart.
Only points of the chart target inside the frame domain enter the argument. -/
private theorem normalized_reading_in_chart :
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
    ∀ (a b : P) (D : Set E4),
    let χ := extChartAt (𝓡 4) a
    let q := fun z => χ.symm z
    IsOpen D → D ⊆ χ.target →
    MapsTo q D (complementFrameDomain E b) →
    ∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      ContDiffOn ℝ ∞ (fun z => normalizedActualAdjointFrame E b (q z) (Y (q z))) D := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P a b D χ q hD hχ hframe Y hY
  have hq : ContMDiffOn 𝓘(ℝ,E4) (𝓡 4) ∞ q D :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono hχ
  intro z hz
  have hqz : ContMDiffAt 𝓘(ℝ,E4) (𝓡 4) ∞ q z :=
    (hq z hz).contMDiffAt (hD.mem_nhds hz)
  have hread := normalizedActualAdjoint_read_smoothAt E J b (q z)
    (hframe hz) Y (hY (q z))
  exact (hread.comp z hqz).contDiffAt.contDiffWithinAt

/-- The unitary is fixed before passing to matrices. Both inverse identities
and the conjugation formula use this same representative. -/
private theorem matrix_of_fixed_change
    (A : V ≃ₗᵢ[ℝ] V)
    (C : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hC : ∀ (x : V) (w : SU2Model),
      C (ASDAdjoint.AdjointFiber.toEnd SU2Model x (C.symm w)) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (A x) w) :
    let M := matrixOperator.symm (C : SU2Model →L[ℂ] SU2Model)
    M * star M = 1 ∧ star M * M = 1 ∧
      ∀ x : V, matrixRead (A x) = M * matrixRead x * star M := by
  intro M
  have hm : matrixOperator M = (C : SU2Model →L[ℂ] SU2Model) :=
    matrixOperator.apply_symm_apply _
  have hs : matrixOperator (star M) = (C.symm : SU2Model →L[ℂ] SU2Model) := by
    rw [map_star, hm]
    exact C.star_eq_symm
  refine ⟨?_, ?_, ?_⟩
  · apply matrixOperator.injective
    change matrixOperator (M * star M) = matrixOperator 1
    rw [map_mul, hm, hs, map_one]
    apply ContinuousLinearMap.ext
    intro w
    exact C.apply_symm_apply w
  · apply matrixOperator.injective
    change matrixOperator (star M * M) = matrixOperator 1
    rw [map_mul, hs, hm, map_one]
    apply ContinuousLinearMap.ext
    intro w
    exact C.symm_apply_apply w
  · intro x
    apply matrixOperator.injective
    change matrixOperator (matrixRead (A x)) = matrixOperator (M * matrixRead x * star M)
    rw [matrixOperator_read, map_mul, map_mul, hm, hs, matrixOperator_read]
    apply ContinuousLinearMap.ext
    intro w
    exact (hC x w).symm

/-- A compatible frame is tested only on actual sections. Realize the desired
model value first, then use the frame equation on the preimage of the test
vector under the normalized frame. -/
private theorem compare_actual_frames
    {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (p : ASDGeometry.Complement G)
    (A : V ≃ₗᵢ[ℝ] V)
    (B R : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
    (read : ASDAdjoint.Section E → V)
    (hreal : ∀ x : V, ∃ Y : ASDAdjoint.Section E, read Y = x)
    (hB : ∀ (Y : ASDAdjoint.Section E) (v : E.Fiber p),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (read Y) (B v) =
        B (ASDAdjoint.AdjointFiber.toEnd _ (Y p) v))
    (hR : ∀ Y : ASDAdjoint.Section E,
      ASDAdjoint.AdjointFiber.toEnd SU2Model (A (read Y)) =
        ASDAdjoint.conjugateInFrame E p R (Y p)) :
    let C := B.symm.trans R
    ∀ (x : V) (w : SU2Model),
      C (ASDAdjoint.AdjointFiber.toEnd SU2Model x (C.symm w)) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (A x) w := by
  intro C x w
  obtain ⟨Y, hY⟩ := hreal x
  let v := R.symm w
  have hinput : C.symm w = B v := rfl
  have houtput (y : E.Fiber p) : C (B y) = R y := by
    change R (B.symm (B y)) = R y
    rw [B.symm_apply_apply]
  rw [← hY, hinput, hB Y v, houtput, hR Y]
  rfl

theorem the_normalized_loop_reading_is_one_smooth_change_from_the_entire_chosen_lift_with_its_exact_unitary_matrix :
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
    ∀ (a b : P) (D : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V),
    let χ := extChartAt (𝓡 4) a
    let q := fun z => χ.symm z
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let R := restrictedFrame E b
    let U := normalizedActualAdjointFrame E b
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let read := fun z (Y : ASDAdjoint.Section E) =>
      τ z (T.continuousLinearMapAt ℝ (q z) (Y (q z)))
    let frame := fun z (B : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (Y : ASDAdjoint.Section E) (v : E.Fiber (q z)),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (read z Y) (B v) =
          B (ASDAdjoint.AdjointFiber.toEnd _ (Y (q z)) v)
    IsOpen D → D ⊆ χ.target → MapsTo q D T.baseSet →
    MapsTo q D (complementFrameDomain E b) →
    ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D →
    (∀ z ∈ D, ∃ B, frame z B) →
    ∃ σ : E4 → V ≃ₗᵢ[ℝ] V,
      ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
      ∀ z ∈ D,
        (∀ y : ASDAdjoint.Fiber E (q z),
          U (q z) y = σ z (τ z (T.continuousLinearMapAt ℝ (q z) y))) ∧
        (∀ x : V, ∃ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y ∧ read z Y = x) ∧
        (∃ M : Matrix2, M * star M = 1 ∧ star M * M = 1 ∧
          ∀ x : V, matrixRead (σ z x) = M * matrixRead x * star M) ∧
        ∀ B, frame z B →
          let M := op.symm ((B.symm.trans (R (q z))).toContinuousLinearEquiv.toContinuousLinearMap)
          ∀ x : V, matrixRead (σ z x) = M * matrixRead x * star M := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P a b D τ χ q T R U op read frame hD hχ hT hR hτ hframe
  let ρ : ∀ z, ASDAdjoint.Fiber E (q z) →L[ℝ] V :=
    fun z => (U (q z)).toContinuousLinearEquiv.toContinuousLinearMap
  have hq : ContinuousOn q D := (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hχ
  have hnormalized (z : E4) (v : ASDAdjoint.Fiber E (q z)) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (U (q z) v) =
        ASDAdjoint.conjugateInFrame E (q z) (R (q z)) v :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value
      E (q z) (R (q z))) v
  have hf (z : E4) (_hz : z ∈ D) :
      ∃ (L : ASDAdjoint.Fiber E (q z) ≃ₗᵢ[ℝ] V)
        (B : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model),
        (∀ v, ρ z v = L v) ∧ ∀ v, ASDAdjoint.AdjointFiber.toEnd _ (L v) =
          ASDAdjoint.conjugateInFrame E (q z) B v :=
    ⟨U (q z), R (q z), fun _ => rfl, hnormalized z⟩
  have hs (Y : ASDAdjoint.Section E) (hY : ASDAdjoint.SmoothSection E J Y) :
      ContDiffOn ℝ ∞ (fun z => ρ z (Y (q z))) D :=
    normalized_reading_in_chart S a b D hD hχ hR Y hY
  obtain ⟨N, hN, hvalue, _, hgerm⟩ :=
    smooth_readings_of_global_sections_recover_the_physical_ordinary_transition_and_each_constant_germ
      S a D q ρ hD hq hT hf hs
  obtain ⟨σ, hσ, hcomp⟩ := change_between_readings D τ N hτ hN
  refine ⟨σ, hσ, ?_⟩
  intro z hz
  have htransition (y : ASDAdjoint.Fiber E (q z)) :
      U (q z) y = σ z (τ z (T.continuousLinearMapAt ℝ (q z) y)) := by
    rw [hcomp z]
    exact hvalue z hz y
  have hreal (x : V) :
      ∃ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y ∧ read z Y = x := by
    obtain ⟨Y, hY, hnear, _⟩ := hgerm z hz ((τ z).symm x)
    refine ⟨Y, hY, ?_⟩
    have hp : T.continuousLinearMapAt ℝ (q z) (Y (q z)) = (τ z).symm x :=
      hnear.self_of_nhds
    change τ z (T.continuousLinearMapAt ℝ (q z) (Y (q z))) = x
    rw [hp, LinearIsometryEquiv.apply_symm_apply]
  have hall (x : V) : ∃ Y : ASDAdjoint.Section E, read z Y = x := by
    obtain ⟨Y, _, hy⟩ := hreal x
    exact ⟨Y, hy⟩
  have haction (Y : ASDAdjoint.Section E) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (σ z (read z Y)) =
        ASDAdjoint.conjugateInFrame E (q z) (R (q z)) (Y (q z)) := by
    have hy : U (q z) (Y (q z)) = σ z (read z Y) := htransition _
    rw [← hy]
    exact hnormalized z _
  have hmatrix (B : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model) (hB : frame z B) :
      let M := op.symm ((B.symm.trans (R (q z))).toContinuousLinearEquiv.toContinuousLinearMap)
      M * star M = 1 ∧ star M * M = 1 ∧
        ∀ x : V, matrixRead (σ z x) = M * matrixRead x * star M := by
    have hC := compare_actual_frames E (q z) (σ z) B (R (q z)) (read z)
      hall hB haction
    exact matrix_of_fixed_change (σ z) (B.symm.trans (R (q z))) hC
  refine ⟨htransition, hreal, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hframe z hz
    exact ⟨op.symm ((B.symm.trans (R (q z))).toContinuousLinearEquiv.toContinuousLinearMap),
      hmatrix B hB⟩
  · intro B hB
    exact (hmatrix B hB).2.2

end KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
