import KnotHolonomy.ProofExecution20261113.OriginalEveryCompatibleEndCoefficientSeesThatSameStrongRamp
import KnotHolonomy.ProofExecution20261113.OriginalTheRawQuaternionReadingSuppliesTheEntireFixedNormalizedRamp
import KnotHolonomy.ProofExecution20261113.OriginalHermitianAndDeterminantForceEveryContinuousLiftToBeSpecialUnitary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open Function Bundle Manifold
open scoped Manifold BigOperators InnerProductSpace EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
open OriginalTheRawQuaternionReadingSuppliesTheEntireFixedNormalizedRamp

open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open private matrix_frame transport_special closed_read from
  KnotHolonomy.ProofExecution20261113.OriginalTheRawQuaternionReadingSuppliesTheEntireFixedNormalizedRamp

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow

universe u

theorem the_uncut_unit_row_forces_special_unitarity_on_the_whole_chosen_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    S.GeometryConditions →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (R : V → Matrix2),
    (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => R)) →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → P → Quaternion ℝ),
    (∀ z ∈ O, ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ 0 < ‖w e p‖ ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op (R z) (F s))) =
          op (ρ₀ (‖w e p‖⁻¹ • w e p)) (ASDReference.endCoefficient E e p s)) →
    ∀ z ∈ O, R z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P E op h U hG ρ₀ hρ ψ₀ hψ O ho _hb R hR Rel hae aBase w hraw
  have frame (e : Bool) (p : P) (hp : p ∈ U e) :
      ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, ∀ s, A s = ASDReference.endCoefficient E e p s := by
    obtain ⟨y, hy, he⟩ := hp
    have hoff : ASDGeometry.openEndMap (d := disk) e y ∉ Set.range (Completion.surfaceMap disk) := by
      rw [he]
      exact p.property
    have heq : ASDGeometry.endPoint G e y hoff = p := Subtype.ext he
    obtain ⟨A, hA, _⟩ :=
      (the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction
        S hG e y hy hoff).2.2
    rw [← heq]
    exact ⟨A, hA⟩
  obtain ⟨_, _, _, _, _, hsu, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ₀ ψ₀ hρ hψ
  have hcR : ContinuousOn R O := by
    intro z hz
    obtain ⟨W, hw, hzw, hwR⟩ := (hR z hz).1
    exact ((hwR 0).continuousOn.continuousAt (hw.mem_nhds hzw)).continuousWithinAt
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
    have hd : Continuous (Matrix.det : Matrix2 → ℂ) := continuous_id.matrix_det
    rw [show (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
      (unitary Matrix2 : Set Matrix2) ∩ Matrix.det ⁻¹' ({1} : Set ℂ) from by
        ext A'
        exact Matrix.mem_specialUnitaryGroup_iff]
    exact isClosed_unitary.inter (isClosed_singleton.preimage hd)
  apply closed_read ho hcR hclosed
  filter_upwards [hae, ae_restrict_mem ho.measurableSet] with z hrel hz
  obtain ⟨p, F, hf⟩ := hrel
  obtain ⟨e, hp, _, hw, hr⟩ := hraw z hz p F hf
  obtain ⟨A, hA⟩ := frame e p hp
  let B := F.symm.trans A
  let q := ‖w e p‖⁻¹ • w e p
  have hn : ‖q‖ = 1 := by
    unfold q
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hw.ne']
  have hq : ρ₀ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply (hsu _).mpr
    rw [Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
  have hact : ∀ s, B (op (R z) s) = op (ρ₀ q) (B s) := by
    intro s
    change A (F.symm (op (R z) s)) = op (ρ₀ q) (A (F.symm s))
    rw [hA, hA]
    have hs := hr (F.symm s)
    rw [F.apply_symm_apply] at hs
    exact hs
  obtain ⟨hl, hr', hd, iffT⟩ := matrix_frame op B
  exact transport_special _ (R z) (ρ₀ q) hl hr' hd ((iffT _ _).mpr hact) hq

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    S.GeometryConditions →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (R : V → Matrix2),
    (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => R)) →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → P → Quaternion ℝ),
    (∀ z ∈ O, ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ 0 < ‖w e p‖ ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op (R z) (F s))) =
          op (ρ₀ (‖w e p‖⁻¹ • w e p)) (ASDReference.endCoefficient E e p s)) →
    ∀ z ∈ O, R z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := the_uncut_unit_row_forces_special_unitarity_on_the_whole_chosen_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow
