import KnotHolonomy.ProofExecution20261113.OriginalTheRawQuaternionReadingSuppliesTheEntireFixedNormalizedRamp
import KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompatibleEndCoefficientSeesThatSameStrongRamp

universe u

theorem every_compatible_end_coefficient_sees_that_same_strong_ramp :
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
    ∀ (R : V → Matrix2) (t : V → ℝ), ContDiffOn ℝ ∞ t O →
    (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => R)) →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → P → Quaternion ℝ) (Q : Bool → P → ℝ),
    (∀ z ∈ O, ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ t z = Q e p ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op (R z) (F s))) =
          op (ρ₀ (w e p)) (ASDReference.endCoefficient E e p s)) →
    (∀ e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      5 / 32 ≤ ‖(1 - Q e p) • w e p + Q e p • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ Z : V → Matrix2, (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z)) ∧
      (∀ z ∈ O, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ z ∈ O, ∀ p F, Rel z p F →
        ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
          ∀ s,
            let v := (1 - Q e p) • w e p + Q e p • (1 : Quaternion ℝ)
            ASDReference.endCoefficient E e p (F.symm (op (Z z) (F s))) =
              op (ρ₀ (‖v‖⁻¹ • v)) (ASDReference.endCoefficient E e p s) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P E op h U hG ρ₀ hρ ψ₀ hψ O ho hb R t ht hR Rel hae aBase w Q hraw hlower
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
  let Read := fun (z : V) (B : SU2Model ≃ₗᵢ[ℂ] SU2Model) (r : Quaternion ℝ) =>
    ∀ s, B (op (R z) s) = op (ρ₀ r) (B s)
  have transfer (z : V) (hz : z ∈ O) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (hf : Rel z p F) :
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ t z = Q e p ∧
        ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          (∀ s, A s = ASDReference.endCoefficient E e p s) ∧
          Read z (F.symm.trans A) (w e p) := by
    obtain ⟨e, hp, hh, he, hr⟩ := hraw z hz p F hf
    obtain ⟨A, hA⟩ := frame e p hp
    refine ⟨e, hp, hh, he, A, hA, ?_⟩
    intro s
    change A (F.symm (op (R z) s)) = op (ρ₀ (w e p)) (A (F.symm s))
    rw [hA, hA]
    have hs := hr (F.symm s)
    rw [F.apply_symm_apply] at hs
    exact hs
  have hm : ∀ᵐ z ∂(volume : Measure V).restrict O,
      ∃ B r, Read z B r ∧ 5 / 32 ≤ ‖(1 - t z) • r + t z • (1 : Quaternion ℝ)‖ ^ 2 := by
    filter_upwards [hae, ae_restrict_mem ho.measurableSet] with z hrel hz
    obtain ⟨p, F, hf⟩ := hrel
    obtain ⟨e, hp, hh, he, A, _, hr⟩ := transfer z hz p F hf
    refine ⟨F.symm.trans A, w e p, hr, ?_⟩
    rw [he]
    exact hlower e p hp hh
  let X := fun z => (1 - t z) • R z + t z • (1 : Matrix2)
  let Z := fun z => (Real.sqrt (X z).det.re)⁻¹ • X z
  have hZ := the_raw_quaternion_reading_supplies_the_entire_fixed_normalized_ramp
    ρ₀ hρ ψ₀ hψ O ho hb R t ht hR hm
  refine ⟨Z, fun z hz => (hZ z hz).2.1, fun z hz => (hZ z hz).2.2.1, ?_⟩
  intro z hz p F hf
  obtain ⟨e, hp, hh, he, A, hA, hr⟩ := transfer z hz p F hf
  refine ⟨e, hp, hh, ?_⟩
  intro s v
  have hs := (hZ z hz).2.2.2 (F.symm.trans A) (w e p) hr (F s)
  let r := (1 - t z) • w e p + t z • (1 : Quaternion ℝ)
  change A (F.symm (op (Z z) (F s))) = op (ρ₀ (‖r‖⁻¹ • r)) (A (F.symm (F s))) at hs
  have hv : r = v := by
    unfold r v
    rw [he]
  rw [F.symm_apply_apply, hv, hA, hA] at hs
  exact hs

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
    ∀ (R : V → Matrix2) (t : V → ℝ), ContDiffOn ℝ ∞ t O →
    (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => R)) →
    ∀ Rel : V → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop,
    (∀ᵐ z ∂(volume : Measure V).restrict O, ∃ p F, Rel z p F) →
    ∀ (aBase : ℕ) (w : Bool → P → Quaternion ℝ) (Q : Bool → P → ℝ),
    (∀ z ∈ O, ∀ p F, Rel z p F →
      ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧ t z = Q e p ∧
        ∀ s, ASDReference.endCoefficient E e p (F.symm (op (R z) (F s))) =
          op (ρ₀ (w e p)) (ASDReference.endCoefficient E e p s)) →
    (∀ e, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      5 / 32 ≤ ‖(1 - Q e p) • w e p + Q e p • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ Z : V → Matrix2, (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Z)) ∧
      (∀ z ∈ O, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ z ∈ O, ∀ p F, Rel z p F →
        ∃ e, p ∈ U e ∧ (aBase : ℝ) + 1 ≤ h p ∧
          ∀ s,
            let v := (1 - Q e p) • w e p + Q e p • (1 : Quaternion ℝ)
            ASDReference.endCoefficient E e p (F.symm (op (Z z) (F s))) =
              op (ρ₀ (‖v‖⁻¹ • v)) (ASDReference.endCoefficient E e p s) := every_compatible_end_coefficient_sees_that_same_strong_ramp.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompatibleEndCoefficientSeesThatSameStrongRamp
