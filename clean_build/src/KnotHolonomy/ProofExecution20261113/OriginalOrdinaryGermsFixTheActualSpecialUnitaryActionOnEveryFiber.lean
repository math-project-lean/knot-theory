import KnotHolonomy.ProofExecution20261113.OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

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
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
set_option maxHeartbeats 57000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
set_option maxHeartbeats 84000000
open scoped MatrixOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryGermsFixTheActualSpecialUnitaryActionOnEveryFiber

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)

/-- The singleton family uses the given matrix itself, so the normalization
of the matrix in the parent theorem has no effect on its action. -/
private theorem singleton_action
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model)
    (Y : Matrix2)
    (hY : Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∃ f : W ≃L[ℂ] W,
      (∀ v w, inner ℂ (f v) (f w) = inner ℂ v w) ∧
      (∀ (F : W [⋀^Fin 2]→ₗ[ℂ] ℂ) v w, F ![f v, f w] = F ![v, w]) ∧
      ∀ v, op Y (A v) = A (f v) := by
  intro op
  let w : Unit → ℝ := fun _ => 1
  let D : Unit → W →L[ℂ] W := fun _ =>
    A.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((op Y).comp A.toContinuousLinearEquiv.toContinuousLinearMap)
  let P : Unit → SU2 → Prop := fun _ g => (g : Matrix2) = Y
  have hex : ∀ i, w i ≠ 0 → ∃! g, P i g := by
    intro i _
    refine ⟨⟨Y, hY⟩, rfl, ?_⟩
    intro g hg
    exact Subtype.ext hg
  have hsum : ∀ U : Unit → SU2, (∀ i, w i ≠ 0 → P i (U i)) →
      Y = ∑ i, w i • (U i : Matrix2) := by
    intro U hU
    have hu : (U () : Matrix2) = Y := hU () one_ne_zero
    simp [w, hu]
  have hread : ∀ i, w i ≠ 0 → ∀ g, P i g →
      ∀ x, op (g : Matrix2) (A x) = A (D i x) := by
    intro i _ g hg x
    change (g : Matrix2) = Y at hg
    rw [hg]
    change op Y (A x) = A (A.symm (op Y (A x)))
    exact (A.apply_symm_apply _).symm
  have hdet : Y.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hY).2
  have hpos : 0 < Y.det.re := by
    rw [hdet, Complex.one_re]
    exact zero_lt_one
  let N : Matrix2 → Matrix2 := fun M => (Real.sqrt M.det.re)⁻¹ • M
  have hN : N Y = Y := by
    simp [N, hdet]
  have hspecial : N Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [hN]
    exact hY
  obtain ⟨_, _, _, hnormalized, _, ⟨e, he⟩, hinner, halt⟩ :=
    the_same_normalized_sum_is_a_complex_linear_isometry_preserving_every_top_form_in_the_original_fiber
      A w D P Y hex hsum hread hpos hspecial
  refine ⟨e.toContinuousLinearEquiv, ?_, ?_, ?_⟩
  · intro v z
    change inner ℂ (e v) (e z) = inner ℂ v z
    rw [he, he]
    exact hinner v z
  · intro F v z
    change F ![e v, e z] = F ![v, z]
    rw [he, he]
    exact halt F v z
  · intro v
    change op Y (A v) = A (e v)
    rw [he]
    exact (congrArg (fun M => op M (A v)) hN.symm).trans (hnormalized v)

/-- A full frame detects equality of the two matrices on a single fiber. -/
private theorem matrix_detected_by_action
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model)
    (f : W ≃L[ℂ] W)
    (Y Z : Matrix2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ v, op Y (A v) = A (f v)) →
    (∀ v, op Z (A v) = A (f v)) →
    Y = Z := by
  intro op hY hZ
  apply op.injective
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := A.surjective x
  exact (hY v).trans (hZ v).symm

/-- The predicate can depend on the chart point in an arbitrary way.
Only the two matrix functions need to be continuous. -/
private theorem common_reading_on_intersection
    (C : Model 4 → Matrix2 → Prop)
    (D D' : Set (Model 4))
    (M M' : Model 4 → Matrix2)
    (hD : IsOpen D)
    (hD' : IsOpen D')
    (hc : ContinuousOn M D)
    (hc' : ContinuousOn M' D')
    (hm : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, C z (M z))
    (hm' : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D', C z (M' z))
    (hu : ∀ z ∈ D ∩ D', ∀ Y Z, C z Y → C z Z → Y = Z) :
    EqOn M M' (D ∩ D') := by
  let μ : Measure (Model 4) := volume
  have hleft : D ∩ D' ⊆ D := inter_subset_left
  have hright : D ∩ D' ⊆ D' := inter_subset_right
  have hm₁ : ∀ᵐ z ∂μ.restrict (D ∩ D'), C z (M z) :=
    ae_restrict_of_ae_restrict_of_subset hleft hm
  have hm₂ : ∀ᵐ z ∂μ.restrict (D ∩ D'), C z (M' z) :=
    ae_restrict_of_ae_restrict_of_subset hright hm'
  have hopen : IsOpen (D ∩ D') := hD.inter hD'
  have hmem : ∀ᵐ z ∂μ.restrict (D ∩ D'), z ∈ D ∩ D' :=
    ae_restrict_mem hopen.measurableSet
  have hagree : M =ᵐ[μ.restrict (D ∩ D')] M' := by
    filter_upwards [hmem, hm₁, hm₂] with z hz h₁ h₂
    exact hu z hz (M z) (M' z) h₁ h₂
  exact Measure.eqOn_open_of_ae_eq hagree hopen
    (hc.mono hleft) (hc'.mono hright)

/-- On each fiber, compatibility lets a single special unitary
prescription realize all the others. -/
private theorem realize_fiber_prescriptions
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    ∀ (q : ASDGeometry.Complement G)
      (R : (E.Fiber q ≃ₗᵢ[ℂ] SU2Model) → Matrix2 → Prop),
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      let Reads := fun (A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
        (Y : Matrix2) (f : E.Fiber q ≃L[ℂ] E.Fiber q) =>
          ∀ v, op Y (A v) = A (f v)
      (∀ A Y, R A Y → Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ A Y, R A Y → ∀ B Z, R B Z → ∀ f, Reads A Y f → Reads B Z f) →
      ∃ f : E.Fiber q ≃L[ℂ] E.Fiber q,
        (∀ v w, E.Hermitian q (f v) (f w) = E.Hermitian q v w) ∧
        (∀ v w, E.Determinant q (f v) (f w) = E.Determinant q v w) ∧
        (∀ A Y, R A Y → Reads A Y f) := by
  let := G.ambientCharts
  intro q R op Reads hspecial hcompat
  by_cases h : ∃ A Y, R A Y
  · obtain ⟨A, Y, hAY⟩ := h
    obtain ⟨f, hinner, halt, hf⟩ :=
      singleton_action A Y (hspecial A Y hAY)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro v w
      change inner ℂ (f v) (f w) = inner ℂ v w
      exact hinner v w
    · intro v w
      let F : E.Fiber q [⋀^Fin 2]→ₗ[ℂ] ℂ :=
        (E.bundle.determinant q.val).toAlternatingMap
      change F ![f v, f w] = F ![v, w]
      exact halt F v w
    · intro B Z hBZ
      exact hcompat A Y hAY B Z hBZ f hf
  · refine ⟨ContinuousLinearEquiv.refl ℂ (E.Fiber q), ?_, ?_, ?_⟩
    · intro v w
      rfl
    · intro v w
      rfl
    · intro A Y hAY
      exact (h ⟨A, Y, hAY⟩).elim

theorem a_continuous_ordinary_reading_of_the_same_almost_everywhere_action_fixes_every_prescribed_value_at_its_center :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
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
    let X := ASDWeightedGauge.OriginalTotal E
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let Reads := fun (q : P) (A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber q ≃L[ℂ] E.Fiber q) => ∀ v, op Y (A v) = A (f v)
    ∀ (R : ∀ q : P, (E.Fiber q ≃ₗᵢ[ℂ] SU2Model) → Matrix2 → Prop)
      (g : ∀ q : P, E.Fiber q ≃L[ℂ] E.Fiber q),
      (∀ a A Y, R a A Y →
        Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∃ (D : Set (Model 4)) (M : Model 4 → Matrix2),
          IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
          (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧ ContinuousOn M D ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
            let q := (χ a).symm z
            ∀ h : q ∈ (T a).baseSet, Reads q (J.unitaryFrame a q h) (M z) (g q)) ∧
          (∀ h : a ∈ (T a).baseSet, ∀ f, Reads a A Y f ↔
            Reads a (J.unitaryFrame a a h) (M (χ a a)) f)) →
      ∃ f : ∀ q : P, E.Fiber q ≃L[ℂ] E.Fiber q,
        (∀ q v w, E.Hermitian q (f q v) (f q w) = E.Hermitian q v w) ∧
        (∀ q v w, E.Determinant q (f q v) (f q w) = E.Determinant q v w) ∧
        (∀ q A Y, R q A Y → Reads q A Y (f q)) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X op χ T Reads R g hR
  have compat (a : P)
      (A : E.Fiber a ≃ₗᵢ[ℂ] SU2Model) (Y : Matrix2) (hA : R a A Y)
      (B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model) (Z : Matrix2) (hB : R a B Z)
      (f : E.Fiber a ≃L[ℂ] E.Fiber a) :
      Reads a A Y f → Reads a B Z f := by
    intro hf
    obtain ⟨_, D, M, hD, ha, _, hbase, hc, hm, hcenter⟩ := hR a A Y hA
    obtain ⟨_, D', M', hD', ha', _, _, hc', hm', hcenter'⟩ := hR a B Z hB
    let C := fun (z : Model 4) (U : Matrix2) =>
      let q := (χ a).symm z
      ∀ h : q ∈ (T a).baseSet, Reads q (J.unitaryFrame a q h) U (g q)
    have hu : ∀ z ∈ D ∩ D', ∀ U U', C z U → C z U' → U = U' := by
      intro z hz U U' hU hU'
      let q := (χ a).symm z
      have hq : q ∈ (T a).baseSet := hbase z hz.1
      let F := J.unitaryFrame a q hq
      have hleft : ∀ v, op U (F v) = F (g q v) := hU hq
      have hright : ∀ v, op U' (F v) = F (g q v) := hU' hq
      exact matrix_detected_by_action F (g q) U U' hleft hright
    have hsame : EqOn M M' (D ∩ D') :=
      common_reading_on_intersection C D D' M M' hD hD' hc hc' hm hm' hu
    have heq : M (χ a a) = M' (χ a a) :=
      hsame (show χ a a ∈ D ∩ D' from ⟨ha, ha'⟩)
    have hframe : a ∈ (T a).baseSet :=
      mem_baseSet_trivializationAt V (ASDAdjoint.Fiber E) a
    have hfirst : Reads a (J.unitaryFrame a a hframe) (M (χ a a)) f :=
      (hcenter hframe f).mp hf
    have hsecond : Reads a (J.unitaryFrame a a hframe) (M' (χ a a)) f := by
      rw [← heq]
      exact hfirst
    exact (hcenter' hframe f).mpr hsecond
  have hpoint (q : P) :
      ∃ f : E.Fiber q ≃L[ℂ] E.Fiber q,
        (∀ v w, E.Hermitian q (f v) (f w) = E.Hermitian q v w) ∧
        (∀ v w, E.Determinant q (f v) (f w) = E.Determinant q v w) ∧
        (∀ A Y, R q A Y → Reads q A Y f) := by
    have hspecial : ∀ A Y, R q A Y → Y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      fun A Y h => (hR q A Y h).1
    have hcompatible : ∀ A Y, R q A Y → ∀ B Z, R q B Z →
        ∀ f, Reads q A Y f → Reads q B Z f :=
      compat q
    exact realize_fiber_prescriptions E q (R q) hspecial hcompatible
  choose f hf using hpoint
  refine ⟨f, ?_, ?_, ?_⟩
  · intro q
    exact (hf q).1
  · intro q
    exact (hf q).2.1
  · intro q
    exact (hf q).2.2

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryGermsFixTheActualSpecialUnitaryActionOnEveryFiber
