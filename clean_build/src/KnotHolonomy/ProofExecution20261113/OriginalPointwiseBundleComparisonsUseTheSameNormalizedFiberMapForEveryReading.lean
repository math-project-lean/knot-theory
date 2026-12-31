import KnotHolonomy.ProofExecution20261113.OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (unitaryFrame)
open scoped InnerProductSpace
set_option maxHeartbeats 48000000
set_option maxRecDepth 20000
open OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open scoped Manifold
set_option maxHeartbeats 48000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwiseBundleComparisonsUseTheSameNormalizedFiberMapForEveryReading

universe u

theorem one_pointwise_family_preserves_the_bundle_forms_and_agrees_with_every_active_normalized_reading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) {ι : Type} [Fintype ι],
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (w : ι → P → ℝ) (D : ι → ∀ p : P, E.Fiber p →L[ℂ] E.Fiber p),
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      let B := fun p : P => ∑ i, (w i p : ℂ) • D i p
      let d := fun p : P => LinearMap.det (B p).toLinearMap
      let T := fun p : P => (((Real.sqrt (d p).re)⁻¹ : ℝ) : ℂ) • B p
      ∃ e : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ p v w, E.Hermitian p (e p v) (e p w) = E.Hermitian p v w) ∧
        (∀ p v w, E.Determinant p (e p v) (e p w) = E.Determinant p v w) ∧
        ∀ (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (R : ι → SU2 → Prop) (Q : Matrix2),
          (∀ i, w i p ≠ 0 → ∃! g, R i g) →
          (∀ U : ι → SU2, (∀ i, w i p ≠ 0 → R i (U i)) →
            Q = ∑ i, w i p • (U i : Matrix2)) →
          (∀ i, w i p ≠ 0 → ∀ g, R i g → ∀ x, op (g : Matrix2) (A x) = A (D i p x)) →
          0 < Q.det.re → N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
          (∀ x, op Q (A x) = A (B p x)) ∧ d p = Q.det ∧ 0 < (d p).re ∧
          LinearMap.det (T p).toLinearMap = 1 ∧
          (∀ x, e p x = T p x) ∧ (∀ x, op (N Q) (A x) = A (e p x)) := by
  classical
  intro Knot disk G E ι _ P w D op N B d T
  letI := G.ambientCharts
  let Good (p : P) (f : E.Fiber p ≃L[ℂ] E.Fiber p) : Prop :=
    (∀ v z, E.Hermitian p (f v) (f z) = E.Hermitian p v z) ∧
    (∀ v z, E.Determinant p (f v) (f z) = E.Determinant p v z)
  let Realizes (p : P) (f : E.Fiber p ≃L[ℂ] E.Fiber p) : Prop :=
    Good p f ∧ ∀ x, f x = T p x
  have hpoint (p : P) :
      ∃ f : E.Fiber p ≃L[ℂ] E.Fiber p, Good p f ∧
        ((∃ g, Realizes p g) → ∀ x, f x = T p x) := by
    by_cases h : ∃ g, Realizes p g
    · obtain ⟨g, hg, hvalue⟩ := h
      exact ⟨g, hg, fun _ => hvalue⟩
    · refine ⟨ContinuousLinearEquiv.refl ℂ (E.Fiber p), ?_, fun hp => (h hp).elim⟩
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  choose e he using hpoint
  refine ⟨e, fun p => (he p).1.1, fun p => (he p).1.2, ?_⟩
  intro p A R Q hex hsum hread hpos hspecial
  obtain ⟨hB, hd, hdpos, hnormalized, hdet, ⟨f, hf⟩, hinner, hforms⟩ :=
    the_same_normalized_sum_is_a_complex_linear_isometry_preserving_every_top_form_in_the_original_fiber
      A (fun i => w i p) (fun i => D i p) R Q hex hsum hread hpos hspecial
  have hvalue (x : E.Fiber p) : f x = T p x := hf x
  have hGood : Good p f.toContinuousLinearEquiv := by
    constructor
    · intro v z
      change inner ℂ (f v) (f z) = inner ℂ v z
      rw [hvalue, hvalue]
      exact hinner v z
    · intro v z
      let F : E.Fiber p [⋀^Fin 2]→ₗ[ℂ] ℂ :=
        (E.bundle.determinant p.val).toAlternatingMap
      change F ![f v, f z] = F ![v, z]
      rw [hvalue, hvalue]
      exact hforms F v z
  have hexact : ∀ x, e p x = T p x :=
    (he p).2 ⟨f.toContinuousLinearEquiv, hGood, hvalue⟩
  refine ⟨hB, hd, hdpos, hdet, hexact, ?_⟩
  intro x
  rw [hexact]
  exact hnormalized x

end KnotHolonomy.ProofExecution20261113.OriginalPointwiseBundleComparisonsUseTheSameNormalizedFiberMapForEveryReading
