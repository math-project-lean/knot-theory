import KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether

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

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
private abbrev actualVelocityOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualVelocityOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity

universe u

/-- Convert the native derivative on the complement to a derivative on the
ordinary patch. The vector sent through the inverse chart is exactly the one
obtained from the model tangent identification at x. -/
private theorem normalized_derivative_in_coordinates
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (x v : E4)
      (B : ASDGeometry.Complement G → V),
    let χ := extChartAt (𝓡 4) a
    let q := fun w => χ.symm w
    let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) q x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    x ∈ χ.target → ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) →
      DifferentiableAt ℝ (B ∘ q) x ∧
      fderiv ℝ (B ∘ q) x v = mvfderiv (𝓡 4) B (q x) u := by
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro a x v B χ q u hx hB
  have hq : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ q x :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hx)
  have hcomp : ContDiffAt ℝ ∞ (B ∘ q) x :=
    (hB.comp x hq).contDiffAt
  refine ⟨hcomp.differentiableAt (by simp), ?_⟩
  have hd := mvfderiv_comp_apply x (hB.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at hd
  simp only [ContinuousLinearMap.comp_apply] at hd
  change fderiv ℝ (B ∘ q) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) =
    mvfderiv (𝓡 4) B (q x) u at hd
  rw [ContinuousLinearEquiv.apply_symm_apply] at hd
  exact hd

/-- Use a single section for both derivatives. The two covariant expressions
read one value in the original fiber, so their relation uses the same change
as the relation between the section values on the neighborhood. -/
private theorem pair_of_section_readings
    {F : Type u} (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (x v : E4) (r₀ r₁ a : V)
    (A B : E4 → V) (L U : F → V) (value : F)
    (hD : IsOpen D) (hx : x ∈ D)
    (ha : A x = a) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hnear : ∀ y ∈ D, B y = σ y (A y))
    (hchange : ∀ y, U y = σ x (L y))
    (h₀ : fderiv ℝ A x v + bracket r₀ (A x) = L value)
    (h₁ : fderiv ℝ B x v + bracket r₁ (B x) = U value) :
    ∃ A B : E4 → V, A x = a ∧
      DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
      (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
      fderiv ℝ B x v + bracket r₁ (B x) = σ x (fderiv ℝ A x v + bracket r₀ (A x)) := by
  refine ⟨A, B, ha, hA, hB, ?_, ?_⟩
  · filter_upwards [hD.mem_nhds hx] with y hy
    exact hnear y hy
  · rw [h₁, h₀]
    exact hchange value

/-- Move the compatible frame and the whole family of its gauge equations
together. Quantification over the fiber stays inside the predicate indexed
by the base point. -/
private theorem transport_frame_on_curve
    {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (R : ∀ p : ASDGeometry.Complement G, E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
    (q : E4 → ASDGeometry.Complement G)
    (γ : ℝ → ASDGeometry.Complement G) (z : ℝ → E4) (t : ℝ)
    (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (frame : ∀ y, (E.Fiber (q y) ≃ₗᵢ[ℂ] SU2Model) → Prop)
    (f : ℕ → ∀ p, E.Fiber p ≃L[ℂ] E.Fiber p)
    (Q : ℕ → ℝ → Matrix2)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (hD : IsOpen D) (hx : z t ∈ D) (hz : ContinuousAt z t)
    (he : ∀ᶠ s in 𝓝 t, q (z s) = γ s)
    (hm : ∀ y ∈ D, ∀ B, frame y B →
      let M := op.symm ((B.symm.trans (R (q y))).toContinuousLinearEquiv.toContinuousLinearMap)
      ∀ a : V, matrixRead (σ y a) = M * matrixRead a * star M)
    (hg : ∀ᶠ s in 𝓝 t, ∃ B, frame (z s) B ∧
      ∀ n w, op (Q n s) (B w) = B (f n (q (z s)) w)) :
    ∀ᶠ s in 𝓝 t, ∃ B : E.Fiber (γ s) ≃ₗᵢ[ℂ] SU2Model,
      let M := op.symm ((B.symm.trans (R (γ s))).toContinuousLinearEquiv.toContinuousLinearMap)
      (∀ a : V, matrixRead (σ (z s) a) = M * matrixRead a * star M) ∧
      ∀ n w, op (Q n s) (B w) = B (f n (γ s) w) := by
  have hstay : ∀ᶠ s in 𝓝 t, z s ∈ D :=
    hz.tendsto.eventually (hD.mem_nhds hx)
  filter_upwards [hstay, he, hg] with s hs e h
  obtain ⟨B, hB, hQ⟩ := h
  let compatible (p : ASDGeometry.Complement G) : Prop :=
    ∃ C : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
      let M := op.symm ((C.symm.trans (R p)).toContinuousLinearEquiv.toContinuousLinearMap)
      (∀ a : V, matrixRead (σ (z s) a) = M * matrixRead a * star M) ∧
      ∀ n w, op (Q n s) (C w) = C (f n p w)
  change compatible (γ s)
  rw [← e]
  exact ⟨B, hm (z s) hs B hB, hQ⟩

/-- A direction specified in the ordinary trivialization is first placed in
the actual fiber. Reading it back there fixes both perturbation rows. -/
private theorem transfer_ordinary_direction
    {F : Type u} (put : V → F) (get : F → V) (U : F → V)
    (τ σ : V ≃ₗᵢ[ℝ] V) (r₀ r₁ : V) (A P₀ : ℕ → Matrix2)
    (hrecover : ∀ d, get (put d) = d)
    (hchange : ∀ y, U y = σ (τ (get y)))
    (hrows : ∀ n, ∃ d : V, A n = matrixRead (r₀ + τ d) ∧
      P₀ n = matrixRead (r₁ + U (put d))) :
    ∀ n, ∃ a : V, A n = matrixRead (r₀ + a) ∧
      P₀ n = matrixRead (r₁ + σ a) := by
  intro n
  obtain ⟨d, hA, hP⟩ := hrows n
  refine ⟨τ d, hA, ?_⟩
  rw [hP, hchange, hrecover]

theorem the_two_physical_section_derivatives_and_the_same_directional_value_give_the_exact_loop_transport :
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
    ∀ (X : Atom S) (a : P) (D : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V),
    let b := X.frameChart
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
    ∀ (γ : ℝ → P) (z : ℝ → E4) (t : ℝ) (v : E4) (r₀ r₁ : V),
    let x := z t
    let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) q x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    x ∈ D → HasDerivAt z v t → (∀ᶠ s in 𝓝 t, q (z s) = γ s) →
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let A := fun w => read w Y
      DifferentiableAt ℝ A x ∧ fderiv ℝ A x v + bracket r₀ (A x) =
        τ x (T.continuousLinearMapAt ℝ (q x) (S.nativeAdjoint.val Y (q x) u))) →
    (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
      let B := fun p => U p (Y p)
      ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) ∧
      mvfderiv (𝓡 4) B (q x) u + bracket r₁ (B (q x)) = U (q x) (S.nativeAdjoint.val Y (q x) u)) →
    ∀ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (Q : ℕ → ℝ → Matrix2) (A P₀ : ℕ → Matrix2),
    (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
    (∀ᶠ s in 𝓝 t, ∃ B, frame (z s) B ∧
      ∀ n w, op (Q n s) (B w) = B (f n (q (z s)) w)) →
    (∀ n, ∃ d : V, A n = matrixRead (r₀ + τ x d) ∧
      P₀ n = matrixRead (r₁ + U (q x) (T.symm (q x) d))) →
    ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
      HasDerivAt T dT t ∧
      (∀ M, dT M = T t M * r - r * T t M) ∧
      (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧ ∀ M, T t M = D * M * star D) ∧
      (∀ n, ∀ᶠ s in 𝓝 t, ∀ w, op (T s (Q n s)) (R (γ s) w) = R (γ s) (f n (γ s) w)) ∧
      ∀ n, T t (A n) + r = P₀ n := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X a D τ b χ q T R U op read frame hD hχ hT hR hτ hframe
    γ z t v r₀ r₁ x u hx hz he hchosen hnormalized
    f Q A P₀ hHerm hDet hgauge hrows
  obtain ⟨σ, hσ, hpoint⟩ :=
    the_normalized_loop_reading_is_one_smooth_change_from_the_entire_chosen_lift_with_its_exact_unitary_matrix
      S a b D τ hD hχ hT hR hτ hframe
  have hchange (y : E4) (hy : y ∈ D) (d : ASDAdjoint.Fiber E (q y)) :
      U (q y) d = σ y (τ y (T.continuousLinearMapAt ℝ (q y) d)) :=
    (hpoint y hy).1 d
  have hunit (y : E4) (hy : y ∈ D) :
      ∃ M : Matrix2, M * star M = 1 ∧ star M * M = 1 ∧
        ∀ c : V, matrixRead (σ y c) = M * matrixRead c * star M :=
    (hpoint y hy).2.2.1
  have hmatrix (y : E4) (hy : y ∈ D) (B : E.Fiber (q y) ≃ₗᵢ[ℂ] SU2Model) (hB : frame y B) :
      let M := op.symm ((B.symm.trans (R (q y))).toContinuousLinearEquiv.toContinuousLinearMap)
      ∀ c : V, matrixRead (σ y c) = M * matrixRead c * star M :=
    (hpoint y hy).2.2.2 B hB

  -- Choose the test section before differentiating either reading.
  have hsections (c : V) :
      ∃ A B : E4 → V, A x = c ∧
        DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
        (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
        fderiv ℝ B x v + bracket r₁ (B x) = σ x (fderiv ℝ A x v + bracket r₀ (A x)) := by
    obtain ⟨Y, hY, hc⟩ := (hpoint x hx).2.1 c
    let C : E4 → V := fun y => read y Y
    let B : P → V := fun p => U p (Y p)
    let d : ASDAdjoint.Fiber E (q x) := S.nativeAdjoint.val Y (q x) u
    let L : ASDAdjoint.Fiber E (q x) → V :=
      fun y => τ x (T.continuousLinearMapAt ℝ (q x) y)
    have hC : DifferentiableAt ℝ C x := (hchosen Y hY).1
    have h₀ : fderiv ℝ C x v + bracket r₀ (C x) = L d :=
      (hchosen Y hY).2
    have hB : ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q x) :=
      (hnormalized Y hY).1
    have hnative : mvfderiv (𝓡 4) B (q x) u + bracket r₁ (B (q x)) = U (q x) d :=
      (hnormalized Y hY).2
    obtain ⟨hdiff, hchain⟩ :=
      normalized_derivative_in_coordinates G a x v B (hχ hx) hB
    have h₁ : fderiv ℝ (B ∘ q) x v + bracket r₁ ((B ∘ q) x) = U (q x) d := by
      rw [hchain]
      exact hnative
    have hnear (y : E4) (hy : y ∈ D) : (B ∘ q) y = σ y (C y) :=
      hchange y hy (Y (q y))
    exact pair_of_section_readings D σ x v r₀ r₁ c C (B ∘ q) L (U (q x)) d
      hD hx hc hC hdiff hnear (hchange x hx) h₀ h₁

  -- The same frame at a given parameter handles every n.
  have hlocal := transport_frame_on_curve E R q γ z t D σ frame f Q op
    hD hx hz.continuousAt he hmatrix hgauge

  -- Identify the second reading of the very same physical direction.
  have hrecover (d : V) :
      T.continuousLinearMapAt ℝ (q x) (T.symm (q x) d) = d :=
    (congrArg (T.continuousLinearMapAt ℝ (q x))
      (T.symmL_apply (R := ℝ) (hT hx) d).symm).trans
        (T.continuousLinearMapAt_symmL (R := ℝ) (hT hx) d)
  have hphysical := transfer_ordinary_direction (T.symm (q x))
    (T.continuousLinearMapAt ℝ (q x)) (U (q x)) (τ x) (σ x) r₀ r₁ A P₀
    hrecover (hchange x hx) hrows
  exact both_the_unitary_action_and_the_physical_velocity_row_pass_through_the_same_differentiated_adjoint_reading
    S X γ f Q A P₀ D σ z t v r₀ r₁ hHerm hDet hD hx hσ hz
    hunit hsections hlocal hphysical

end KnotHolonomy.ProofExecution20261113.OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
