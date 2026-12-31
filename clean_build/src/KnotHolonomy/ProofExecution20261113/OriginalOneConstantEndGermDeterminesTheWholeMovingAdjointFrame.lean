import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open ASDSectors (SU2Model)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000000
open OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism

namespace KnotHolonomy.ProofExecution20261113.OriginalOneConstantEndGermDeterminesTheWholeMovingAdjointFrame

universe u

-- The comparison at a single point does not need a choice of section for any
-- test vector. Both identifications act on exactly the same endomorphism.
private theorem compare_readings
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type u}
    (a b : Γ → V) (Z : Γ → W →L[ℂ] W)
    (ha : ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x))
    (hb : ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) :
    ∃ σ : V ≃ₗᵢ[ℝ] V, ∀ γ, b γ = σ (a γ) := by
  obtain ⟨σ, _, _, hread, _⟩ :=
    every_universal_reading_in_a_second_unitary_frame_recovers_the_same_fiber_endomorphism_and_determinant.{u,u}
      B A b a Z hb ha
  exact ⟨σ, hread⟩

-- Extend by the identity outside the chart. No assertion about regularity on
-- the frontier is needed, since only points in the open chart will be used.
private theorem select_frame
    (D : Set E4) (W : E4 → Type u)
    [∀ z, NormedAddCommGroup (W z)] [∀ z, InnerProductSpace ℂ (W z)]
    {Γ : Type u} (a b : E4 → Γ → V) (Z : ∀ z, Γ → W z →L[ℂ] W z)
    (h : ∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
      (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
      (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) :
    ∃ σ : E4 → V ≃ₗᵢ[ℝ] V, ∀ z ∈ D, ∀ γ, b z γ = σ z (a z γ) := by
  classical
  have at_point : ∀ z ∈ D, ∃ s : V ≃ₗᵢ[ℝ] V, ∀ γ, b z γ = s (a z γ) := by
    intro z hz
    obtain ⟨A, B, ha, hb⟩ := h z hz
    exact compare_readings A B (a z) (b z) (Z z) ha hb
  let σ : E4 → V ≃ₗᵢ[ℝ] V := fun z =>
    if hz : z ∈ D then (at_point z hz).choose else LinearIsometryEquiv.refl ℝ V
  refine ⟨σ, ?_⟩
  intro z hz γ
  dsimp only [σ]
  rw [dite_eq_left hz]
  exact (at_point z hz).choose_spec γ

-- Read the same constant germ in the moving frame. The neighborhood may
-- depend on the chosen section, the point and the value.
private theorem read_germ
    {D : Set E4} (hD : IsOpen D)
    {Γ : Type u} {a b : E4 → Γ → V} {F : E4 → V →L[ℝ] V}
    (hread : ∀ y ∈ D, ∀ γ, b y γ = F y (a y γ))
    {z : E4} (hz : z ∈ D) {v : V} {γ : Γ}
    (hγ : ∀ᶠ y in 𝓝 z, a y γ = v) :
    (fun y => F y v) =ᶠ[𝓝 z] fun y => b y γ := by
  filter_upwards [hD.mem_nhds hz, hγ] with y hy ha
  exact (congrArg (F y) ha).symm.trans (hread y hy γ).symm

private theorem smooth_frame_of_germs
    {D : Set E4} (hD : IsOpen D)
    {Γ : Type u} {a b : E4 → Γ → V} {F : E4 → V →L[ℝ] V}
    (hread : ∀ y ∈ D, ∀ γ, b y γ = F y (a y γ))
    (hg : ∀ z ∈ D, ∀ v : V, ∃ γ : Γ,
      (∀ᶠ y in 𝓝 z, a y γ = v) ∧ ContDiffAt ℝ ∞ (fun y => b y γ) z) :
    ContDiffOn ℝ ∞ F D := by
  apply contDiffOn_clm_apply.mpr
  intro v z hz
  obtain ⟨γ, ha, hb⟩ := hg z hz v
  have hloc : (fun y => F y v) =ᶠ[𝓝 z] fun y => b y γ :=
    read_germ hD hread hz ha
  exact (hb.congr_of_eventuallyEq hloc).contDiffWithinAt

-- Evaluate the derivative of the operator on a fixed vector. This removes
-- the derivative of the input without making any differentiability
-- assumption on the family of first readings.
private theorem derivative_at_constant
    {F : E4 → V →L[ℝ] V} {z : E4}
    (hF : DifferentiableAt ℝ F z) (v : V) (w : E4) :
    fderiv ℝ F z w v = fderiv ℝ (fun y => F y v) z w := by
  rw [fderiv_clm_apply hF (differentiableAt_const v)]
  simp

private theorem differentiate_germ
    {D : Set E4} (hD : IsOpen D)
    {Γ : Type u} {a b : E4 → Γ → V} {F : E4 → V →L[ℝ] V}
    (hread : ∀ y ∈ D, ∀ γ, b y γ = F y (a y γ))
    (hF : ContDiffOn ℝ ∞ F D)
    {z : E4} (hz : z ∈ D) {v : V} {γ : Γ}
    (hγ : ∀ᶠ y in 𝓝 z, a y γ = v) :
    b z γ = F z v ∧
      ∀ w : E4, fderiv ℝ F z w v = fderiv ℝ (fun y => b y γ) z w := by
  have hloc : (fun y => F y v) =ᶠ[𝓝 z] fun y => b y γ :=
    read_germ hD hread hz hγ
  have hd : DifferentiableAt ℝ F z :=
    (hF.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨hloc.eq_of_nhds.symm, ?_⟩
  intro w
  rw [derivative_at_constant hd v w, hloc.fderiv_eq (𝕜 := ℝ)]

-- A witness for one row is only evaluated at z. In particular, this step
-- never takes a derivative of the section representing the connection row.
private theorem transport_row
    {Γ : Type u} {a b : Γ → V} {s : V ≃ₗᵢ[ℝ] V}
    (hread : ∀ γ, b γ = s (a γ))
    {T : Matrix2 →L[ℝ] Matrix2}
    (hT : ∀ v, T (matrixRead v) = matrixRead (s v))
    {γ δ : Γ} {v d : V} {R X : Matrix2}
    (hγ : b γ = s v)
    (hδ : matrixRead (a δ) = X)
    (hrow : matrixRead d = matrixRead (b δ) -
      (R * matrixRead (b γ) - matrixRead (b γ) * R)) :
    matrixRead d = T X -
      (R * matrixRead (s v) - matrixRead (s v) * R) := by
  have hvalue : matrixRead (b δ) = T X := by
    calc
      matrixRead (b δ) = matrixRead (s (a δ)) := congrArg matrixRead (hread δ)
      _ = T (matrixRead (a δ)) := (hT (a δ)).symm
      _ = T X := congrArg T hδ
  rw [hrow, hvalue, hγ]

-- First fix the germ and identify its derivative in every direction. Then
-- the auxiliary section can be chosen separately for each of the four rows.
private theorem four_rows_of_one_reading
    {D : Set E4} (hD : IsOpen D)
    {Γ : Type u} {a b : E4 → Γ → V} {σ : E4 → V ≃ₗᵢ[ℝ] V}
    (hread : ∀ y ∈ D, ∀ γ, b y γ = σ y (a y γ))
    (hF : ContDiffOn ℝ ∞ (fun y => (σ y).toContinuousLinearEquiv.toContinuousLinearMap) D)
    {z : E4} (hz : z ∈ D)
    {T : Matrix2 →L[ℝ] Matrix2} (hT : ∀ v, T (matrixRead v) = matrixRead (σ z v))
    (e : Fin 4 → E4) (R X : Fin 4 → Matrix2)
    {v : V} {γ : Γ} (ha : ∀ᶠ y in 𝓝 z, a y γ = v)
    (hrows : ∀ i, ∃ δ : Γ,
      matrixRead (a z δ) = X i ∧
      matrixRead (fderiv ℝ (fun y => b y γ) z (e i)) =
        matrixRead (b z δ) -
          (R i * matrixRead (b z γ) - matrixRead (b z γ) * R i)) :
    let F := fun y => (σ y).toContinuousLinearEquiv.toContinuousLinearMap
    ∀ i, matrixRead (fderiv ℝ F z (e i) v) = T (X i) -
      (R i * matrixRead (σ z v) - matrixRead (σ z v) * R i) := by
  intro F i
  have heval : ∀ y ∈ D, ∀ η, b y η = F y (a y η) := hread
  obtain ⟨hvalue, hderiv⟩ := differentiate_germ hD heval hF hz ha
  obtain ⟨δ, hδ, hd⟩ := hrows i
  rw [hderiv (e i)]
  exact transport_row (hread z hz) hT hvalue hδ hd

theorem one_constant_end_germ_determines_the_whole_moving_adjoint_frame :
  ∀ (D : Set E4), IsOpen D →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)] [∀ z, InnerProductSpace ℂ (W z)]
      (Γ : Type u) (a b : E4 → Γ → V) (Z : ∀ z, Γ → W z →L[ℂ] W z),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) →
    ∀ (M : E4 → Matrix (Fin 4) (Fin 4) ℝ) (R E : E4 → Fin 4 → Matrix2),
      let e : Fin 4 → E4 := fun i => EuclideanSpace.single i (1 : ℝ)
      (∀ z ∈ D, ∀ v : V, ∃ γ : Γ,
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ContDiffAt ℝ ∞ (fun y => b y γ) z ∧
        ∀ i : Fin 4, ∃ δ : Γ,
          matrixRead (a z δ) =
            ∑ k, M z k i • (E z k * matrixRead v - matrixRead v * E z k) ∧
          matrixRead (fderiv ℝ (fun y => b y γ) z (e i)) =
            matrixRead (b z δ) -
              (R z i * matrixRead (b z γ) - matrixRead (b z γ) * R z i)) →
      ∃ σ : E4 → V ≃ₗᵢ[ℝ] V,
        let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
        ContDiffOn ℝ ∞ F D ∧
        (∀ z ∈ D, Function.Surjective (a z) ∧ ∀ γ, b z γ = σ z (a z γ)) ∧
        ∀ z ∈ D, ∀ T : Matrix2 →L[ℝ] Matrix2,
          (∀ v, T (matrixRead v) = matrixRead (σ z v)) →
          ∀ i v, matrixRead (fderiv ℝ F z (e i) v) =
            T (∑ k, M z k i • (E z k * matrixRead v - matrixRead v * E z k)) -
              (R z i * matrixRead (σ z v) - matrixRead (σ z v) * R z i) := by
  intro D hD W _ _ Γ a b Z hframes M R E e hg
  obtain ⟨σ, hread⟩ := select_frame D W a b Z hframes
  let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
  have heval : ∀ z ∈ D, ∀ γ, b z γ = F z (a z γ) := hread
  have hF : ContDiffOn ℝ ∞ F D := by
    apply smooth_frame_of_germs hD heval
    intro z hz v
    obtain ⟨γ, ha, hb, _⟩ := hg z hz v
    exact ⟨γ, ha, hb⟩
  refine ⟨σ, hF, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, hread z hz⟩
    intro v
    obtain ⟨γ, ha, _⟩ := hg z hz v
    exact ⟨γ, ha.self_of_nhds⟩
  · intro z hz T hT i v
    obtain ⟨γ, ha, _, hrows⟩ := hg z hz v
    let X : Fin 4 → Matrix2 := fun j =>
      ∑ k, M z k j • (E z k * matrixRead v - matrixRead v * E z k)
    exact four_rows_of_one_reading hD hread hF hz hT e (R z) X ha hrows i

private theorem checkedExpected :
  ∀ (D : Set E4), IsOpen D →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)] [∀ z, InnerProductSpace ℂ (W z)]
      (Γ : Type u) (a b : E4 → Γ → V) (Z : ∀ z, Γ → W z →L[ℂ] W z),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) →
    ∀ (M : E4 → Matrix (Fin 4) (Fin 4) ℝ) (R E : E4 → Fin 4 → Matrix2),
      let e : Fin 4 → E4 := fun i => EuclideanSpace.single i (1 : ℝ)
      (∀ z ∈ D, ∀ v : V, ∃ γ : Γ,
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ContDiffAt ℝ ∞ (fun y => b y γ) z ∧
        ∀ i : Fin 4, ∃ δ : Γ,
          matrixRead (a z δ) =
            ∑ k, M z k i • (E z k * matrixRead v - matrixRead v * E z k) ∧
          matrixRead (fderiv ℝ (fun y => b y γ) z (e i)) =
            matrixRead (b z δ) -
              (R z i * matrixRead (b z γ) - matrixRead (b z γ) * R z i)) →
      ∃ σ : E4 → V ≃ₗᵢ[ℝ] V,
        let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
        ContDiffOn ℝ ∞ F D ∧
        (∀ z ∈ D, Function.Surjective (a z) ∧ ∀ γ, b z γ = σ z (a z γ)) ∧
        ∀ z ∈ D, ∀ T : Matrix2 →L[ℝ] Matrix2,
          (∀ v, T (matrixRead v) = matrixRead (σ z v)) →
          ∀ i v, matrixRead (fderiv ℝ F z (e i) v) =
            T (∑ k, M z k i • (E z k * matrixRead v - matrixRead v * E z k)) -
              (R z i * matrixRead (σ z v) - matrixRead (σ z v) * R z i) := one_constant_end_germ_determines_the_whole_moving_adjoint_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneConstantEndGermDeterminesTheWholeMovingAdjointFrame
