import KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothMatrixTransportPreservesTheQuaternionReading

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000000

open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalTheSameSmoothMatrixTransportPreservesTheQuaternionReading

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionIsometryCarriesTheSameFourReferenceRows

universe u

-- Coordinate compatibility is needed as equality of maps: the derivative
-- supplied by the parent is formulated for its own pair of readings.
private theorem same_matrix_coordinates
    (ρ ρ₀ : Quaternion ℝ →L[ℝ] Matrix2)
    (h : ∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0))
    (h₀ : ∀ q : Quaternion ℝ,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) :
    ρ = ρ₀ := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨ha, hb, hc, hd⟩ := h q
  obtain ⟨ha₀, hb₀, hc₀, hd₀⟩ := h₀ q
  have h₁ := ha.trans ha₀.symm
  have h₂ := hb.trans hb₀.symm
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact h₁
  · exact h₂
  · change ρ q 1 0 = ρ₀ q 1 0
    rw [hc, hc₀, h₂]
  · change ρ q 1 1 = ρ₀ q 1 1
    rw [hd, hd₀, h₁]

private theorem same_quaternion_coordinates
    (ψ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ)
    (h : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ))
    (h₀ : ∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) :
    ψ = ψ₀ := by
  exact ContinuousLinearMap.ext fun M => (h M).trans (h₀ M).symm

-- No basis, lift of a rotation, or representative of a double cover
-- enters the construction of the equivalence.
private def as_equivalence
    (A : Quaternion ℝ →L[ℝ] Quaternion ℝ)
    (h : ∀ q, ‖A q‖ = ‖q‖) :
    Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ :=
  let L : Quaternion ℝ →ₗᵢ[ℝ] Quaternion ℝ :=
    { toLinearMap := A.toLinearMap
      norm_map' := h }
  LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)

private def extend_frame
    (D : Set E4) (A : E4 → Quaternion ℝ →L[ℝ] Quaternion ℝ)
    (h : ∀ z ∈ D, ∀ q, ‖A z q‖ = ‖q‖) :
    E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ := by
  classical
  exact fun z => if hz : z ∈ D then as_equivalence (A z) (h z hz)
    else LinearIsometryEquiv.refl ℝ (Quaternion ℝ)

private theorem extend_frame_apply
    (D : Set E4) (A : E4 → Quaternion ℝ →L[ℝ] Quaternion ℝ)
    (h : ∀ z ∈ D, ∀ q, ‖A z q‖ = ‖q‖)
    (z : E4) (hz : z ∈ D) (q : Quaternion ℝ) :
    extend_frame D A h z q = A z q := by
  unfold extend_frame
  rw [dite_eq_left hz]
  rfl

-- All derivatives are ambient.  Equality on D gives a germ at every
-- interior point, regardless of the extension on the complement.
private theorem regular_frame
    (D : Set E4) (hD : IsOpen D)
    (A : E4 → Quaternion ℝ →L[ℝ] Quaternion ℝ)
    (hA : ContDiffOn ℝ ∞ A D)
    (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (h : ∀ z ∈ D, ∀ q, frame z q = A z q) :
    ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
    (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) D) ∧
    ∀ z ∈ D, ∀ q, fderiv ℝ (fun w => frame w q) z =
      fderiv ℝ (fun w => A w q) z := by
  refine ⟨hA.congr ?_, ?_, ?_⟩
  · intro z hz
    exact ContinuousLinearMap.ext (h z hz)
  · intro q
    have hs : ContDiffOn ℝ ∞ (fun z => A z q) D :=
      hA.clm_apply (contDiffOn_const (c := q))
    exact hs.congr fun z hz => h z hz q
  · intro z hz q
    have he : (fun w => frame w q) =ᶠ[𝓝 z] (fun w => A w q) :=
      Filter.eventually_of_mem (hD.mem_nhds hz) fun w hw => h w hw q
    exact he.fderiv_eq

theorem one_quaternion_isometry_carries_the_same_four_reference_rows :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)]
        [∀ z, InnerProductSpace ℂ (W z)] (Γ : Type u),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        ∃ (a b : Γ → V) (Z : Γ → (W z →L[ℂ] W z)),
          Function.Surjective a ∧ (∀ γ, b γ = σ z (a γ)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x))) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2)
      (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
      ContDiffOn ℝ ∞ T D ∧
      (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
      ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
      (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) D) ∧
      (∀ z ∈ D,
        ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
          (A B : Y ≃ₗᵢ[ℂ] SU2Model) {Λ : Type u} (a b : Λ → V) (Z : Λ → (Y →L[ℂ] Y)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          ∀ M x, op (T z M) (B x) = B (A.symm (op M (A x)))) ∧
      ∀ z ∈ D, T z 1 = 1 ∧
        (∀ M N, T z (M * N) = T z M * T z N) ∧
        (∀ q, ρ₀ (frame z q) = T z (ρ₀ q)) ∧
        (∀ q w, frame z (q * w) = frame z q * frame z w) ∧
        ∀ (u : E4) (C₀ : Quaternion ℝ),
          (∀ a, matrixRead (fderiv ℝ F z u a) =
            matrixRead (σ z a) * ρ₀ C₀ - ρ₀ C₀ * matrixRead (σ z a)) →
          ∀ q, fderiv ℝ (fun w => frame w q) z u = frame z q * C₀ - C₀ * frame z q := by
  intro D σ op F hD hF ρ₀ ψ₀ hρ₀ hψ₀ W _ _ Γ hw
  obtain ⟨ρ, ψ, hρ, hψ, _, _, _, _, _, T, smooth, read, action, comm, data⟩ :=
    the_same_smooth_matrix_transport_preserves_the_quaternion_reading.{u,u}
      D σ hD hF
  have eρ := same_matrix_coordinates ρ ρ₀ hρ hρ₀
  have eψ := same_quaternion_coordinates ψ ψ₀ hψ hψ₀
  subst ρ
  subst ψ
  let A := fun z => ψ₀.comp ((T z).comp ρ₀)
  obtain ⟨hA, _, transport⟩ := data
  -- Existence of two local readings is used only to certify properties
  -- of the already fixed map T.  No choice of these readings is retained.
  have laws (z : E4) (hz : z ∈ D) :
      T z 1 = 1 ∧
      (∀ M N, T z (M * N) = T z M * T z N) ∧
      (∀ g : SU2, T z g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    obtain ⟨P, Q, a, b, Z, ha, hb, hP, hQ⟩ := hw z hz
    obtain ⟨hone, hmul, hgroup, _⟩ := action z hz P Q a b Z ha hb hP hQ
    exact ⟨hone, hmul, hgroup⟩
  have liftLaw (z : E4) (hz : z ∈ D) :=
    transport z hz (laws z hz).2.2 (laws z hz).2.1
  have isom (z : E4) (hz : z ∈ D) (q : Quaternion ℝ) :
      ‖A z q‖ = ‖q‖ :=
    ((liftLaw z hz).1 q).2
  let frame := extend_frame D A isom
  have hframe : ∀ z ∈ D, ∀ q, frame z q = A z q :=
    extend_frame_apply D A isom
  obtain ⟨hreg, hval, hder⟩ := regular_frame D hD A hA frame hframe
  refine ⟨T, frame, smooth, read, hreg, hval, ?_, ?_⟩
  · intro z hz Y _ _ P Q Λ a b Z ha hb hP hQ
    exact (action z hz P Q a b Z ha hb hP hQ).2.2.2
  · intro z hz
    obtain ⟨hone, hmul, _⟩ := laws z hz
    obtain ⟨himage, hprod, hcomm⟩ := liftLaw z hz
    refine ⟨hone, hmul, ?_, ?_, ?_⟩
    · intro q
      rw [hframe z hz q]
      exact (himage q).1
    · intro q w
      rw [hframe z hz (q * w), hframe z hz q, hframe z hz w]
      exact hprod q w
    · intro u C₀ hu q
      have hT := comm z hz u (ρ₀ C₀) hu
      rw [hder z hz q, hframe z hz q]
      exact hcomm u C₀ hT q

private theorem checkedExpected :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)]
        [∀ z, InnerProductSpace ℂ (W z)] (Γ : Type u),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        ∃ (a b : Γ → V) (Z : Γ → (W z →L[ℂ] W z)),
          Function.Surjective a ∧ (∀ γ, b γ = σ z (a γ)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x))) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2)
      (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
      ContDiffOn ℝ ∞ T D ∧
      (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
      ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
      (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) D) ∧
      (∀ z ∈ D,
        ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
          (A B : Y ≃ₗᵢ[ℂ] SU2Model) {Λ : Type u} (a b : Λ → V) (Z : Λ → (Y →L[ℂ] Y)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          ∀ M x, op (T z M) (B x) = B (A.symm (op M (A x)))) ∧
      ∀ z ∈ D, T z 1 = 1 ∧
        (∀ M N, T z (M * N) = T z M * T z N) ∧
        (∀ q, ρ₀ (frame z q) = T z (ρ₀ q)) ∧
        (∀ q w, frame z (q * w) = frame z q * frame z w) ∧
        ∀ (u : E4) (C₀ : Quaternion ℝ),
          (∀ a, matrixRead (fderiv ℝ F z u a) =
            matrixRead (σ z a) * ρ₀ C₀ - ρ₀ C₀ * matrixRead (σ z a)) →
          ∀ q, fderiv ℝ (fun w => frame w q) z u = frame z q * C₀ - C₀ * frame z q := one_quaternion_isometry_carries_the_same_four_reference_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionIsometryCarriesTheSameFourReferenceRows
