import KnotHolonomy.ProofExecution20261113.OriginalAmbientCoulombProjectionHasItsSmoothComparison
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames

universe u v w

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix FrameColumn ambientQuaternionic fiberQuaternionic SupportedCutoffs ActualCocycle
   actualWeight actualColumn localProjection)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj NativeDeckLaw)

def QuaternionicColumn {I : Type u} [Fintype I] (F : FrameColumn I) : Prop :=
  ∀ z : Fin 2 → ℂ, F.mulVec (fiberQuaternionic z) = ambientQuaternionic (F.mulVec z)

def NativeProjectionFrame {I : Type u} [Fintype I] [DecidableEq I]
    (Q : AmbientMatrix I) (F : FrameColumn I) : Prop :=
  Fᴴ * F = (1 : Matrix2) ∧ F * Fᴴ = Q ∧ QuaternionicColumn F

def actualGramScale {I : Type u} [Fintype I] (F : FrameColumn I) : ℝ :=
  ((Fᴴ * F) 0 0).re

def actualNormalizedProjectedFrame {I : Type u} [Fintype I] [DecidableEq I]
    (Q : AmbientMatrix I) (J : FrameColumn I) : FrameColumn I :=
  (Real.sqrt (actualGramScale (Q * J)))⁻¹ • (Q * J)

def ExpectedActualWeightedCutoffColumnsKeepTheQuaternionicAction : Prop :=
  ∀ (I : Type u) [Fintype I] (η : I → E4 → ℝ) (h : I → I → E4 → SU2)
    (i : I) (x : E4), QuaternionicColumn (actualColumn η h i x)

def ExpectedActualQuaternionicGramIsItsLiteralRealScalar : Prop :=
  ∀ (I : Type u) [Fintype I] (F : FrameColumn I), QuaternionicColumn F →
    0 ≤ actualGramScale F ∧ Fᴴ * F = (actualGramScale F) • (1 : Matrix2)

def ExpectedActualProjectedColumnStaysInItsSameQuaternionicImage : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Q : AmbientMatrix I) (J : FrameColumn I),
    Q * Q = Q → quaternionicConj Q = Q → QuaternionicColumn J →
    QuaternionicColumn (Q * J) ∧ Q * (Q * J) = Q * J

def ExpectedActualNearbyProjectedColumnHasItsStrictGramBuffer : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Q : AmbientMatrix I) (J : FrameColumn I),
    Jᴴ * J = (1 : Matrix2) → ‖Q - J * Jᴴ‖ < 1 →
    0 < (1 - ‖Q - J * Jᴴ‖)^2 ∧
    (1 - ‖Q - J * Jᴴ‖)^2 ≤ actualGramScale (Q * J)

def ExpectedActualNormalizedColumnIsTheWholeOriginalProjectionFrame : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Q : AmbientMatrix I) (J : FrameColumn I),
    Qᴴ = Q → Q * Q = Q → quaternionicConj Q = Q →
    Jᴴ * J = (1 : Matrix2) → QuaternionicColumn J → ‖Q - J * Jᴴ‖ < 1 →
    NativeProjectionFrame Q (actualNormalizedProjectedFrame Q J)

def ExpectedActualNormalizedProjectionFrameIsSmoothOnItsOriginalWindow : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I]
    (U : Set E4) (Q : E4 → AmbientMatrix I) (J : FrameColumn I),
    IsOpen U → ContDiffOn ℝ ∞ Q U → (∀ x ∈ U, ‖Q x - J * Jᴴ‖ < 1) →
    (∀ x ∈ U, (Q x)ᴴ = Q x ∧ Q x * Q x = Q x ∧ quaternionicConj (Q x) = Q x) →
    Jᴴ * J = (1 : Matrix2) → QuaternionicColumn J →
    ContDiffOn ℝ ∞ (fun x => actualNormalizedProjectedFrame (Q x) J) U ∧
    ∀ x ∈ U, NativeProjectionFrame (Q x) (actualNormalizedProjectedFrame (Q x) J)

def ExpectedActualProjectionHasItsSmoothFrameWithTheActualSeed : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U : Set E4) (x₀ : E4)
    (Q : E4 → AmbientMatrix I) (η : I → E4 → ℝ) (h : I → I → E4 → SU2) (i : I),
    let J := actualColumn η h i x₀
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ Q U →
    (∀ x ∈ U, (Q x)ᴴ = Q x ∧ Q x * Q x = Q x ∧ quaternionicConj (Q x) = Q x) →
    (∑ k, (actualWeight η k x₀)^2 = 1) →
    ‖Q x₀ - localProjection η h i x₀‖ < 1 →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ (fun x => actualNormalizedProjectedFrame (Q x) J) W ∧
      ∀ x ∈ W, NativeProjectionFrame (Q x) (actualNormalizedProjectedFrame (Q x) J)

def ExpectedActualProjectionFramesReadTheirLiteralSU2Overlap : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Q : AmbientMatrix I) (F G : FrameColumn I),
    NativeProjectionFrame Q F → NativeProjectionFrame Q G →
    ∃! h : SU2, ((h : Matrix2) = Fᴴ * G ∧ F * (h : Matrix2) = G)

def ExpectedActualProjectionFramesGiveTheirSmoothTripleCocycle : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (O : J → Set E4) (Q : E4 → AmbientMatrix I) (F : J → E4 → FrameColumn I),
    (∀ i, ContDiffOn ℝ ∞ (F i) (O i)) → (∀ i x, x ∈ O i → NativeProjectionFrame (Q x) (F i x)) →
    ∃ h : J → J → E4 → SU2, ActualCocycle O h ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j)) ∧
      ∀ i j x, x ∈ O i → x ∈ O j → (h i j x : Matrix2) = (F i x)ᴴ * F j x

def ExpectedActualDeckKeepsTheSameSmoothProjectionFrame : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Fintype I] [DecidableEq I] [Group Γ]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (Q : E4 → AmbientMatrix I)
    (U : Set E4) (F : E4 → FrameColumn I),
    NativeDeckLaw D B → (∀ g, MapsTo (D g) U U) →
    (∀ g x, x ∈ U → Q (D g x) = B g * Q x * (B g)ᴴ) →
    (∀ x ∈ U, NativeProjectionFrame (Q x) (F x)) →
    ∀ g x, x ∈ U → NativeProjectionFrame (Q (D g x)) (B g * F x)

def ExpectedActualSmoothFramesReadTheirLiteralSU2DeckTransport : Prop :=
  ∀ (I : Type u) (J : Type v) (Γ : Type w) [Fintype I] [DecidableEq I] [Group Γ] [MulAction Γ J]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (U : Set E4) (O : J → Set E4)
    (Q : E4 → AmbientMatrix I) (F : J → E4 → FrameColumn I),
    NativeDeckLaw D B → (∀ g, MapsTo (D g) U U) → (∀ i, O i ⊆ U) →
    (∀ g i, MapsTo (D g) (O i) (O (g • i))) →
    (∀ g x, x ∈ U → Q (D g x) = B g * Q x * (B g)ᴴ) →
    (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (F i) (O i)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (Q x) (F i x)) →
    ∃ k : Γ → J → E4 → SU2,
      (∀ g i, ContDiffOn ℝ ∞ (fun x => (k g i x : Matrix2)) (O i)) ∧
      (∀ g i x, x ∈ O i → (k g i x : Matrix2) = (F (g • i) (D g x))ᴴ * (B g * F i x)) ∧
      (∀ i x, x ∈ O i → k 1 i x = 1) ∧
      ∀ g d i x, x ∈ O i → k (g * d) i x = k g (d • i) (D d x) * k d i x

def ExpectedActualCompactProjectionHasItsFiniteNativeSeedWindows : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K U : Set E4) (O : I → Set E4)
    (P Q : E4 → AmbientMatrix I) (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    IsCompact K → IsOpen U → K ⊆ U → K ⊆ ⋃ i, O i →
    ContDiffOn ℝ ∞ Q U →
    (∀ x ∈ U, (Q x)ᴴ = Q x ∧ Q x * Q x = Q x ∧ quaternionicConj (Q x) = Q x) →
    (∀ x ∈ K, (∑ i, (actualWeight η i x)^2 = 1) ∧ ‖Q x - P x‖ < 1) →
    (∀ i x, x ∈ K → x ∈ O i → P x = localProjection η h i x) →
    ∃ (N : ℕ) (x₀ : Fin N → K) (i₀ : Fin N → I) (W : Fin N → Set E4),
      K ⊆ ⋃ i, W i ∧
      ∀ i, (x₀ i : E4) ∈ W i ∧ (x₀ i : E4) ∈ O (i₀ i) ∧ IsOpen (W i) ∧ W i ⊆ U ∧
        let F := fun x => actualNormalizedProjectedFrame (Q x) (actualColumn η h (i₀ i) (x₀ i))
        ContDiffOn ℝ ∞ F (W i) ∧ ∀ x ∈ W i, NativeProjectionFrame (Q x) (F x)

def ExpectedActualNativeDeckAndOverlapLawsStayCompatibleOnTheSameFrame : Prop :=
  ∀ (I : Type u) (J : Type v) (Γ : Type w) [Fintype I] [DecidableEq I] [Group Γ] [MulAction Γ J]
    (D : Γ → E4 → E4) (B : Γ → AmbientMatrix I) (O : J → Set E4) (Q : E4 → AmbientMatrix I)
    (F : J → E4 → FrameColumn I) (h : J → J → E4 → SU2) (k : Γ → J → E4 → SU2),
    (∀ g i, MapsTo (D g) (O i) (O (g • i))) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (Q x) (F i x)) →
    (∀ i j x, x ∈ O i → x ∈ O j → F i x * (h i j x : Matrix2) = F j x) →
    (∀ g i x, x ∈ O i → F (g • i) (D g x) * (k g i x : Matrix2) = B g * F i x) →
    ∀ g i j x, x ∈ O i → x ∈ O j →
      k g i x * h i j x = h (g • i) (g • j) (D g x) * k g j x

/-! ### The quaternionic column and its Gram matrix -/

private theorem column_entries {I : Type u} [Fintype I] {F : FrameColumn I}
    (hF : QuaternionicColumn F) (i : I) :
    F (i, 1) 0 = -star (F (i, 0) 1) ∧ F (i, 1) 1 = star (F (i, 0) 0) := by
  let e : Fin 2 → ℂ := fun a => if a = 0 then 1 else 0
  have h0 := congrFun (hF e) (i, (0 : Fin 2))
  have h1 := congrFun (hF e) (i, (1 : Fin 2))
  have ha : F (i, 0) 1 = -star (F (i, 1) 0) := by
    simpa [e, ambientQuaternionic, fiberQuaternionic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using h0
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun z : ℂ => -star z) ha.symm
  · simpa [e, ambientQuaternionic, fiberQuaternionic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using h1

private theorem column_of_entries {I : Type u} [Fintype I] {F : FrameColumn I}
    (hF : ∀ i, F (i, 1) 0 = -star (F (i, 0) 1) ∧ F (i, 1) 1 = star (F (i, 0) 0)) :
    QuaternionicColumn F := by
  intro z
  ext ⟨i, a⟩
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ambientQuaternionic,
      fiberQuaternionic, (hF i).1, (hF i).2, star_add, star_mul] <;> ring

private theorem adjoint_column_intertwines {I : Type u} [Fintype I]
    {F : FrameColumn I} (hF : QuaternionicColumn F) (z : I × Fin 2 → ℂ) :
    Fᴴ.mulVec (ambientQuaternionic z) = fiberQuaternionic (Fᴴ.mulVec z) := by
  ext a
  fin_cases a <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, ambientQuaternionic, fiberQuaternionic, Fin.zero_eta,
      Fin.isValue, Fin.reduceFinMk, ↓reduceIte, star_sum, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [(column_entries hF i).1, (column_entries hF i).2, star_add, star_mul] <;> ring

private theorem fiber_entries {A : Matrix2}
    (hA : ∀ z, A.mulVec (fiberQuaternionic z) = fiberQuaternionic (A.mulVec z)) :
    A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0) := by
  let e : Fin 2 → ℂ := fun a => if a = 0 then 1 else 0
  have h0 := congrFun (hA e) (0 : Fin 2)
  have h1 := congrFun (hA e) (1 : Fin 2)
  have ha : A 0 1 = -star (A 1 0) := by
    simpa [e, fiberQuaternionic, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  exact ⟨by simpa using congrArg (fun z : ℂ => -star z) ha.symm,
    by simpa [e, fiberQuaternionic, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1⟩

private theorem fiber_product_entries {I : Type u} [Fintype I]
    {F G : FrameColumn I} (hF : QuaternionicColumn F) (hG : QuaternionicColumn G) :
    (Fᴴ * G) 1 0 = -star ((Fᴴ * G) 0 1) ∧ (Fᴴ * G) 1 1 = star ((Fᴴ * G) 0 0) := by
  apply fiber_entries
  intro z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG, adjoint_column_intertwines hF]

theorem the_actual_weighted_cutoff_columns_keep_the_quaternionic_action :
    ExpectedActualWeightedCutoffColumnsKeepTheQuaternionicAction.{u} := by
  intro I _ η h i x
  apply column_of_entries
  intro k
  let g := h k i x
  let A : Matrix2 := g
  have hg : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp g.property.1
  have hdet : A.det = 1 := g.property.2
  have hadj : Aᴴ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [← Matrix.adjugate_fin_two]
    calc
      Aᴴ = Aᴴ * (A * A.adjugate) := by
        rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
      _ = A.adjugate := by rw [← mul_assoc, hg, one_mul]
  have h01 : star (A 1 0) = -A 0 1 := by
    simpa using congrFun (congrFun hadj (0 : Fin 2)) (1 : Fin 2)
  have h10 : A 1 0 = -star (A 0 1) := by
    simpa using congrArg (star : ℂ → ℂ) h01
  have h11 : A 1 1 = star (A 0 0) := by
    simpa using (congrFun (congrFun hadj (0 : Fin 2)) (0 : Fin 2)).symm
  change (actualWeight η k x : ℂ) * A 1 0 =
      -star ((actualWeight η k x : ℂ) * A 0 1) ∧
    (actualWeight η k x : ℂ) * A 1 1 = star ((actualWeight η k x : ℂ) * A 0 0)
  simp [h10, h11, star_mul, mul_comm]

private theorem gram_scale_eq_sum {I : Type u} [Fintype I] (F : FrameColumn I) :
    actualGramScale F = ∑ i, Complex.normSq (F i 0) := by
  unfold actualGramScale
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change ((starRingEnd ℂ) (F i 0) * F i 0).re = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem the_actual_quaternionic_gram_is_its_literal_real_scalar :
    ExpectedActualQuaternionicGramIsItsLiteralRealScalar.{u} := by
  intro I _ F hF
  let A : Matrix2 := Fᴴ * F
  have hA : Aᴴ = A := by simp [A, Matrix.conjTranspose_mul]
  have hself (i j : Fin 2) : star (A j i) = A i j :=
    congrFun (congrFun hA i) j
  have he := fiber_product_entries hF hF
  change A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0) at he
  have hreal : ((A 0 0).re : ℂ) = A 0 0 := by
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im (hself 0 0)
      simp at him ⊢
      linarith
  have hz : A 1 0 = 0 := by
    have h := he.1.trans (congrArg Neg.neg (hself 1 0))
    linear_combination (1 / 2 : ℂ) * h
  have hz' : A 0 1 = 0 := by simpa [hz] using (hself 0 1).symm
  refine ⟨?_, ?_⟩
  · rw [gram_scale_eq_sum]
    exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (F i 0))
  · change A = ((A 0 0).re) • (1 : Matrix2)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.smul_def, hreal, hz, hz', he.2, hself 0 0]

private theorem quaternionic_mul_column {I : Type u} [Fintype I] [DecidableEq I]
    {Q : AmbientMatrix I} {J : FrameColumn I} (hQ : quaternionicConj Q = Q)
    (hJ : QuaternionicColumn J) : QuaternionicColumn (Q * J) := by
  have h :=
    OriginalAmbientCoulombProjectionHasItsSmoothComparison.the_actual_quaternionic_conjugation_is_its_real_isometric_involution I
  have hcomm := (h.2.2.2.2 Q).mp hQ
  intro z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ, hcomm]

theorem the_actual_projected_column_stays_in_its_same_quaternionic_image :
    ExpectedActualProjectedColumnStaysInItsSameQuaternionicImage.{u} := by
  intro I _ _ Q J hQQ hQ hJ
  exact ⟨quaternionic_mul_column hQ hJ, by rw [← Matrix.mul_assoc, hQQ]⟩

private theorem real_smul_column {I : Type u} [Fintype I] {F : FrameColumn I}
    (hF : QuaternionicColumn F) (r : ℝ) : QuaternionicColumn (r • F) := by
  apply column_of_entries
  intro i
  have h := column_entries hF i
  change (r : ℂ) * F (i, 1) 0 = -star ((r : ℂ) * F (i, 0) 1) ∧
    (r : ℂ) * F (i, 1) 1 = star ((r : ℂ) * F (i, 0) 0)
  simp [h.1, h.2, star_mul, mul_comm]

theorem the_actual_nearby_projected_column_has_its_strict_gram_buffer :
    ExpectedActualNearbyProjectedColumnHasItsStrictGramBuffer.{u} := by
  intro I _ _ Q J hJ hnear
  have hPJ : (J * Jᴴ) * J = J := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hpos : 0 < 1 - ‖Q - J * Jᴴ‖ := sub_pos.mpr hnear
  refine ⟨sq_pos_of_pos hpos, ?_⟩
  -- Use the first column rather than assuming any quaternionic structure on Q.
  let e : Fin 2 → ℂ := Pi.single 0 1
  let j : EuclideanSpace ℂ (I × Fin 2) := WithLp.toLp 2 (J.mulVec e)
  let q : EuclideanSpace ℂ (I × Fin 2) := WithLp.toLp 2 ((Q * J).mulVec e)
  have column_sq (A : FrameColumn I) :
      ‖(WithLp.toLp 2 (A.mulVec e) : EuclideanSpace ℂ (I × Fin 2))‖ ^ 2 =
        actualGramScale A := by
    rw [EuclideanSpace.norm_sq_eq, gram_scale_eq_sum]
    simp [e, Complex.sq_norm]
  have hj : ‖j‖ = 1 := by
    have h := column_sq J
    change ‖j‖ ^ 2 = _ at h
    rw [actualGramScale, hJ] at h
    have hsq : ‖j‖ ^ 2 = 1 := by simpa using h
    nlinarith [norm_nonneg j]
  have hdiff : ‖q - j‖ ≤ ‖Q - J * Jᴴ‖ := by
    have h := Matrix.l2_opNorm_mulVec (Q - J * Jᴴ) j
    rw [hj, mul_one] at h
    have he : (Q - J * Jᴴ).mulVec (J.mulVec e) = (Q * J).mulVec e - J.mulVec e := by
      rw [Matrix.mulVec_mulVec e (Q - J * Jᴴ) J, Matrix.sub_mul, hPJ, Matrix.sub_mulVec]
    change ‖(WithLp.toLp 2 ((Q - J * Jᴴ).mulVec (J.mulVec e)) :
      EuclideanSpace ℂ (I × Fin 2))‖ ≤ _ at h
    rw [he] at h
    exact h
  have hq : 1 - ‖Q - J * Jᴴ‖ ≤ ‖q‖ := by
    have h := norm_le_norm_sub_add j q
    rw [hj, norm_sub_rev j q] at h
    linarith
  rw [← column_sq (Q * J)]
  exact pow_le_pow_left₀ hpos.le hq 2

private theorem frame_mul_adjoint_fixed {I : Type u} [Fintype I] [DecidableEq I]
    {Q : AmbientMatrix I} {F : FrameColumn I} (hF : NativeProjectionFrame Q F) :
    Q * F = F := by
  rw [← hF.2.1, Matrix.mul_assoc, hF.1, Matrix.mul_one]

theorem the_actual_normalized_column_is_the_whole_original_projection_frame :
    ExpectedActualNormalizedColumnIsTheWholeOriginalProjectionFrame.{u} := by
  intro I _ _ Q J hQh hQQ hQc hJ hJc hnear
  let X := Q * J
  let s := actualGramScale X
  let r := (Real.sqrt s)⁻¹
  let F : FrameColumn I := r • X
  have hX := the_actual_projected_column_stays_in_its_same_quaternionic_image I Q J hQQ hQc hJc
  have hs : 0 < s :=
    let h := the_actual_nearby_projected_column_has_its_strict_gram_buffer I Q J hJ hnear
    h.1.trans_le h.2
  have hsqrt := Real.sqrt_pos.2 hs
  have hr : r ≠ 0 := inv_ne_zero hsqrt.ne'
  have hgram : Xᴴ * X = s • (1 : Matrix2) :=
    (the_actual_quaternionic_gram_is_its_literal_real_scalar I X hX.1).2
  have hF : Fᴴ * F = (1 : Matrix2) := by
    have hscalar : r * r * s = 1 := by
      dsimp [r]
      field_simp
      nlinarith [Real.sq_sqrt hs.le]
    rw [show F = r • X from rfl, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, hgram, smul_smul, smul_smul, hscalar, one_smul]
  have hQF : Q * F = F := by
    rw [show F = r • X from rfl, Matrix.mul_smul, show Q * X = X from hX.2]
  have hFQ : Fᴴ * Q = Fᴴ := by
    simpa only [Matrix.conjTranspose_mul, hQh] using congrArg Matrix.conjTranspose hQF
  let R : AmbientMatrix I := Q - F * Fᴴ
  have hQR : Q * R = R := by
    simp only [R, Matrix.mul_sub, hQQ, ← Matrix.mul_assoc, hQF]
  have hFR : Fᴴ * R = 0 := by
    rw [show R = Q - F * Fᴴ from rfl, Matrix.mul_sub, hFQ, ← Matrix.mul_assoc, hF, Matrix.one_mul,
      sub_self]
  have hJR : Jᴴ * R = 0 := by
    have h : r • (Jᴴ * R) = 0 := by
      simpa only [F, X, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
        hQh, Matrix.smul_mul, Matrix.mul_assoc, hQR] using hFR
    exact (smul_eq_zero.mp h).resolve_left hr
  have hprojR : (Q - J * Jᴴ) * R = R := by
    rw [Matrix.sub_mul, hQR, Matrix.mul_assoc, hJR, Matrix.mul_zero, sub_zero]
  have hR := Matrix.l2_opNorm_mul (Q - J * Jᴴ) R
  rw [hprojR] at hR
  have hzero : R = 0 := by
    by_contra hne
    have hn := norm_pos_iff.mpr hne
    exact (not_lt_of_ge hR) (by simpa using mul_lt_mul_of_pos_right hnear hn)
  exact ⟨hF, (sub_eq_zero.mp hzero).symm, real_smul_column hX.1 r⟩
/-! ### Smoothness on the actual seed windows -/

private def entryCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (i : m) (j : n) :
    Matrix m n ℂ →L[ℝ] ℂ :=
  ({ toFun := fun A => A i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix m n ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

private def ofEntriesCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    (m → n → ℂ) →L[ℝ] Matrix m n ℂ :=
  ({ toFun := fun A => Matrix.of A
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : (m → n → ℂ) →ₗ[ℝ] Matrix m n ℂ).toContinuousLinearMap

private theorem matrix_smooth_of_entries {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {S : Set E4} {A : E4 → Matrix m n ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) S) : ContDiffOn ℝ ∞ A S := by
  have h : ContDiffOn ℝ ∞ (fun x i j => A x i j) S :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (hA i))
  exact (ofEntriesCLM (m := m) (n := n)).contDiff.comp_contDiffOn h

private theorem matrix_entry_smooth {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {S : Set E4} {A : E4 → Matrix m n ℂ} (hA : ContDiffOn ℝ ∞ A S) (i : m) (j : n) :
    ContDiffOn ℝ ∞ (fun x => A x i j) S :=
  (entryCLM i j).contDiff.comp_contDiffOn hA

private theorem matrix_mul_smooth {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l]
    {S : Set E4} {A : E4 → Matrix m n ℂ} {B : E4 → Matrix n l ℂ}
    (hA : ContDiffOn ℝ ∞ A S) (hB : ContDiffOn ℝ ∞ B S) :
    ContDiffOn ℝ ∞ (fun x => A x * B x) S := by
  apply matrix_smooth_of_entries
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun k _ => (matrix_entry_smooth hA i k).mul (matrix_entry_smooth hB k j))

private theorem matrix_adjoint_smooth {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {S : Set E4} {A : E4 → Matrix m n ℂ} (hA : ContDiffOn ℝ ∞ A S) :
    ContDiffOn ℝ ∞ (fun x => (A x)ᴴ) S := by
  apply matrix_smooth_of_entries
  intro i j
  exact (starL ℝ (A := ℂ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn (matrix_entry_smooth hA j i)

theorem the_actual_normalized_projection_frame_is_smooth_on_its_original_window :
    ExpectedActualNormalizedProjectionFrameIsSmoothOnItsOriginalWindow.{u} := by
  intro I _ _ U Q J _hU hQ hnear hproj hJ hJc
  have hX : ContDiffOn ℝ ∞ (fun x => Q x * J) U := matrix_mul_smooth hQ contDiffOn_const
  have hscale : ContDiffOn ℝ ∞ (fun x => actualGramScale (Q x * J)) U :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (matrix_entry_smooth (matrix_mul_smooth (matrix_adjoint_smooth hX) hX) 0 0)
  have hpos (x : E4) (hx : x ∈ U) : 0 < actualGramScale (Q x * J) := by
    have h := the_actual_nearby_projected_column_has_its_strict_gram_buffer I (Q x) J hJ (hnear x hx)
    exact h.1.trans_le h.2
  have hroot := hscale.sqrt (fun x hx => (hpos x hx).ne')
  have hinv := hroot.inv (fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne')
  refine ⟨hinv.smul hX, ?_⟩
  intro x hx
  exact the_actual_normalized_column_is_the_whole_original_projection_frame I (Q x) J
    (hproj x hx).1 (hproj x hx).2.1 (hproj x hx).2.2 hJ hJc (hnear x hx)

theorem the_actual_projection_has_its_smooth_frame_with_the_actual_seed :
    ExpectedActualProjectionHasItsSmoothFrameWithTheActualSeed.{u} := by
  intro I _ _ U x₀ Q η h i J hU hx₀ hQ hproj hweights hnear
  let W : Set E4 := U ∩ {x | ‖Q x - J * Jᴴ‖ < 1}
  have hcont : ContinuousOn (fun x => ‖Q x - J * Jᴴ‖) U :=
    (hQ.continuousOn.sub continuousOn_const).norm
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h := (hcont x hx.1).continuousAt (hU.mem_nhds hx.1)
    exact inter_mem (hU.mem_nhds hx.1) (h.preimage_mem_nhds (Iio_mem_nhds hx.2))
  have hJ : Jᴴ * J = (1 : Matrix2) :=
    OriginalFiniteCoulombCocycleHasItsAmbientProjection.the_actual_finite_frame_is_its_block_column
      I η h i x₀ hweights
  exact ⟨W, hW, ⟨hx₀, hnear⟩, inter_subset_left,
    the_actual_normalized_projection_frame_is_smooth_on_its_original_window I W Q J
      hW (hQ.mono inter_subset_left) (fun _ hx => hx.2) (fun x hx => hproj x hx.1) hJ
      (the_actual_weighted_cutoff_columns_keep_the_quaternionic_action I η h i x₀)⟩

/-! ### The literal SU(2) changes of frame -/

private theorem frame_cancel {I : Type u} [Fintype I] {F : FrameColumn I}
    (hF : Fᴴ * F = (1 : Matrix2)) {A B : Matrix2} (h : F * A = F * B) : A = B := by
  have hh := congrArg (fun X : FrameColumn I => Fᴴ * X) h
  simpa only [← Matrix.mul_assoc, hF, Matrix.one_mul] using hh

private theorem su2_eq_of_frame_mul {I : Type u} [Fintype I] {F : FrameColumn I}
    (hF : Fᴴ * F = (1 : Matrix2)) {a b : SU2}
    (h : F * (a : Matrix2) = F * (b : Matrix2)) : a = b :=
  Subtype.ext (frame_cancel hF h)

private theorem overlap_matrix_mem_su2 {I : Type u} [Fintype I] [DecidableEq I]
    {Q : AmbientMatrix I} {F G : FrameColumn I}
    (hF : NativeProjectionFrame Q F) (hG : NativeProjectionFrame Q G) :
    Fᴴ * G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let A : Matrix2 := Fᴴ * G
  have hu : Aᴴ * A = 1 := by
    rw [show A = Fᴴ * G from rfl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc Gᴴ, ← Matrix.mul_assoc F Fᴴ G, hF.2.1, frame_mul_adjoint_fixed hG, hG.1]
  have he : A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0) :=
    fiber_product_entries hF.2.2 hG.2.2
  have hd : A.det = (Aᴴ * A) 0 0 := by
    simp only [Matrix.det_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, he.1, he.2, star_neg, star_star]
    ring
  change A ∈ _
  exact Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr hu, by rw [hd, hu]; simp⟩

private def overlapUnit {I : Type u} [Fintype I] [DecidableEq I]
    {Q : AmbientMatrix I} {F G : FrameColumn I}
    (hF : NativeProjectionFrame Q F) (hG : NativeProjectionFrame Q G) : SU2 :=
  ⟨Fᴴ * G, overlap_matrix_mem_su2 hF hG⟩

private theorem frame_mul_overlap {I : Type u} [Fintype I] [DecidableEq I]
    {Q : AmbientMatrix I} {F G : FrameColumn I}
    (hF : NativeProjectionFrame Q F) (hG : NativeProjectionFrame Q G) :
    F * (Fᴴ * G) = G := by
  rw [← Matrix.mul_assoc, hF.2.1, frame_mul_adjoint_fixed hG]

theorem the_actual_projection_frames_read_their_literal_su2_overlap :
    ExpectedActualProjectionFramesReadTheirLiteralSU2Overlap.{u} := by
  intro I _ _ Q F G hF hG
  refine ⟨overlapUnit hF hG, ⟨rfl, frame_mul_overlap hF hG⟩, ?_⟩
  intro h hh
  exact Subtype.ext hh.1

theorem the_actual_projection_frames_give_their_smooth_triple_cocycle :
    ExpectedActualProjectionFramesGiveTheirSmoothTripleCocycle.{u,v} := by
  intro I J _ _ O Q F hs hF
  classical
  let h (i j : J) (x : E4) : SU2 :=
    if hx : x ∈ O i ∧ x ∈ O j then overlapUnit (hF i x hx.1) (hF j x hx.2) else 1
  have hval (i j : J) (x : E4) (hi : x ∈ O i) (hj : x ∈ O j) :
      (h i j x : Matrix2) = (F i x)ᴴ * F j x := by
    dsimp only [h]
    rw [dite_eq_left ⟨hi, hj⟩]
    rfl
  have hmul (i j : J) (x : E4) (hi : x ∈ O i) (hj : x ∈ O j) :
      F i x * (h i j x : Matrix2) = F j x := by
    rw [hval i j x hi hj]
    exact frame_mul_overlap (hF i x hi) (hF j x hj)
  refine ⟨h, ⟨?_, ?_⟩, ?_, hval⟩
  · intro i x hi
    apply Subtype.ext
    exact (hval i i x hi hi).trans (hF i x hi).1
  · intro i j k x hi hj hk
    apply su2_eq_of_frame_mul (hF i x hi).1
    change F i x * ((h i j x : Matrix2) * (h j k x : Matrix2)) = F i x * (h i k x : Matrix2)
    rw [← Matrix.mul_assoc, hmul i j x hi hj, hmul j k x hj hk, hmul i k x hi hk]
  · intro i j
    have hd := matrix_mul_smooth (matrix_adjoint_smooth ((hs i).mono inter_subset_left))
      ((hs j).mono inter_subset_right)
    exact hd.congr (fun x hx => hval i j x hx.1 hx.2)

/-! ### The original deck action and its mixed cocycle -/

private theorem move_projection_frame {I : Type u} [Fintype I] [DecidableEq I]
    {Q Q' B : AmbientMatrix I} {F : FrameColumn I} (hB : Bᴴ * B = 1)
    (hBc : quaternionicConj B = B) (hQ : Q' = B * Q * Bᴴ)
    (hF : NativeProjectionFrame Q F) : NativeProjectionFrame Q' (B * F) := by
  refine ⟨?_, ?_, quaternionic_mul_column hBc hF.2.2⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Fᴴ,
      ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, hF.1]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B, hF.2.1, hQ]

theorem the_actual_deck_keeps_the_same_smooth_projection_frame :
    ExpectedActualDeckKeepsTheSameSmoothProjectionFrame.{u,v} := by
  intro I Γ _ _ _ D B Q U F hD _hU hQ hF g x hx
  have hu := hD.2.2.2.1 g
  exact move_projection_frame hu.1 hu.2.2 (hQ g x hx) (hF x hx)

theorem the_actual_smooth_frames_read_their_literal_su2_deck_transport :
    ExpectedActualSmoothFramesReadTheirLiteralSU2DeckTransport.{u,v,w} := by
  intro I J Γ _ _ _ _ D B U O Q F hD _hU hsub hmap hQ hs hF
  classical
  have hmove (g : Γ) (i : J) (x : E4) (hx : x ∈ O i) :
      NativeProjectionFrame (Q (D g x)) (B g * F i x) :=
    move_projection_frame (hD.2.2.2.1 g).1 (hD.2.2.2.1 g).2.2
      (hQ g x (hsub i hx)) (hF i x hx)
  let k (g : Γ) (i : J) (x : E4) : SU2 :=
    if hx : x ∈ O i then
      overlapUnit (hF (g • i) (D g x) (hmap g i hx)) (hmove g i x hx)
    else 1
  have hval (g : Γ) (i : J) (x : E4) (hx : x ∈ O i) :
      (k g i x : Matrix2) = (F (g • i) (D g x))ᴴ * (B g * F i x) := by
    dsimp only [k]
    rw [dite_eq_left hx]
    rfl
  have hk (g : Γ) (i : J) (x : E4) (hx : x ∈ O i) :
      F (g • i) (D g x) * (k g i x : Matrix2) = B g * F i x := by
    rw [hval g i x hx]
    exact frame_mul_overlap (hF (g • i) (D g x) (hmap g i hx)) (hmove g i x hx)
  refine ⟨k, ?_, hval, ?_, ?_⟩
  · intro g i
    have hcomp := (hs (g • i)).2.comp (hD.1 g).contDiffOn (hmap g i)
    exact (matrix_mul_smooth (matrix_adjoint_smooth hcomp)
      (matrix_mul_smooth contDiffOn_const (hs i).2)).congr (fun x hx => hval g i x hx)
  · intro i x hx
    apply Subtype.ext
    rw [hval 1 i x hx, one_smul, hD.2.2.1 x, hD.2.2.2.2.2, Matrix.one_mul]
    exact (hF i x hx).1
  · intro g d i x hx
    have hi := hmap d i hx
    have hgd := hF (g • d • i) (D g (D d x)) (hmap g (d • i) hi)
    apply su2_eq_of_frame_mul hgd.1
    change F (g • d • i) (D g (D d x)) * (k (g * d) i x : Matrix2) =
      F (g • d • i) (D g (D d x)) * ((k g (d • i) (D d x) : Matrix2) * (k d i x : Matrix2))
    rw [← Matrix.mul_assoc, hk g (d • i) (D d x) hi, Matrix.mul_assoc, hk d i x hx,
      ← Matrix.mul_assoc, ← hD.2.2.2.2.1 g d, ← hD.2.1 g d x, ← mul_smul, hk (g * d) i x hx]

theorem the_actual_compact_projection_has_its_finite_native_seed_windows :
    ExpectedActualCompactProjectionHasItsFiniteNativeSeedWindows.{u} := by
  intro I _ _ K U O P Q η h hK hU hKU hKO hQ hproj hnear hP
  classical
  have hseed (x : K) : ∃ i, (x : E4) ∈ O i :=
    Set.mem_iUnion.mp (hKO x.property)
  choose i₀ hi₀ using hseed
  have hwindow (x : K) := the_actual_projection_has_its_smooth_frame_with_the_actual_seed
    I U x Q η h (i₀ x) hU (hKU x.property) hQ hproj (hnear x x.property).1
    (by rw [← hP (i₀ x) x x.property (hi₀ x)]; exact (hnear x x.property).2)
  choose W hWopen hWx hWU hWs hWframe using hwindow
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hWopen
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hWx ⟨x, hx⟩⟩)
  let e := (Fintype.equivFin {x // x ∈ s}).symm
  refine ⟨_, fun i => (e i).val, fun i => i₀ (e i).val, fun i => W (e i).val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hys, hyx⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨y, hys⟩, by simpa using hyx⟩
  · intro i
    exact ⟨hWx (e i).val, hi₀ (e i).val, hWopen (e i).val, hWU (e i).val,
      hWs (e i).val, hWframe (e i).val⟩

theorem the_actual_native_deck_and_overlap_laws_stay_compatible_on_the_same_frame :
    ExpectedActualNativeDeckAndOverlapLawsStayCompatibleOnTheSameFrame.{u,v,w} := by
  intro I J Γ _ _ _ _ D B O Q F h k hmap hF hh hk g i j x hi hj
  have hi' := hmap g i hi
  have hj' := hmap g j hj
  apply su2_eq_of_frame_mul (hF (g • i) (D g x) hi').1
  change F (g • i) (D g x) * ((k g i x : Matrix2) * (h i j x : Matrix2)) =
    F (g • i) (D g x) *
      ((h (g • i) (g • j) (D g x) : Matrix2) * (k g j x : Matrix2))
  rw [← Matrix.mul_assoc, hk g i x hi, Matrix.mul_assoc, hh i j x hi hj,
    ← Matrix.mul_assoc, hh (g • i) (g • j) (D g x) hi' hj', hk g j x hj]
end KnotHolonomy.ProofExecution20261113.OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames


