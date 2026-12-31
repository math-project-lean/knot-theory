import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

abbrev AmbientMatrix (I : Type u) := Matrix (I × Fin 2) (I × Fin 2) ℂ
abbrev FrameColumn (I : Type u) := Matrix (I × Fin 2) (Fin 2) ℂ

def fiberQuaternionic (z : Fin 2 → ℂ) (a : Fin 2) : ℂ :=
  if a = 0 then -(star (z 1)) else star (z 0)

def ambientQuaternionic {I : Type u} (z : (I × Fin 2) → ℂ) (a : I × Fin 2) : ℂ :=
  fiberQuaternionic (fun b => z (a.1, b)) a.2

def cutoffSquare {I : Type u} [Fintype I] (η : I → E4 → ℝ) (x : E4) : ℝ :=
  ∑ i, (η i x)^2

def actualWeight {I : Type u} [Fintype I] (η : I → E4 → ℝ) (i : I) (x : E4) : ℝ :=
  η i x / Real.sqrt (cutoffSquare η x)

def SupportedCutoffs {I : Type u} (O : I → Set E4) (η : I → E4 → ℝ) : Prop :=
  ∀ i, (∀ x, 0 ≤ η i x) ∧ tsupport (η i) ⊆ O i

def ActualCocycle {I : Type u} (O : I → Set E4) (h : I → I → E4 → SU2) : Prop :=
  (∀ i x, x ∈ O i → h i i x = 1) ∧
  ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → h i j x * h j k x = h i k x

def actualColumn {I : Type u} [Fintype I] (η : I → E4 → ℝ)
    (h : I → I → E4 → SU2) (i : I) (x : E4) : FrameColumn I :=
  fun a b => (actualWeight η a.1 x : ℂ) * (h a.1 i x : Matrix2) a.2 b

def localProjection {I : Type u} [Fintype I] (η : I → E4 → ℝ)
    (h : I → I → E4 → SU2) (i : I) (x : E4) : AmbientMatrix I :=
  actualColumn η h i x * (actualColumn η h i x)ᴴ

def deckBlocks {I : Type u} [DecidableEq I] (p : Equiv.Perm I) (w : I → E4 → SU2)
    (x : E4) : AmbientMatrix I :=
  fun a b => if a.1 = p b.1 then (w b.1 x : Matrix2) a.2 b.2 else 0

def ExpectedActualFiniteCutoffsNormalizeOnTheirSameCover : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (Ω : Set E4) (η : I → E4 → ℝ),
    SupportedCutoffs O η → (∀ x ∈ Ω, ∃ i, 0 < η i x) →
    (∀ x ∈ Ω, 0 < cutoffSquare η x) ∧
    (∀ i x, 0 ≤ actualWeight η i x) ∧
    (∀ i x, x ∉ O i → actualWeight η i x = 0) ∧
    (∀ x ∈ Ω, ∑ i, (actualWeight η i x)^2 = 1) ∧
    (∀ i, tsupport (actualWeight η i) ⊆ O i) ∧
    ((∀ i, ContDiff ℝ ∞ (η i)) → ∀ i, ContDiffOn ℝ ∞ (actualWeight η i) Ω)

def ExpectedActualFiniteFrameIsItsBlockColumn : Prop :=
  ∀ (I : Type u) [Fintype I] (η : I → E4 → ℝ) (h : I → I → E4 → SU2) (i : I) (x : E4),
    (∑ k, (actualWeight η k x)^2 = 1) →
    (actualColumn η h i x)ᴴ * actualColumn η h i x = (1 : Matrix2)

def ExpectedActualOverlappingFramesGiveTheSameColumn : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    SupportedCutoffs O η → ActualCocycle O h →
    ∀ i j x, x ∈ O i → x ∈ O j →
      actualColumn η h i x * (h i j x : Matrix2) = actualColumn η h j x

def ExpectedActualColumnProjectionFixesExactlyItsFrameRange : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (η : I → E4 → ℝ) (h : I → I → E4 → SU2)
    (i : I) (x : E4),
    let J := actualColumn η h i x
    let P := localProjection η h i x
    (∑ k, (actualWeight η k x)^2 = 1) →
    Pᴴ = P ∧ P * P = P ∧ P * J = J ∧ Jᴴ * P = Jᴴ ∧
    (∀ z : (I × Fin 2) → ℂ, P.mulVec z = z ↔ ∃ w : Fin 2 → ℂ, J.mulVec w = z) ∧
    Function.Injective J.mulVec ∧
    (∀ w : Fin 2 → ℂ, J.mulVec (fiberQuaternionic w) = ambientQuaternionic (J.mulVec w)) ∧
    (∀ z : (I × Fin 2) → ℂ, P.mulVec (ambientQuaternionic z) = ambientQuaternionic (P.mulVec z))

def ExpectedActualOverlapRecoversItsOriginalFrameTransition : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    SupportedCutoffs O η → ActualCocycle O h →
    ∀ i j x, x ∈ O i → x ∈ O j → (∑ k, (actualWeight η k x)^2 = 1) →
      (actualColumn η h i x)ᴴ * actualColumn η h j x = (h i j x : Matrix2) ∧
      localProjection η h i x = localProjection η h j x

def ExpectedActualCutoffBlocksKeepTheSameOverlapRegularity : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (Ω : Set E4)
    (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    (∀ i, IsOpen (O i)) → (∀ i, ContDiff ℝ ∞ (η i)) → SupportedCutoffs O η →
    (∀ x ∈ Ω, ∃ i, 0 < η i x) →
    ((∀ i j, ContinuousOn (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
      ∀ i, ContinuousOn (actualColumn η h i) (Ω ∩ O i)) ∧
    ((∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
      ∀ i, ContDiffOn ℝ ∞ (actualColumn η h i) (Ω ∩ O i))

def ExpectedActualLocalProjectionsGiveOneSameGlobalProjection : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (O : I → Set E4) (Ω : Set E4)
    (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    IsOpen Ω → Ω ⊆ ⋃ i, O i → (∀ i, IsOpen (O i)) →
    (∀ i, ContDiff ℝ ∞ (η i)) → SupportedCutoffs O η → (∀ x ∈ Ω, ∃ i, 0 < η i x) →
    ActualCocycle O h →
    ∃ P : E4 → AmbientMatrix I,
      (∀ i x, x ∈ Ω → x ∈ O i → P x = localProjection η h i x) ∧
      (∀ x ∈ Ω, (P x)ᴴ = P x ∧ P x * P x = P x ∧
        ∀ z : (I × Fin 2) → ℂ,
          (P x).mulVec (ambientQuaternionic z) = ambientQuaternionic ((P x).mulVec z)) ∧
      ((∀ i j, ContinuousOn (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
        ContinuousOn P Ω) ∧
      ((∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
        ContDiffOn ℝ ∞ P Ω) ∧
      ∀ P' : E4 → AmbientMatrix I, (∀ i x, x ∈ Ω → x ∈ O i →
        P' x = localProjection η h i x) → EqOn P' P Ω

def ExpectedActualDeckBlocksAreUnitaryOnTheirOriginalIndices : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
    (w : I → E4 → SU2) (x : E4),
    let B := deckBlocks p w x
    Bᴴ * B = 1 ∧ B * Bᴴ = 1 ∧
    (∀ (i : I) (a b : Fin 2), B (p i, a) (i, b) = (w i x : Matrix2) a b)

def ExpectedActualDeckBlocksComposeWithTheirExactFiberActions : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p q : Equiv.Perm I)
    (w z : I → E4 → SU2) (x y : E4),
    let v := fun i (_ : E4) => w (q i) y * z i x
    deckBlocks p w y * deckBlocks q z x = deckBlocks (q.trans p) v x

def ExpectedActualDeckPullbackIntertwinesTheSameColumns : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
    (O : I → Set E4) (η : I → E4 → ℝ) (h : I → I → E4 → SU2)
    (w : I → E4 → SU2) (D : E4 → E4),
    SupportedCutoffs O η →
    (∀ i x, actualWeight η (p i) (D x) = actualWeight η i x) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      h (p i) (p j) (D x) = w i x * h i j x * (w j x)⁻¹) →
    ∀ i x, x ∈ O i →
      actualColumn η h (p i) (D x) * (w i x : Matrix2) =
        deckBlocks p w x * actualColumn η h i x

def ExpectedActualSameGlobalProjectionKeepsItsAmbientDeckAction : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
    (O : I → Set E4) (Ω : Set E4) (η : I → E4 → ℝ) (h : I → I → E4 → SU2)
    (w : I → E4 → SU2) (D : E4 → E4) (P : E4 → AmbientMatrix I),
    Ω ⊆ ⋃ i, O i → MapsTo D Ω Ω → SupportedCutoffs O η →
    (∀ i, MapsTo D (O i) (O (p i))) →
    (∀ i x, actualWeight η (p i) (D x) = actualWeight η i x) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      h (p i) (p j) (D x) = w i x * h i j x * (w j x)⁻¹) →
    (∀ i x, x ∈ Ω → x ∈ O i → P x = localProjection η h i x) →
    ∀ x ∈ Ω, P (D x) = deckBlocks p w x * P x * (deckBlocks p w x)ᴴ

def ExpectedActualAffineRelativeGaugesSupplyTheirSameAmbientProjection : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (O : I → Set E4) (Ω : Set E4)
    (η : I → E4 → ℝ) (c : I → E4) (r : I → ℝ) (U : I → E4 → SU2),
    let chart := fun i (x : E4) => c i + r i • x
    let back := fun i (x : E4) => (r i)⁻¹ • (x - c i)
    let h := fun i j x => U i (back i x) * (U j (back j x))⁻¹
    (∀ i, 0 < r i) →
    IsOpen Ω → Ω ⊆ ⋃ i, O i → (∀ i, IsOpen (O i)) →
    (∀ i, ContDiff ℝ ∞ (η i)) → SupportedCutoffs O η → (∀ x ∈ Ω, ∃ i, 0 < η i x) →
    (∀ i j, ContinuousOn (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
    ActualCocycle O h ∧
    (∀ i j x, h i j (chart i x) =
      U i x * (U j ((r j)⁻¹ • (chart i x - c j)))⁻¹) ∧
    ∃ P : E4 → AmbientMatrix I, ContinuousOn P Ω ∧
      (∀ i x, x ∈ Ω → x ∈ O i → P x = localProjection η h i x) ∧
      ∀ x ∈ Ω, (P x)ᴴ = P x ∧ P x * P x = P x ∧
        ∀ z : (I × Fin 2) → ℂ,
          (P x).mulVec (ambientQuaternionic z) = ambientQuaternionic ((P x).mulVec z)

/-! ### Normalized cutoffs and block frames -/

private theorem weight_eq_zero_of_not_mem {I : Type u} [Fintype I]
    {O : I → Set E4} {η : I → E4 → ℝ} (hη : SupportedCutoffs O η)
    {i : I} {x : E4} (hx : x ∉ O i) : actualWeight η i x = 0 := by
  have hzero : η i x = 0 := by
    by_contra hne
    exact hx ((hη i).2 (subset_tsupport _ hne))
  simp [actualWeight, hzero]

private theorem cutoff_square_pos {I : Type u} [Fintype I] {η : I → E4 → ℝ}
    {x : E4} (hx : ∃ i, 0 < η i x) : 0 < cutoffSquare η x := by
  classical
  obtain ⟨i, hi⟩ := hx
  exact (sq_pos_of_pos hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (η j x)) (Finset.mem_univ i))

private theorem cutoff_square_smooth {I : Type u} [Fintype I] {η : I → E4 → ℝ}
    (hη : ∀ i, ContDiff ℝ ∞ (η i)) : ContDiff ℝ ∞ (cutoffSquare η) := by
  exact contDiffOn_univ.mp (ContDiffOn.sum (fun i _ => ((hη i).pow 2).contDiffOn))

theorem the_actual_finite_cutoffs_normalize_on_their_same_cover :
    ExpectedActualFiniteCutoffsNormalizeOnTheirSameCover.{u} := by
  classical
  intro I _ O Ω η hη hCover
  have hpos : ∀ x ∈ Ω, 0 < cutoffSquare η x := fun x hx => cutoff_square_pos (hCover x hx)
  refine ⟨hpos, ?_, fun _ _ => weight_eq_zero_of_not_mem hη, ?_, ?_, ?_⟩
  · intro i x
    exact div_nonneg ((hη i).1 x) (Real.sqrt_nonneg _)
  · intro x hx
    have hsq := hpos x hx
    simp only [actualWeight, div_pow, ← Finset.sum_div, Real.sq_sqrt hsq.le]
    exact div_self hsq.ne'
  · intro i
    apply (closure_mono ?_).trans (hη i).2
    intro x hx
    change actualWeight η i x ≠ 0 at hx
    change η i x ≠ 0
    intro hz
    exact hx (by simp [actualWeight, hz])
  · intro hs i
    exact (hs i).contDiffOn.div ((cutoff_square_smooth hs).contDiffOn.sqrt
      (fun x hx => (hpos x hx).ne')) (fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne')

private theorem su2_adjoint_mul (g : SU2) : (g : Matrix2)ᴴ * (g : Matrix2) = 1 := by
  exact (Matrix.mem_unitaryGroup_iff').mp g.property.1

private theorem su2_mul_adjoint (g : SU2) : (g : Matrix2) * (g : Matrix2)ᴴ = 1 := by
  exact (Matrix.mem_unitaryGroup_iff).mp g.property.1

private theorem su2_inv_matrix (g : SU2) : (↑g⁻¹ : Matrix2) = (g : Matrix2)ᴴ := rfl

private theorem star_real (s : ℝ) : star (s : ℂ) = (s : ℂ) := by simp

theorem the_actual_finite_frame_is_its_block_column :
    ExpectedActualFiniteFrameIsItsBlockColumn.{u} := by
  intro I _ η h i x hnorm
  have hcomplex : (∑ k, (actualWeight η k x : ℂ)^2) = 1 := by exact_mod_cast hnorm
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ k, (actualWeight η k x : ℂ)^2 *
        (((h k i x : Matrix2)ᴴ * (h k i x : Matrix2)) a b) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [actualColumn, Matrix.conjTranspose_apply, star_mul, star_real]
      ring
    _ = _ := by simp only [su2_adjoint_mul, ← Finset.sum_mul, hcomplex, one_mul]

theorem the_same_actual_overlapping_frames_give_their_column :
    ExpectedActualOverlappingFramesGiveTheSameColumn.{u} := by
  intro I _ O η h hη hc i j x hi hj
  ext a b
  rcases a with ⟨k, a⟩
  change (∑ t, (actualWeight η k x : ℂ) * (h k i x : Matrix2) a t *
    (h i j x : Matrix2) t b) = (actualWeight η k x : ℂ) * (h k j x : Matrix2) a b
  by_cases hk : x ∈ O k
  · have hm : (h k i x : Matrix2) * (h i j x : Matrix2) = (h k j x : Matrix2) :=
      congrArg (fun g : SU2 => (g : Matrix2)) (hc.2 k i j x hk hi hj)
    calc
      _ = (actualWeight η k x : ℂ) *
          ((h k i x : Matrix2) * (h i j x : Matrix2)) a b := by
        simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = _ := by rw [hm]
  · simp [weight_eq_zero_of_not_mem hη hk]

/-! ### Quaternionic action and the projection range -/

private theorem special_unitary_adjugate (g : SU2) :
    (g : Matrix2)ᴴ = (g : Matrix2).adjugate := by
  have hdet : (g : Matrix2).det = 1 := g.property.2
  calc
    (g : Matrix2)ᴴ = (g : Matrix2)ᴴ * (g * (g : Matrix2).adjugate) := by
      rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
    _ = (g : Matrix2).adjugate := by rw [← Matrix.mul_assoc, su2_adjoint_mul, one_mul]

private theorem su2_quaternionic (g : SU2) (v : Fin 2 → ℂ) :
    (g : Matrix2).mulVec (fiberQuaternionic v) =
      fiberQuaternionic ((g : Matrix2).mulVec v) := by
  let A : Matrix2 := g
  have hA : Aᴴ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] :=
    (special_unitary_adjugate g).trans (Matrix.adjugate_fin_two A)
  have h00 : star (A 0 0) = A 1 1 := by
    simpa using congrFun (congrFun hA (0 : Fin 2)) (0 : Fin 2)
  have h01 : star (A 1 0) = -A 0 1 := by
    simpa using congrFun (congrFun hA (0 : Fin 2)) (1 : Fin 2)
  have h10 : star (A 0 1) = -A 1 0 := by
    simpa using congrFun (congrFun hA (1 : Fin 2)) (0 : Fin 2)
  have h11 : star (A 1 1) = A 0 0 := by
    simpa using congrFun (congrFun hA (1 : Fin 2)) (1 : Fin 2)
  change A.mulVec (fiberQuaternionic v) = fiberQuaternionic (A.mulVec v)
  ext a
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fiberQuaternionic,
      star_add, star_mul, h00, h01, h10, h11] <;> ring

private theorem scaled_block_quaternionic (s : ℝ) (g : SU2) (v : Fin 2 → ℂ) :
    ((s : ℂ) • (g : Matrix2)).mulVec (fiberQuaternionic v) =
      fiberQuaternionic (((s : ℂ) • (g : Matrix2)).mulVec v) := by
  have hscale (w : Fin 2 → ℂ) (a : Fin 2) :
      (((s : ℂ) • (g : Matrix2)).mulVec w) a = (s : ℂ) * ((g : Matrix2).mulVec w) a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hgv := su2_quaternionic g v
  ext a
  rw [hscale, hgv]
  by_cases ha : a = 0
  · simp only [fiberQuaternionic, ite_eq_left ha, hscale, star_mul, star_real]
    ring
  · simp only [fiberQuaternionic, ite_eq_right ha, hscale, star_mul, star_real]
    ring

private theorem fiber_quaternionic_sum {I : Type u} [Fintype I]
    (v : I → Fin 2 → ℂ) (a : Fin 2) :
    fiberQuaternionic (fun b => ∑ k, v k b) a = ∑ k, fiberQuaternionic (v k) a := by
  fin_cases a <;> simp [fiberQuaternionic, star_sum, Finset.sum_neg_distrib]

private theorem actual_column_quaternionic {I : Type u} [Fintype I]
    (η : I → E4 → ℝ) (h : I → I → E4 → SU2) (i : I) (x : E4) (v : Fin 2 → ℂ) :
    (actualColumn η h i x).mulVec (fiberQuaternionic v) =
      ambientQuaternionic ((actualColumn η h i x).mulVec v) := by
  ext a
  rcases a with ⟨k, a⟩
  exact congrFun (scaled_block_quaternionic (actualWeight η k x) (h k i x) v) a

private theorem adjoint_column_quaternionic {I : Type u} [Fintype I]
    (η : I → E4 → ℝ) (h : I → I → E4 → SU2) (i : I) (x : E4) (z : I × Fin 2 → ℂ) :
    (actualColumn η h i x)ᴴ.mulVec (ambientQuaternionic z) =
      fiberQuaternionic ((actualColumn η h i x)ᴴ.mulVec z) := by
  let block (k : I) : Matrix2 := (actualWeight η k x : ℂ) • ((h k i x)⁻¹ : SU2)
  have hsplit (v : I × Fin 2 → ℂ) (a : Fin 2) :
      ((actualColumn η h i x)ᴴ.mulVec v) a =
      ∑ k, ((block k).mulVec (fun b => v (k, b))) a := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro b _
    simp only [block, Matrix.conjTranspose_apply, actualColumn, Matrix.smul_apply, smul_eq_mul,
      su2_inv_matrix, star_mul, star_real]
    ring
  ext a
  rw [hsplit, show (actualColumn η h i x)ᴴ.mulVec z =
    (fun b => ∑ k, ((block k).mulVec (fun d => z (k, d))) b) from funext (hsplit z),
    fiber_quaternionic_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact congrFun (scaled_block_quaternionic (actualWeight η k x) (h k i x)⁻¹
    (fun b => z (k, b))) a

theorem the_actual_column_projection_fixes_exactly_its_frame_range :
    ExpectedActualColumnProjectionFixesExactlyItsFrameRange.{u} := by
  intro I _ _ η h i x J P hn
  have hJ : Jᴴ * J = (1 : Matrix2) := the_actual_finite_frame_is_its_block_column I η h i x hn
  have hP : P = J * Jᴴ := rfl
  have hPstar : Pᴴ = P := by simp [hP, Matrix.conjTranspose_mul]
  have hPJ : P * J = J := by rw [hP, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hJP : Jᴴ * P = Jᴴ := by rw [hP, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hPP : P * P = P := by rw [hP, ← Matrix.mul_assoc, Matrix.mul_assoc J Jᴴ J, hJ, Matrix.mul_one]
  refine ⟨hPstar, hPP, hPJ, hJP, ?_, ?_, actual_column_quaternionic η h i x, ?_⟩
  · intro z
    constructor
    · intro hz
      exact ⟨Jᴴ.mulVec z, by simpa only [Matrix.mulVec_mulVec, ← hP] using hz⟩
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hPJ]
  · intro v w hvw
    have heq := congrArg Jᴴ.mulVec hvw
    simpa only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec] using heq
  · intro z
    rw [hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      adjoint_column_quaternionic, actual_column_quaternionic]

theorem the_actual_overlap_recovers_its_original_frame_transition :
    ExpectedActualOverlapRecoversItsOriginalFrameTransition.{u} := by
  intro I _ O η h hη hc i j x hi hj hn
  have htrans := the_same_actual_overlapping_frames_give_their_column I O η h hη hc i j x hi hj
  have hJ := the_actual_finite_frame_is_its_block_column I η h i x hn
  constructor
  · rw [← htrans, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  · change actualColumn η h i x * (actualColumn η h i x)ᴴ =
      actualColumn η h j x * (actualColumn η h j x)ᴴ
    rw [← htrans, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (h i j x : Matrix2), su2_mul_adjoint, Matrix.one_mul]

/-! ### Local regularity and the common projection -/

theorem the_actual_cutoff_blocks_keep_the_same_overlap_regularity :
    ExpectedActualCutoffBlocksKeepTheSameOverlapRegularity.{u} := by
  intro I _ O Ω η h hO hη hSupport hCover
  have hweight := (the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η
    hSupport hCover).2.2.2.2.2 hη
  have hsupport := (the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η
    hSupport hCover).2.2.2.2.1
  have hzero (i k : I) (a b : Fin 2) {x : E4} (hx : x ∉ tsupport (actualWeight η k)) :
      (fun y => actualColumn η h i y (k, a) b) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [(isClosed_tsupport (actualWeight η k)).isOpen_compl.mem_nhds hx] with y hy
    have hy0 : actualWeight η k y = 0 := by
      by_contra hne
      exact hy (subset_tsupport _ hne)
    simp [actualColumn, hy0]
  have hw (k : I) : ContDiffOn ℝ ∞ (fun x => (actualWeight η k x : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hweight k)
  constructor
  · intro hcont i
    refine continuousOn_pi.2 (fun ⟨k, a⟩ => continuousOn_pi.2 (fun b => ?_))
    intro x hx
    by_cases hs : x ∈ tsupport (actualWeight η k)
    · have hxover : x ∈ O k ∩ O i := ⟨hsupport k hs, hx.2⟩
      have hg := continuousOn_pi.1 (continuousOn_pi.1 (hcont k i) a) b
      have hga := ((hO k).inter (hO i)).continuousOn_iff.1 hg hxover
      exact ((hw k).continuousOn x hx.1).mono inter_subset_left |>.mul hga.continuousWithinAt
    · have hz := hzero i k a b hs
      exact (continuousAt_const.congr hz.symm).continuousWithinAt
  · intro hdiff i
    refine contDiffOn_pi.2 (fun ⟨k, a⟩ => contDiffOn_pi.2 (fun b => ?_))
    intro x hx
    by_cases hs : x ∈ tsupport (actualWeight η k)
    · have hxover : x ∈ O k ∩ O i := ⟨hsupport k hs, hx.2⟩
      have hg := contDiffOn_pi.1 (contDiffOn_pi.1 (hdiff k i) a) b
      have hga := ((hO k).inter (hO i)).contDiffOn_iff.1 hg hxover
      exact ((hw k) x hx.1).mono inter_subset_left |>.mul hga.contDiffWithinAt
    · have hz := hzero i k a b hs
      exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hz).contDiffWithinAt

private theorem projection_continuous_on {I : Type u} [Fintype I]
    {η : I → E4 → ℝ} {h : I → I → E4 → SU2} {i : I} {S : Set E4}
    (hJ : ContinuousOn (actualColumn η h i) S) : ContinuousOn (localProjection η h i) S := by
  refine continuousOn_pi.2 (fun a => continuousOn_pi.2 (fun b => ?_))
  simp only [localProjection, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuousOn_finsetSum _ (fun k _ =>
    (continuousOn_pi.1 (continuousOn_pi.1 hJ a) k).mul
      ((continuousOn_pi.1 (continuousOn_pi.1 hJ b) k).star))

private theorem projection_smooth_on {I : Type u} [Fintype I]
    {η : I → E4 → ℝ} {h : I → I → E4 → SU2} {i : I} {S : Set E4}
    (hJ : ContDiffOn ℝ ∞ (actualColumn η h i) S) : ContDiffOn ℝ ∞ (localProjection η h i) S := by
  refine contDiffOn_pi.2 (fun a => contDiffOn_pi.2 (fun b => ?_))
  simp only [localProjection, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact ContDiffOn.sum (fun k _ =>
    (contDiffOn_pi.1 (contDiffOn_pi.1 hJ a) k).mul
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        (contDiffOn_pi.1 (contDiffOn_pi.1 hJ b) k)))

theorem the_actual_local_projections_give_one_same_global_projection :
    ExpectedActualLocalProjectionsGiveOneSameGlobalProjection.{u} := by
  classical
  intro I _ _ O Ω η h hΩ hCover hO hη hSupport hPos hc
  let P (x : E4) : AmbientMatrix I :=
    if hx : ∃ i, x ∈ O i then localProjection η h (Classical.choose hx) x else 0
  have hn := (the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η
    hSupport hPos).2.2.2.1
  have hP (i : I) (x : E4) (hx : x ∈ Ω) (hi : x ∈ O i) :
      P x = localProjection η h i x := by
    have hex : ∃ k, x ∈ O k := ⟨i, hi⟩
    dsimp [P]
    rw [dite_eq_left hex]
    exact (the_actual_overlap_recovers_its_original_frame_transition I O η h hSupport hc
      (Classical.choose hex) i x (Classical.choose_spec hex) hi (hn x hx)).2
  have hcharts := the_actual_cutoff_blocks_keep_the_same_overlap_regularity
    I O Ω η h hO hη hSupport hPos
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
    rw [hP i x hx hi]
    have hproj := the_actual_column_projection_fixes_exactly_its_frame_range I η h i x (hn x hx)
    exact ⟨hproj.1, hproj.2.1, hproj.2.2.2.2.2.2.2⟩
  · intro hcont
    apply hΩ.continuousOn_iff.2
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
    have hl := (projection_continuous_on (hcharts.1 hcont i)).congr
      (fun y hy => hP i y hy.1 hy.2)
    exact (hΩ.inter (hO i)).continuousOn_iff.1 hl ⟨hx, hi⟩
  · intro hdiff
    apply hΩ.contDiffOn_iff.2
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
    have hl := (projection_smooth_on (hcharts.2 hdiff i)).congr
      (fun y hy => hP i y hy.1 hy.2)
    exact (hΩ.inter (hO i)).contDiffOn_iff.1 hl ⟨hx, hi⟩
  · intro P' hP' x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
    exact (hP' i x hx hi).trans (hP i x hx hi).symm

/-! ### Deck blocks and their action on the common projection -/

private theorem deck_mul_column_entry {I : Type u} [Fintype I] [DecidableEq I]
    {K : Type*} (p : Equiv.Perm I) (w : I → E4 → SU2) (x : E4)
    (J : Matrix (I × Fin 2) K ℂ) (i : I) (a : Fin 2) (b : K) :
    (deckBlocks p w x * J) (p i, a) b =
      ∑ t, (w i x : Matrix2) a t * J (i, t) b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, deckBlocks]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : p i ≠ p j := fun hh => hj (p.injective hh).symm
    simp [hne]
  · simp

theorem the_actual_deck_blocks_compose_with_their_exact_fiber_actions :
    ExpectedActualDeckBlocksComposeWithTheirExactFiberActions.{u} := by
  intro I _ _ p q w z x y v
  ext a b
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  obtain ⟨k, rfl⟩ := p.surjective i
  rw [deck_mul_column_entry]
  by_cases hkj : k = q j
  · subst k
    change (∑ t, (w (q j) y : Matrix2) a t * deckBlocks q z x (q j, t) (j, b)) =
      deckBlocks (q.trans p) v x (p (q j), a) (j, b)
    simp only [deckBlocks, Equiv.trans_apply, ite_true, eq_self, v]
    rfl
  · have hp : p k ≠ (q.trans p) j := fun he => hkj (p.injective he)
    simp [deckBlocks, hkj, show p k ≠ p (q j) from hp]

private theorem deck_blocks_adjoint {I : Type u} [DecidableEq I]
    (p : Equiv.Perm I) (w : I → E4 → SU2) (x : E4) :
    (deckBlocks p w x)ᴴ = deckBlocks p.symm (fun i y => (w (p.symm i) y)⁻¹) x := by
  ext a b
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  obtain ⟨k, rfl⟩ := p.surjective j
  by_cases hik : i = k
  · subst k
    simp [deckBlocks, su2_inv_matrix, Matrix.conjTranspose_apply]
  · have hpi : p k ≠ p i := fun hh => hik (p.injective hh).symm
    simp [deckBlocks, Matrix.conjTranspose_apply, hpi, hik]

private theorem deck_identity {I : Type u} [DecidableEq I] (x : E4) :
    deckBlocks (Equiv.refl I) (fun _ _ => 1) x = 1 := by
  ext a b
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [deckBlocks, Matrix.one_apply]
  · simp [deckBlocks, hij]

theorem the_actual_deck_blocks_are_unitary_on_their_original_indices :
    ExpectedActualDeckBlocksAreUnitaryOnTheirOriginalIndices.{u} := by
  intro I _ _ p w x B
  let wInv (i : I) (y : E4) := (w (p.symm i) y)⁻¹
  have hstar : Bᴴ = deckBlocks p.symm wInv x := deck_blocks_adjoint p w x
  refine ⟨?_, ?_, fun i a b => ?_⟩
  · rw [hstar]
    have hc := the_actual_deck_blocks_compose_with_their_exact_fiber_actions I p.symm p wInv w x x
    change deckBlocks p.symm wInv x * deckBlocks p w x =
      (1 : AmbientMatrix I)
    rw [hc]
    have hp : p.trans p.symm = Equiv.refl I := by ext i; exact p.symm_apply_apply i
    have hw : (fun (i : I) (_ : E4) => wInv (p i) x * w i x) = (fun _ _ => 1) := by
      funext i y
      simp [wInv]
    rw [hp, hw, deck_identity]
  · rw [hstar]
    have hc := the_actual_deck_blocks_compose_with_their_exact_fiber_actions I p p.symm w wInv x x
    change deckBlocks p w x * deckBlocks p.symm wInv x =
      (1 : AmbientMatrix I)
    rw [hc]
    have hp : p.symm.trans p = Equiv.refl I := by ext i; exact p.apply_symm_apply i
    have hw : (fun (i : I) (_ : E4) => w (p.symm i) x * wInv i x) = (fun _ _ => 1) := by
      funext i y
      simp [wInv]
    rw [hp, hw, deck_identity]
  · simp [B, deckBlocks]

theorem the_actual_deck_pullback_intertwines_the_same_columns :
    ExpectedActualDeckPullbackIntertwinesTheSameColumns.{u} := by
  intro I _ _ p O η h w D hη hWeight hDeck i x hi
  ext a b
  rcases a with ⟨j, a⟩
  obtain ⟨k, rfl⟩ := p.surjective j
  rw [deck_mul_column_entry]
  change (∑ t, (actualWeight η (p k) (D x) : ℂ) * (h (p k) (p i) (D x) : Matrix2) a t *
      (w i x : Matrix2) t b) =
    ∑ t, (w k x : Matrix2) a t * ((actualWeight η k x : ℂ) * (h k i x : Matrix2) t b)
  rw [hWeight k x]
  by_cases hk : x ∈ O k
  · have hgroup : h (p k) (p i) (D x) * w i x = w k x * h k i x := by
      rw [hDeck k i x hk hi, mul_assoc, inv_mul_cancel, mul_one]
    have hmat : (h (p k) (p i) (D x) : Matrix2) * (w i x : Matrix2) =
        (w k x : Matrix2) * (h k i x : Matrix2) :=
      congrArg (fun g : SU2 => (g : Matrix2)) hgroup
    calc
      _ = (actualWeight η k x : ℂ) *
          ((h (p k) (p i) (D x) : Matrix2) * (w i x : Matrix2)) a b := by
        simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = (actualWeight η k x : ℂ) * ((w k x : Matrix2) * (h k i x : Matrix2)) a b := by rw [hmat]
      _ = _ := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
  · simp [weight_eq_zero_of_not_mem hη hk]

theorem the_same_actual_global_projection_keeps_its_ambient_deck_action :
    ExpectedActualSameGlobalProjectionKeepsItsAmbientDeckAction.{u} := by
  intro I _ _ p O Ω η h w D P hCover hD hη hMaps hWeight hDeck hP x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
  have hframe := the_actual_deck_pullback_intertwines_the_same_columns
    I p O η h w D hη hWeight hDeck i x hi
  let J := actualColumn η h i x
  let J' := actualColumn η h (p i) (D x)
  let B := deckBlocks p w x
  let W : Matrix2 := w i x
  change J' * W = B * J at hframe
  rw [hP (p i) (D x) (hD hx) (hMaps i hi), hP i x hx hi]
  change J' * J'ᴴ = B * (J * Jᴴ) * Bᴴ
  calc
    J' * J'ᴴ = (J' * W) * (J' * W)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W,
        show W * Wᴴ = 1 from su2_mul_adjoint (w i x), Matrix.one_mul]
    _ = B * (J * Jᴴ) * Bᴴ := by
      rw [hframe, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-! ### The original affine transition -/

theorem the_actual_affine_relative_gauges_supply_their_same_ambient_projection :
    ExpectedActualAffineRelativeGaugesSupplyTheirSameAmbientProjection.{u} := by
  intro I _ _ O Ω η c r U chart back h hr hΩ hCover hO hη hSupport hPos hcont
  let T (i j : I) (x : E4) := back j (chart i x)
  let rel (i j : I) (x : E4) :=
    OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (U i) (U j ∘ T i j) x
  have parent :=
    OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap.the_actual_affine_triple_overlaps_keep_their_literal_gauge_cocycle I c r U hr
  have hBack (i : I) (x : E4) : back i (chart i x) = x := (parent.2.1 i x).1
  have hChart (i : I) (y : E4) : chart i (back i y) = y := by
    change c i + r i • ((r i)⁻¹ • (y - c i)) = y
    rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
    abel
  have hDiag (i : I) (y : E4) : h i i y = 1 := by
    apply Subtype.ext
    have hh : rel i i (back i y) = 1 := (parent.2.1 i (back i y)).2
    change (↑(U i (back i y) * (U i (back i (chart i (back i y))))⁻¹) : Matrix2) = 1 at hh
    rw [hChart] at hh
    exact hh
  have hTriple (i j k : I) (y : E4) : h i j y * h j k y = h i k y := by
    apply Subtype.ext
    have hh : rel i j (back i y) * rel j k (T i j (back i y)) = rel i k (back i y) :=
      parent.2.2 i j k (back i y)
    have hRead : T i j (back i y) = back j y := congrArg (back j) (hChart i y)
    rw [hRead] at hh
    change (↑(U i (back i y) * (U j (back j (chart i (back i y))))⁻¹) : Matrix2) *
        (↑(U j (back j y) * (U k (back k (chart j (back j y))))⁻¹) : Matrix2) =
      (↑(U i (back i y) * (U k (back k (chart i (back i y))))⁻¹) : Matrix2) at hh
    simp only [hChart] at hh
    change (h i j y : Matrix2) * (h j k y : Matrix2) = (h i k y : Matrix2)
    exact hh
  have hc : ActualCocycle O h := ⟨fun i x _ => hDiag i x, fun i j k x _ _ _ => hTriple i j k x⟩
  refine ⟨hc, ?_, ?_⟩
  · intro i j x
    change U i (back i (chart i x)) * (U j (back j (chart i x)))⁻¹ = _
    rw [hBack]
  · obtain ⟨P, hP, hProject, hContinuous, _, _⟩ :=
      the_actual_local_projections_give_one_same_global_projection I O Ω η h
        hΩ hCover hO hη hSupport hPos hc
    exact ⟨P, hContinuous hcont, hP, hProject⟩

end KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection
