import MatrixTransport
import SeparatedTrace

/-! Compare a twisted operator with an equal-rank untwisted operator.
Only the traceless curvature interaction survives the two-step iteration. -/
noncomputable section
namespace Knot036.Gaussian
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {S I : Type*} [Fintype S] [Fintype I]
variable (P : S → S → (Poly →ₗ[ℝ] Poly)) (Q : I → I → (Poly →ₗ[ℝ] Poly))
  (V : S × I → S × I → ℝ)

theorem trace_mt (k : ℕ) (K : KernelMatrix (S × I)) :
    tracePoly (mt k K) = transport k (tracePoly K) := by
  exact (map_sum (transport_linear k) (fun i => K i i) Finset.univ).symm

theorem mt_const (r : ℝ) : mt 2 (r • constLift V) = (2 * r) • constLift V := by
  funext i j
  simp only [mt, Pi.smul_apply, constLift, transport_smul, transport_C]
  simp only [MvPolynomial.smul_eq_C_mul,
    Nat.cast_ofNat, map_mul, map_ofNat]
  ring

theorem spinAct_smul (r : ℝ) (K : KernelMatrix (S × I)) :
    spinAct P (r • K) = r • spinAct P K := by
  funext i j
  simp only [spinAct, Pi.smul_apply, map_smul, smul_sum]

theorem colourAct_smul (r : ℝ) (K : KernelMatrix (S × I)) :
    colourAct Q (r • K) = r • colourAct Q K := by
  funext i j
  simp only [colourAct, Pi.smul_apply, map_smul, smul_sum]

theorem leftReal_smul (r : ℝ) (K : KernelMatrix (S × I)) :
    leftReal V (r • K) = r • leftReal V K := by
  funext i j
  simp only [leftReal, Pi.smul_apply, mul_smul_comm, smul_sum]

variable [DecidableEq S] [DecidableEq I]

theorem leftReal_scalar (a : ℝ) : leftReal V (scalarId a) = a • constLift V := by
  funext u v
  unfold leftReal
  rw [Fintype.sum_eq_single v]
  · simp [scalarId, constLift, MvPolynomial.smul_eq_C_mul, mul_comm]
  · intro j hj
    simp [scalarId,hj]

theorem colourAct_scalar (a : ℝ) (h : ∀ i j r, Q i j (MvPolynomial.C r) = 0) :
    colourAct Q (scalarId (I := S × I) a) = 0 := by
  funext i j
  simp [colourAct,scalarId,h]

theorem spinAct_scalar (a : ℝ) :
    spinAct P (scalarId (I := S × I) a) = spinLift (fun s t => P s t (MvPolynomial.C a)) := by
  funext u v
  obtain ⟨s,i⟩ := u
  obtain ⟨t,j⟩ := v
  simp only [spinAct]
  rw [Fintype.sum_eq_single t]
  · by_cases hij : i=j <;> simp [scalarId,spinLift,hij]
  · intro r hr
    simp [scalarId,hr]

theorem spin_solution (a : ℝ) (K : KernelMatrix (S × I))
    (hK : mt 2 K + spinAct P (scalarId a) = 0) :
    ∃ W, K = spinLift W := by
  choose W hW using fun s t => transport_surjective 2 (by decide) (-P s t (MvPolynomial.C a))
  refine ⟨W, mt_injective 2 (by decide) ?_⟩
  rw [eq_neg_of_add_eq_zero_left hK, spinAct_scalar]
  funext u v
  by_cases huv : u.2 = v.2 <;>
    simp [mt, spinLift, huv, hW, show transport 2 0 = 0 from (transport_linear 2).map_zero]

structure Separated (L L₀ : Corrections (S × I)) : Prop where
  base : ∀ K, applyRows L₀ 1 K = spinAct P K
  twisted : ∀ K, applyRows L 1 K =
    spinAct P K + colourAct Q K + (2 : ℝ) • leftReal V K
  radial : ∀ i j r, Q i j (MvPolynomial.C r) = 0
  traceless : ∀ p, ∑ i, Q i i p = 0
  colour : ∀ s t, ∑ i, V (s,i) (t,i) = 0
  spin : ∀ i j, ∑ s, V (s,i) (s,j) = 0

variable {P Q V} {L L₀ : Corrections (S × I)} {a : ℝ}
  {U U₀ : ℕ → KernelMatrix (S × I)}

theorem Separated.two (d : Separated P Q V L L₀)
    (h : matrixSolved L a U) (h₀ : matrixSolved L₀ a U₀)
    (hz : ∀ p, L 0 p = 0) (hz₀ : ∀ p, L₀ 0 p = 0) :
    U 2 = U₀ 2 - a • constLift V ∧ ∃ W, U₀ 2 = spinLift W := by
  have he := h.two hz
  have he₀ := h₀.two hz₀
  rw [d.base] at he₀
  rw [d.twisted,colourAct_scalar Q a d.radial,add_zero,leftReal_scalar,smul_smul] at he
  refine ⟨mt_injective 2 (by decide) ?_, spin_solution P a _ he₀⟩
  rw [mt_sub,mt_const,eq_neg_of_add_eq_zero_left he,eq_neg_of_add_eq_zero_left he₀]
  abel

def squareSum {J : Type*} [Fintype J] (V : J → J → ℝ) : ℝ := ∑ u, ∑ v, V u v * V v u

theorem Separated.iterate (d : Separated P Q V L L₀)
    (h : matrixSolved L a U) (h₀ : matrixSolved L₀ a U₀)
    (hz : ∀ p, L 0 p = 0) (hz₀ : ∀ p, L₀ 0 p = 0) :
    tracePoly (applyRows L 1 (U 2) - applyRows L₀ 1 (U₀ 2)) =
      -((2 * a) • (MvPolynomial.C (squareSum V) : Poly)) := by
  obtain ⟨hu,W,hw⟩ := d.two h h₀ hz hz₀
  rw [d.twisted,d.base,hu,hw,spinAct_sub,colourAct_sub,leftReal_sub,spinAct_smul,
    colourAct_smul,leftReal_smul]
  simp only [tracePoly_sub,tracePoly_add,tracePoly_smul,tracePoly_spinAct_constLift P V d.colour,
    tracePoly_colourAct_constLift Q V d.spin,tracePoly_colourAct_spinLift Q W d.traceless,
    tracePoly_leftReal_spinLift V W d.colour,tracePoly_leftReal_constLift,
    smul_zero,sub_zero,add_zero,zero_sub,smul_neg,smul_smul,squareSum]
  abel

theorem Separated.four (d : Separated P Q V L L₀)
    (h : matrixSolved L a U) (h₀ : matrixSolved L₀ a U₀)
    (hz : ∀ p, L 0 p = 0) (hz₀ : ∀ p, L₀ 0 p = 0) (hr : L 2 0 = 0) (hr₀ : L₀ 2 0 = 0) :
    transport 4 (tracePoly (U 4 - U₀ 4)) +
      tracePoly (applyRows L 3 (scalarId a) - applyRows L₀ 3 (scalarId a)) =
      (2 * a) • (MvPolynomial.C (squareSum V) : Poly) := by
  have he := congrArg tracePoly (show
      mt 4 (U 4 - U₀ 4) + (applyRows L 3 (scalarId a) - applyRows L₀ 3 (scalarId a)) =
        -(applyRows L 1 (U 2) - applyRows L₀ 1 (U₀ 2)) by
    rw [mt_sub,eq_neg_of_add_eq_zero_left (h.four hz hr),eq_neg_of_add_eq_zero_left (h₀.four hz₀ hr₀)]
    abel)
  have hn (K : KernelMatrix (S × I)) : tracePoly (-K) = -tracePoly K := by
    simp [tracePoly,sum_neg_distrib]
  rwa [tracePoly_add,trace_mt,hn,d.iterate h h₀ hz hz₀,neg_neg] at he

#print axioms Separated.two
#print axioms Separated.iterate
#print axioms Separated.four
end Knot036.Gaussian
end
