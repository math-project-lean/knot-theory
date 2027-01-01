import P036OriginalCovariantCoefficientBound
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02CompactMetricUnitBound

/-! A produced compact pointwise bound of the SAME original finite
covariant metric energy by the actual finite ordinary E12 jet budget.
Both reference and tangent corrections come from the original inverse
expansion; the native metric frame is the original GG37 frame. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function
open scoped ContDiff Topology
namespace KnotHolonomy.P036OriginalMetricJetBudget
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePhysicalWeakAction
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalCovariantCoefficientBound
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

def nativeReconstructor (p : ℕ) :
    ((Fin p → Fin 4) → ASDAdjoint.AdjointModel) →L[ℝ]
      NativeOrdered 4 p ASDAdjoint.AdjointModel :=
  (orderedCoefficientReconstructionLinear 4 p ASDAdjoint.AdjointModel).toContinuousLinearMap

theorem nativeReconstructor_reconstruct (p : ℕ) (T : NativeOrdered 4 p ASDAdjoint.AdjointModel) :
    nativeReconstructor p (fun a => T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))) = T :=
  actualModelTensorFromCoefficients_reconstruct T

theorem norm_le_basis_bound (p : ℕ) (T : NativeOrdered 4 p ASDAdjoint.AdjointModel)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ a : Fin p → Fin 4, ‖T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))‖ ≤ B) :
    ‖T‖ ≤ ‖nativeReconstructor p‖ * B := by
  have hp : ‖(fun a : Fin p → Fin 4 => T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)))‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).mpr h
  calc
    ‖T‖ = ‖nativeReconstructor p
      (fun a => T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)))‖ :=
      congrArg norm (nativeReconstructor_reconstruct p T).symm
    _ ≤ ‖nativeReconstructor p‖ *
      ‖(fun a : Fin p → Fin 4 => T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)))‖ :=
      (nativeReconstructor p).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (norm_nonneg (nativeReconstructor p))

variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable (i : OriginalNativeChart S) (q : ℕ)
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) q)

/-- Uniform operator-norm control of an actual covariant tensor jet on Q. -/
theorem covariantTensor_le_budget (m : ℕ) (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i) (n : ℕ) (hn : n ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : OriginalCore S q R) x, x ∈ Q →
      ‖orderedCovariantTensorJet (originalNativeConnection S hS) s n i x‖ ≤
        C * ordinaryBudget S hS i q R m s x := by
  classical
  letI := S.completion.ambientT2
  choose C hC hcb using
    (fun a : Fin (q+n) → Fin 4 =>
      covariantBasis_le_ordinaryBudget S hS i q R m Q hQ hQU n hn a)
  let D := ∑ a : Fin (q+n) → Fin 4, C a
  have hD : 0 ≤ D := Finset.sum_nonneg (fun a ha => (hC a).le)
  refine ⟨‖nativeReconstructor (q+n)‖ * D,
    mul_nonneg (norm_nonneg (nativeReconstructor (q+n))) hD, ?_⟩
  intro s x hx
  have hb := ordinaryBudget_nonneg S hS i q R m s x
  have hc (a : Fin (q+n) → Fin 4) : C a ≤ D :=
    Finset.single_le_sum (fun b hb => (hC b).le) (Finset.mem_univ a)
  have hcoeff (a : Fin (q+n) → Fin 4) :
      ‖orderedCovariantTensorJet (originalNativeConnection S hS) s n i x
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))‖ ≤
        D * ordinaryBudget S hS i q R m s x := by
    have ha := (hcb a s x hx).trans (mul_le_mul_of_nonneg_right (hc a) hb)
    change ‖Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i
      (orderedCovariantTensorJet (originalNativeConnection S hS) s n i x
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)))‖ ≤ _ at ha
    simpa only [LinearIsometryEquiv.norm_map] using ha
  exact (norm_le_basis_bound (q+n) _ _
    (mul_nonneg hD hb) hcoeff).trans_eq (by ring)

/-- Each metric-jet summand is controlled by a generated compact constant.
No norm or metric equivalence is supplied as a hypothesis. -/
theorem covariantPairing_le_budget_sq (m : ℕ) (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i) (n : ℕ) (hn : n ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : OriginalCore S q R) x, x ∈ Q →
      nativeOrderedPairing (originalNativeMetric S hS) i x
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n i x)
        (orderedCovariantTensorJet (originalNativeConnection S hS) s n i x) ≤
          C * (ordinaryBudget S hS i q R m s x)^2 := by
  classical
  letI := S.completion.ambientT2
  obtain ⟨D,hD,hT⟩ := covariantTensor_le_budget S hS i q R m Q hQ hQU n hn
  obtain ⟨E,hE,hframe⟩ := compact_metric_unit_bound (originalNativeMetric S hS) i Q hQ hQU
  let F := D * E^(q+n)
  refine ⟨(Fintype.card (Fin (q+n) → Fin 4) : ℝ) * F^2,
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
  intro s x hx
  let T := orderedCovariantTensorJet (originalNativeConnection S hS) s n i x
  let e := Geometry.GG37.nativeMetricFrame (originalNativeAtlas S) (originalNativeMetric S hS) i x
  have he (a : Fin 4) : ‖e a‖ ≤ E := by
    apply hframe x hx (e a)
    simpa using Geometry.GG37.nativeMetricFrame_orthonormal
      (originalNativeAtlas S) (originalNativeMetric S hS) i x (hQU hx) a a
  have hp (a : Fin (q+n) → Fin 4) : (∏ j, ‖e (a j)‖) ≤ E^(q+n) := by
    calc
      _ ≤ ∏ _j : Fin (q+n), E :=
        Finset.prod_le_prod₀ (fun j hj => norm_nonneg (e (a j))) (fun j hj => he (a j))
      _ = _ := by simp
  have hb := ordinaryBudget_nonneg S hS i q R m s x
  have hF : 0 ≤ F := mul_nonneg hD (pow_nonneg hE.le _)
  have hv (a : Fin (q+n) → Fin 4) :
      ‖T (fun j => e (a j))‖ ≤ F * ordinaryBudget S hS i q R m s x := by
    calc
      _ ≤ ‖T‖ * ∏ j, ‖e (a j)‖ := T.le_opNorm _
      _ ≤ (D * ordinaryBudget S hS i q R m s x) * E^(q+n) :=
        mul_le_mul (hT s x hx) (hp a) (Finset.prod_nonneg (fun j hj => norm_nonneg _))
          (mul_nonneg hD hb)
      _ = _ := by dsimp [F]; ring
  rw [← nativeOrderedPairing_eq_frame (originalNativeMetric S hS) i x (hQU hx)]
  change (∑ a : Fin (q+n) → Fin 4, inner ℝ (T (fun j => e (a j))) (T (fun j => e (a j)))) ≤ _
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∑ _a : Fin (q+n) → Fin 4, F^2 * (ordinaryBudget S hS i q R m s x)^2 := by
      apply Finset.sum_le_sum
      intro a ha
      have h := hv a
      have h0 := norm_nonneg (T (fun j => e (a j)))
      nlinarith [mul_nonneg hF hb]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The entire original finite reference-covariant metric jet energy,
with every order up to m and unchanged normalization, has one compact bound. -/
theorem finiteJetPairing_le_budget_sq (m : ℕ) (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : OriginalCore S q R) x, x ∈ Q →
      nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS) s s m i x ≤
        C * (ordinaryBudget S hS i q R m s x)^2 := by
  classical
  letI := S.completion.ambientT2
  choose C hC hc using (fun n : Fin (m+1) =>
    covariantPairing_le_budget_sq S hS i q R m Q hQ hQU n (Nat.le_of_lt_succ n.isLt))
  let D := ∑ n : Fin (m+1), C n
  have hD : 0 ≤ D := Finset.sum_nonneg (fun n hn => hC n)
  refine ⟨D+1,by linarith,?_⟩
  intro s x hx
  unfold nativeJetPairing
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ n : Fin (m+1), C n * (ordinaryBudget S hS i q R m s x)^2 :=
      Finset.sum_le_sum (fun n hn => hc n s x hx)
    _ = D * (ordinaryBudget S hS i q R m s x)^2 := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Integrable form of the produced estimate: the original finite
covariant metric energy is bounded by a fixed constant times the sum
of the SAME E12 coefficient squared norms. -/
theorem finiteJetPairing_le_squareBudget (m : ℕ) (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : OriginalCore S q R) x, x ∈ Q →
      nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS) s s m i x ≤
        C * ordinarySquareBudget S hS i q R m s x := by
  obtain ⟨C,hC,hcov⟩ := finiteJetPairing_le_budget_sq S hS i q R m Q hQ hQU
  obtain ⟨B,hB,hb⟩ := ordinaryBudget_sq_le S hS i q R m
  refine ⟨C*B,mul_pos hC (lt_of_lt_of_le zero_lt_one hB),?_⟩
  intro s x hx
  exact (hcov s x hx).trans
    ((mul_le_mul_of_nonneg_left (hb s x) hC.le).trans_eq (by ring))

#print axioms covariantTensor_le_budget
#print axioms covariantPairing_le_budget_sq
#print axioms finiteJetPairing_le_budget_sq
#print axioms finiteJetPairing_le_squareBudget
end KnotHolonomy.P036OriginalMetricJetBudget

