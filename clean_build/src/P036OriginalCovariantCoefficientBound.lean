import P036OriginalCoefficientSmoothing
import P053E29RawOriginalNativePhysicalCore
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion

/-! Forward compact control of the original covariant jet coefficients by
the actual ordinary E03/E12 coefficient jets. The finite differential
expansion is the original P033 inverse expansion and retains the original
reference and Levi-Civita corrections. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.P036OriginalCovariantCoefficientBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeEuclideanL2
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantInverseExpansion
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
variable (i : OriginalNativeChart S) (q : ℕ)
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) q)

/-- Exactly the finite ordinary derivative coefficient norms returned by E12. -/
def ordinaryBudget (m : ℕ) (s : OriginalCore S q R) (x : NativeE 4) : ℝ :=
  ∑ a : Fin q → Fin 4, ∑ n : Fin (m+1),
    ‖tensorCoefficientCLM 4 3 n
      (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s 0 a) x)‖

/-- The sum of the SAME E12 slot squared norms, before integration. -/
def ordinarySquareBudget (m : ℕ) (s : OriginalCore S q R) (x : NativeE 4) : ℝ :=
  ∑ a : Fin q → Fin 4, ∑ n : Fin (m+1),
    ‖tensorCoefficientCLM 4 3 n
      (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s 0 a) x)‖ ^ 2

theorem ordinarySquareBudget_nonneg (m : ℕ) (s : OriginalCore S q R) (x : NativeE 4) :
    0 ≤ ordinarySquareBudget S hS i q R m s x := by
  exact Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun n hn => sq_nonneg _))

/-- Elementary finite Cauchy bound with a produced constant; no analytic
estimate or approximation premise is introduced. -/
theorem finite_square_bound {ι : Type*} (t : Finset ι) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ f : ι → ℝ, (∑ l ∈ t, f l)^2 ≤ B * ∑ l ∈ t, (f l)^2 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨1,le_rfl,?_⟩
    intro f
    simp
  | @insert a t ha ih =>
    obtain ⟨B,hB,hbound⟩ := ih
    refine ⟨2*B,by linarith,?_⟩
    intro f
    simp only [Finset.sum_insert ha]
    have hs := hbound f
    have haB : (f a)^2 ≤ B * (f a)^2 := by
      exact le_mul_of_one_le_left (sq_nonneg _) hB
    calc
      (f a + ∑ l ∈ t, f l)^2 ≤ 2*(f a)^2 + 2*(∑ l ∈ t, f l)^2 := by
        nlinarith [sq_nonneg (f a - ∑ l ∈ t, f l)]
      _ ≤ 2*(B*(f a)^2) + 2*(B*∑ l ∈ t, (f l)^2) := by
        nlinarith
      _ = (2*B)*((f a)^2 + ∑ l ∈ t, (f l)^2) := by ring

theorem ordinaryBudget_sq_le (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (s : OriginalCore S q R) (x : NativeE 4),
      (ordinaryBudget S hS i q R m s x)^2 ≤
        B * ordinarySquareBudget S hS i q R m s x := by
  classical
  obtain ⟨B,hB,hbound⟩ :=
    finite_square_bound (Finset.univ : Finset ((Fin q → Fin 4) × Fin (m+1)))
  refine ⟨B,hB,?_⟩
  intro s x
  have h := hbound (fun l => ‖tensorCoefficientCLM 4 3 l.2
    (iteratedFDeriv ℝ l.2
      (originalOrderedCovariantBasisCoefficient S hS i q R s 0 l.1) x)‖)
  simpa only [ordinaryBudget, ordinarySquareBudget, Fintype.sum_prod_type] using h

theorem ordinaryBudget_nonneg (m : ℕ) (s : OriginalCore S q R) (x : NativeE 4) :
    0 ≤ ordinaryBudget S hS i q R m s x := by
  apply Finset.sum_nonneg
  intro a ha
  exact Finset.sum_nonneg (fun n hn => norm_nonneg _)

theorem ordinarySlot_le_budget (m : ℕ) (s : OriginalCore S q R) (x : NativeE 4)
    (a : Fin q → Fin 4) (n : ℕ) (hn : n ≤ m) :
    ‖tensorCoefficientCLM 4 3 n
      (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s 0 a) x)‖ ≤
        ordinaryBudget S hS i q R m s x := by
  let z : Fin (m+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have h1 := Finset.single_le_sum
    (fun t (_ : t ∈ (Finset.univ : Finset (Fin (m+1)))) =>
      norm_nonneg (tensorCoefficientCLM 4 3 t
        (iteratedFDeriv ℝ t (originalOrderedCovariantBasisCoefficient S hS i q R s 0 a) x)))
    (Finset.mem_univ z)
  have h2 : (∑ t : Fin (m+1), ‖tensorCoefficientCLM 4 3 t
      (iteratedFDeriv ℝ t (originalOrderedCovariantBasisCoefficient S hS i q R s 0 a) x)‖) ≤
      ordinaryBudget S hS i q R m s x := by
    unfold ordinaryBudget
    exact Finset.single_le_sum
      (f := fun b : Fin q → Fin 4 => ∑ t : Fin (m+1), ‖tensorCoefficientCLM 4 3 t
        (iteratedFDeriv ℝ t (originalOrderedCovariantBasisCoefficient S hS i q R s 0 b) x)‖)
      (fun b hb => Finset.sum_nonneg (fun t ht => norm_nonneg _)) (Finset.mem_univ a)
  exact h1.trans h2

/-- Evaluation of a full classical derivative after the original exact
finite coefficient decoder. This allows arbitrary original derivative words. -/
def evaluationDecoder (n : ℕ) (a : Fin n → Fin 4) :
    TensorCoefficientHilbert 4 3 n →L[ℝ] NativeE 3 :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => NativeE 4) (NativeE 3)
    (reverseBasisTuple 4 n a)).comp (tensorReconstructionCLM 4 3 n)

theorem evaluationDecoder_tensor (n : ℕ) (a : Fin n → Fin 4)
    (T : NativeOrdered 4 n (NativeE 3)) :
    evaluationDecoder n a (tensorCoefficientCLM 4 3 n T) =
      T (reverseBasisTuple 4 n a) := by
  rw [evaluationDecoder, ContinuousLinearMap.comp_apply, tensorReconstruction_coefficients]
  rfl

theorem ordinaryEvaluation_le_budget (m : ℕ) (s : OriginalCore S q R) (x : NativeE 4)
    (a : Fin q → Fin 4) (n : ℕ) (hn : n ≤ m) (b : Fin n → Fin 4) :
    ‖iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s 0 a) x
        (reverseBasisTuple 4 n b)‖ ≤
      ‖evaluationDecoder n b‖ * ordinaryBudget S hS i q R m s x := by
  rw [← evaluationDecoder_tensor]
  exact (evaluationDecoder n b).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_left (ordinarySlot_le_budget S hS i q R m s x a n hn)
      (norm_nonneg _))

/-- One constant bounds a finite original differential expansion on the
chosen compact set, uniformly over every actual compact native core. -/
theorem inverseList_bound (m : ℕ) (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i)
    (ts : List (OriginalOrderedCovariantInverseTerm q))
    (hts : ∀ t ∈ ts, t.order ≤ m ∧
      ContDiffOn ℝ ∞ t.coefficient ((originalNativeAtlas S).domain i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : OriginalCore S q R) x, x ∈ Q →
      ‖(ts.map (fun t => t.coefficient x
        (iteratedFDeriv ℝ t.order
          (originalOrderedCovariantBasisCoefficient S hS i q R s 0 t.slots) x
          (reverseBasisTuple 4 t.order t.derivativeSlots)))).sum‖ ≤
        C * ordinaryBudget S hS i q R m s x := by
  induction ts with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro s x hx
    simp only [List.map_nil, List.sum_nil, norm_zero, zero_mul, le_refl]
  | cons t ts ih =>
    have ht := hts t (List.mem_cons_self)
    obtain ⟨C,hC,hb⟩ := ih (fun u hu => hts u (List.mem_cons_of_mem t hu))
    obtain ⟨D,hD⟩ := hQ.exists_bound_of_continuousOn (ht.2.continuousOn.mono hQU)
    let E := ‖evaluationDecoder t.order t.derivativeSlots‖
    refine ⟨max D 0 * E + C, add_nonneg
      (mul_nonneg (le_max_right _ _) (norm_nonneg _)) hC, ?_⟩
    intro s x hx
    have he := ordinaryEvaluation_le_budget S hS i q R m s x t.slots
      t.order ht.1 t.derivativeSlots
    have hterm :
        ‖t.coefficient x
          (iteratedFDeriv ℝ t.order
            (originalOrderedCovariantBasisCoefficient S hS i q R s 0 t.slots) x
              (reverseBasisTuple 4 t.order t.derivativeSlots))‖ ≤
        max D 0 * E * ordinaryBudget S hS i q R m s x := by
      calc
        _ ≤ ‖t.coefficient x‖ *
          ‖iteratedFDeriv ℝ t.order
            (originalOrderedCovariantBasisCoefficient S hS i q R s 0 t.slots) x
              (reverseBasisTuple 4 t.order t.derivativeSlots)‖ := (t.coefficient x).le_opNorm _
        _ ≤ max D 0 * (E * ordinaryBudget S hS i q R m s x) :=
          mul_le_mul ((hD x hx).trans (le_max_left _ _)) he (norm_nonneg _) (le_max_right _ _)
        _ = _ := by ring
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans ((add_le_add hterm (hb s x hx)).trans_eq (by ring))

/-- Required forward direction: every original covariant basis coefficient
is controlled by the actual finite ordinary-jet budget, with a produced
compact-set constant and no new bound premise. -/
theorem covariantBasis_le_ordinaryBudget (m : ℕ) (Q : Set (NativeE 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ (originalNativeAtlas S).domain i)
    (n : ℕ) (hn : n ≤ m) (a : Fin (q+n) → Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : OriginalCore S q R) x, x ∈ Q →
      ‖originalOrderedCovariantBasisCoefficient S hS i q R s n a x‖ ≤
        C * ordinaryBudget S hS i q R m s x := by
  obtain ⟨ts,hts,hexp⟩ :=
    originalOrderedCovariantBasisCoefficient_inverseOrdinaryExpansion S hS i q R n a
  obtain ⟨C,hC,hb⟩ := inverseList_bound S hS i q R m Q hQ hQU ts
    (fun t ht => ⟨(hts t ht).1.trans hn,(hts t ht).2⟩)
  refine ⟨C+1,by linarith,?_⟩
  intro s x hx
  rw [hexp s x (hQU hx)]
  exact (hb s x hx).trans
    (mul_le_mul_of_nonneg_right (by linarith) (ordinaryBudget_nonneg S hS i q R m s x))

#print axioms ordinaryEvaluation_le_budget
#print axioms inverseList_bound
#print axioms covariantBasis_le_ordinaryBudget
end KnotHolonomy.P036OriginalCovariantCoefficientBound

