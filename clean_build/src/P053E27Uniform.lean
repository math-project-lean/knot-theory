import P053E27Family
import P046SymbolTranslation

/-! A common fixed-profile budget for the unchanged E27 representatives.
Chosen bounds inside individual finite-symbol objects are never assumed
uniform. Their actual values identify them with translated profile objects,
whose carrier volume and finite-jet bounds are proved unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.Cutoffs P038.SignedFourier P038.WeakFirstOrderCommutator
open P038.FourierCompletedMatrix P038.NegativeMatrixMultiplier P038.MatrixUniformBounds
open P046 P046.SymbolOperator P046.SymbolTranslation

namespace P053.E27Uniform

/-- Same-symbol rebudgeting keeps the original E24 operator itself. -/
theorem translated_opposite_norm {d r t : ℕ} {s : ℤ}
    (a profile : FiniteSymbol d r t s) (shift : NativeE d)
    (hvalue : a.value = (finiteTranslated profile shift).value) :
    ‖a.oppositeOperator‖ ≤ profile.opposite.normBound := by
  apply (P053.E27.oppositeOperator_norm_of_same_value a (finiteTranslated profile shift) hvalue).trans_eq
  change (finiteTranslated profile.opposite shift).normBound = profile.opposite.normBound
  exact finiteTranslated_normBound profile.opposite shift

/-- The original signed compact multiplier is independent of a choice of
carrier and derivative majorant, because every original test value agrees. -/
theorem matrixMultiplier_eq {d r t : ℕ} (L P : CompactMatrix d r t)
    (hv : L.value = P.value) (s : ℤ) :
    P053.E26.matrixMultiplier L s = P053.E26.matrixMultiplier P s := by
  ext u : 1
  apply P046.SignedTests.distribution_injective
  ext g : 1
  rw [P053.E26.matrixMultiplier_distribution,P053.E26.matrixMultiplier_distribution]
  congr 1
  apply SchwartzMap.ext
  intro z
  change ContinuousLinearMap.adjoint (L.value z) (g z) =
    ContinuousLinearMap.adjoint (P.value z) (g z)
  rw [hv]

/-- All translates use the finite jet budget of one original compact matrix,
including the literal negative-space transpose. -/
theorem matrix_translated_bound {d r t : ℕ} (L P : CompactMatrix d r t)
    (shift : NativeE d) (hv : L.value = fun z => P.value (z-shift))
    (s : ℤ) (u : Chart d r s) :
    ‖P053.E26.matrixMultiplier L s u‖ ≤ P053.E26.matrixBudget P s * ‖u‖ := by
  cases s with
  | ofNat m =>
    have hs : tsupport (fun z => P.value (z-shift)) ⊆ L.carrier := by rw [← hv]; exact L.support
    have hnorm := translated_completedCompactMatrix_norm P.value
      (P.smooth.of_le (show (m : ℕ∞) ≤ ∞ by simp)) P.carrier P.compact P.support
      shift L.carrier L.compact hs
    have hmap : P053.E26.matrixMultiplier L (m : ℤ) =
        completedCompactMatrix (fun z => P.value (z-shift))
          ((P.smooth.of_le (show (m : ℕ∞) ≤ ∞ by simp)).comp
            (contDiff_id.sub contDiff_const)) L.carrier L.compact hs := by
      change completedCompactMatrix L.value
        (L.smooth.of_le (show (m : ℕ∞) ≤ ∞ by simp)) L.carrier L.compact L.support = _
      congr 1 <;> exact hv
    have hop : ‖P053.E26.matrixMultiplier L (m : ℤ)‖ ≤ P053.E26.matrixBudget P (m : ℤ) := by
      rw [hmap]
      exact hnorm
    exact (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg u))
  | negSucc m =>
    have hvAdj : adjointField L.value = fun z => adjointField P.value (z-shift) := by
      funext z; change ContinuousLinearMap.adjoint (L.value z) = _; rw [hv]; rfl
    have hs : tsupport (fun z => adjointField P.value (z-shift)) ⊆ L.carrier := by
      rw [← hvAdj]
      exact adjointField_support L.value L.carrier L.compact.isClosed L.support
    have hnorm := translated_completedCompactMatrix_norm (adjointField P.value)
      (adjointField_smooth P.value (P.smooth.of_le (show ((m+1 : ℕ) : ℕ∞) ≤ ∞ by simp)))
      P.carrier P.compact (adjointField_support P.value P.carrier P.compact.isClosed P.support)
      shift L.carrier L.compact hs
    change ‖pullback (completedCompactMatrix (adjointField L.value) _ L.carrier L.compact _) u‖ ≤ _
    apply (pullback_norm _ u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
    have he : completedCompactMatrix (adjointField L.value)
        (adjointField_smooth L.value (L.smooth.of_le (show ((m+1 : ℕ) : ℕ∞) ≤ ∞ by simp)))
        L.carrier L.compact (adjointField_support L.value L.carrier L.compact.isClosed L.support) =
      completedCompactMatrix (fun z => adjointField P.value (z-shift))
        ((adjointField_smooth P.value (P.smooth.of_le (show ((m+1 : ℕ) : ℕ∞) ≤ ∞ by simp))).comp
          (contDiff_id.sub contDiff_const)) L.carrier L.compact hs := by
      congr 1 <;> exact hvAdj
    rw [he]
    exact hnorm

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r : ℕ}
  (c : NestedCutoffs A i K)
  (C : Fin A.dimension → A.Model → Composition.RealMat r)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
  (hInv : ∀ x ∈ A.domain i, ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients C) x ξ).det)
  (Z : A.Model → Composition.RealMat r)
  (hZ : ContDiffOn ℝ ∞ Z (A.domain i))

/-- This finite expression depends only on common profile constants. -/
def commonConstant (s : ℤ) (q b : FiniteSymbol A.dimension r r s)
    (innerBound middleBound commutatorBound : ℝ) : ℝ :=
  max 0 (max
    (P053.E27.transposeConstant q * innerBound)
    (P053.E27.transposeConstant q * commutatorBound +
      (P053.E27.transposeConstant b + P053.E25.gainConstant 1 s * middleBound) * innerBound))

theorem commonConstant_nonneg (s : ℤ) (q b : FiniteSymbol A.dimension r r s)
    (innerBound middleBound commutatorBound : ℝ) :
    0 ≤ commonConstant (A := A) s q b innerBound middleBound commutatorBound := le_max_left _ _

/-- Rebound the same existing E27 value from finite q/b and multiplier
profile bounds. In particular no bound on the arbitrarily selected stored
per-chart localConstant is used. -/
theorem localizedValue_common_bound (s : ℤ)
    (q b : FiniteSymbol A.dimension r r s) (shift : A.Model)
    (hq : (CutoffWeak.qObject c C hC hInv s).value = (finiteTranslated q shift).value)
    (hb : (CutoffWeak.bObject c C hC hInv Z hZ s).value = (finiteTranslated b shift).value)
    (a e m : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hm : 0 ≤ m)
    (hinner : ∀ v : Chart A.dimension r s, ‖c.inner.signedMultiplier r s v‖ ≤ a*‖v‖)
    (hmiddle : ∀ v : Chart A.dimension r s, ‖c.middle.signedMultiplier r s v‖ ≤ e*‖v‖)
    (hcomm : ∀ v : Chart A.dimension r s,
      ‖P053.E26.commutatorValue (P053.E27.compactLeading c C hC) c.inner s v‖ ≤ m*‖v‖)
    (u Pu : Chart A.dimension r s) :
    ‖P053.E27.localizedValue c C hC hInv Z hZ s u Pu‖ ≤
      commonConstant (A := A) s q b a e m * (‖Pu‖+‖u‖) := by
  let Q := P053.E27.transposeConstant q
  let B := P053.E27.transposeConstant b
  let L := P053.E25.gainConstant 1 s
  have hQ : 0 ≤ Q := P053.E27.transposeConstant_nonneg q
  have hB : 0 ≤ B := P053.E27.transposeConstant_nonneg b
  have hL : 0 ≤ L := P053.E25.gainConstant_nonneg 1 s
  have hconsume (f w : Chart A.dimension r s) :
      ‖(P053.E27.incoming c C hC hInv Z hZ s).consume f w‖ ≤ Q*‖f‖+B*‖w‖ := by
    apply (P053.E27.consume_bound c C hC hInv Z hZ s f w).trans
    dsimp [Q,B,P053.E27.transposeConstant]
    have h1 := inverseBound_nonneg (s+1)
    have h2 := forwardBound_nonneg (-s)
    have h3 := inverseBound_nonneg (-s-1)
    have h4 := forwardBound_nonneg s
    gcongr
    · exact translated_opposite_norm _ q shift hq
    · exact translated_opposite_norm _ b shift hb
  have hrhs : ‖P053.E27.localizedRHS c C hC s u Pu‖ ≤ a*‖Pu‖+m*‖u‖ :=
    (norm_add_le _ _).trans (add_le_add (hinner Pu) (hcomm u))
  have hlow := (P053.E25.value_bound A.dimension r 1 zero_lt_one s
    (c.middle.signedMultiplier r s (c.inner.signedMultiplier r s u))).trans
      (mul_le_mul_of_nonneg_left (hmiddle _) hL)
  have hv : ‖P053.E27.localizedValue c C hC hInv Z hZ s u Pu‖ ≤
      Q*(a*‖Pu‖+m*‖u‖)+(B+L*e)*(a*‖u‖) := by
    apply (norm_add_le _ _).trans
    have hsum := add_le_add (hconsume (P053.E27.localizedRHS c C hC s u Pu)
      (c.inner.signedMultiplier r s u)) hlow
    apply hsum.trans
    calc
      _ = Q*‖P053.E27.localizedRHS c C hC s u Pu‖+
          (B+L*e)*‖c.inner.signedMultiplier r s u‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrhs hQ)
        (mul_le_mul_of_nonneg_left (hinner u) (add_nonneg hB (mul_nonneg hL he)))
  have hleft : Q*a ≤ commonConstant (A := A) s q b a e m :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hright : Q*m+(B+L*e)*a ≤ commonConstant (A := A) s q b a e m :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact hv.trans (by
    calc
      _ = (Q*a)*‖Pu‖+(Q*m+(B+L*e)*a)*‖u‖ := by ring
      _ ≤ commonConstant (A := A) s q b a e m * ‖Pu‖+
          commonConstant (A := A) s q b a e m * ‖u‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hleft (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hright (norm_nonneg _))
      _ = _ := by ring)

end P053.E27Uniform
