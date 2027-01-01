import P053TestComposition
import P053RealFourierTests
import P053E26Coefficient
import P046IncomingE27
import P046TransposeFiniteSymbol
import P046FiniteBudget

/-! E27 and absorbed L06. The original weak equation supplies the computed
E26 right-hand side. The same E23/E24 q and b then yield a higher-order
representative whose distribution is proved equal to the original χ₀u.
Every bound is written with the actual finite-symbol and cutoff budgets. -/


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open MeasureTheory Set Function Filter FourierTransform
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs P038.SignedFourier
open P046 P046.LocalTranspose P046.SymbolOperator

namespace P053.E27
open TestComposition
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

/-- This record is filled by the actual verified same-symbol E23 equation;
its q/b are exactly the operators transposed by E24. -/
def incoming (s : ℤ) : E27Input.Incoming A.dimension r s where
  q := CutoffWeak.qObject c C hC hInv s
  b := CutoffWeak.bObject c C hC hInv Z hZ s
  main := (CutoffHighpass.ofNativeCutoff c.middle).operator r s
  testTranspose := CutoffWeak.actualTestTranspose c C hC Z hZ
  composition := CutoffWeak.weak_signed_composition c C hC hInv Z hZ s

/-- A genuine original weak graph, evaluated on the unchanged real tests. -/
def WeakGraph (s : ℤ) (f w : Chart A.dimension r s) : Prop :=
  ∀ g : Test A.dimension r,
    SignedTests.distribution A.dimension r s f g =
      SignedTests.distribution A.dimension r s w
        (strong (CutoffWeak.outerLeading c C hC) (CutoffWeak.outerZero c Z hZ) g)

/-- Applying the original weak graph to the proved Schwartz q-test closes
the distributional E23/E24 composition. No H^(s+1) regularity of w is an input. -/
theorem consume_distribution (s : ℤ) (f w : Chart A.dimension r s)
    (hgraph : WeakGraph c C hC Z hZ s f w) (g : Test A.dimension r) :
    SignedTests.distribution A.dimension r (s+1)
      ((incoming c C hC hInv Z hZ s).consume f w) g =
        SignedTests.distribution A.dimension r s w (mainTest c g) := by
  rw [(incoming c C hC hInv Z hZ s).consume_E24]
  change Transpose.realPair A.dimension r s (-s) f
      ((CutoffWeak.qObject c C hC hInv s).oppositeOperator
        (SignedTests.insertion A.dimension r (-s-1) g)) -
    Transpose.realPair A.dimension r s (-s) w
      ((CutoffWeak.bObject c C hC hInv Z hZ s).oppositeOperator
        (SignedTests.insertion A.dimension r (-s-1) g)) = _
  rw [opposite_q_test,opposite_b_test,pair_insertion,pair_insertion,
    hgraph (QSmooth.qTest c C hC hInv g)]
  simp only [bTest,map_sub]
  ring

theorem consume_bound (s : ℤ) (f w : Chart A.dimension r s) :
    ‖(incoming c C hC hInv Z hZ s).consume f w‖ ≤
      (inverseBound (s+1) * forwardBound (-s) *
        ‖(CutoffWeak.qObject c C hC hInv s).oppositeOperator‖ *
        inverseBound (-s-1) * forwardBound s) * ‖f‖ +
      (inverseBound (s+1) * forwardBound (-s) *
        ‖(CutoffWeak.bObject c C hC hInv Z hZ s).oppositeOperator‖ *
        inverseBound (-s-1) * forwardBound s) * ‖w‖ :=
  (incoming c C hC hInv Z hZ s).consume_bound f w

end P053.E27


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxErrors 1
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs P038.SignedFourier
open P046 P046.SymbolOperator

namespace P053.E27

theorem oppositeOperator_bound {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s)
    (u : Chart d r (-s-1)) :
    ‖a.oppositeOperator u‖ ≤ a.opposite.normBound * ‖u‖ := by
  have h := a.opposite.operator_bound u
  change ‖(coordinates d t ((-s-1)+1)).symm
    (a.opposite.spectrumOperator (coordinates d r (-s-1) u))‖ ≤ _ at h
  have hi : (-s-1)+1 = -s := by omega
  have hn := congrArg (fun z : ℤ => ‖(coordinates d t z).symm
    (a.opposite.spectrumOperator (coordinates d r (-s-1) u))‖) hi
  rw [hn] at h
  exact h

theorem oppositeOperator_norm {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s) :
    ‖a.oppositeOperator‖ ≤ a.opposite.normBound :=
  a.oppositeOperator.opNorm_le_bound a.opposite.normBound_nonneg (oppositeOperator_bound a)

/-- Replacing only a proved finite bound leaves the actual bounded operator
unchanged. The original distribution on the dense real tests fixes it. -/
theorem operator_eq_of_value {d r t : ℕ} {s : ℤ} (a b : FiniteSymbol d r t s)
    (hab : a.value = b.value) : a.operator = b.operator := by
  apply b.operator_unique a.operator
  intro f g
  rw [a.operator_distribution_original,hab]

theorem oppositeOperator_eq_of_value {d r t : ℕ} {s : ℤ}
    (a b : FiniteSymbol d r t s) (hab : a.value = b.value) :
    a.oppositeOperator = b.oppositeOperator := by
  have h := operator_eq_of_value a.opposite b.opposite hab
  have hs : a.opposite.spectrumOperator = b.opposite.spectrumOperator := by
    ext v : 1
    have he := congrArg (fun T : Chart d r (-s-1) →L[ℝ] Chart d t ((-s-1)+1) =>
      coordinates d t ((-s-1)+1) (T ((coordinates d r (-s-1)).symm v))) h
    simpa only [FiniteSymbol.operator,ofCoordinates,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using he
  unfold FiniteSymbol.oppositeOperator
  rw [hs]

/-- A common finite-jet majorant may bound the unchanged original operator,
without assuming the independently chosen per-chart constants are uniform. -/
theorem oppositeOperator_norm_of_same_value {d r t : ℕ} {s : ℤ}
    (a b : FiniteSymbol d r t s) (hab : a.value = b.value) :
    ‖a.oppositeOperator‖ ≤ b.opposite.normBound := by
  rw [oppositeOperator_eq_of_value a b hab]
  exact oppositeOperator_norm b

/-- Expanded E22/E24 bound: the integral is of the finite-jet kernel
majorant in the fixed parent, rather than an unspecified operator norm. -/
def transposeConstant {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s) : ℝ :=
  inverseBound (s+1) * forwardBound (-s) * a.opposite.normBound *
    inverseBound (-s-1) * forwardBound s

theorem transposeConstant_nonneg {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s) :
    0 ≤ transposeConstant a := by
  unfold transposeConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (inverseBound_nonneg _) (forwardBound_nonneg _))
    a.opposite.normBound_nonneg) (inverseBound_nonneg _)) (forwardBound_nonneg _)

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

theorem mainTest_eq (f : SignedTests.Test A.dimension r) :
    TestComposition.mainTest c f = c.middle.cutoffTest r (RealFourierTests.highTest f) := by
  ext x : 1
  rw [TestComposition.mainTest_apply]
  change coefficientRealPart r ((c.middle.value x : ℂ) •
    I07FourierCore.Op (fun (_ : A.Model) ξ =>
      (CutoffGeometry.highFrequency A.dimension ξ : ℂ) • (1 : Composition.Mat r))
        (complexifySchwartz A.dimension r f) x) = _
  rw [RealFourierTests.original_highpass]
  ext j
  change ((c.middle.value x : ℂ) * (RealFourierTests.highTest f x j : ℂ)).re =
    c.middle.value x * RealFourierTests.highTest f x j
  simp

/-- The constructed gain representative, including the literal missing
low-frequency part of the same middle-localized original distribution. -/
def value (s : ℤ) (f w : Chart A.dimension r s) : Chart A.dimension r (s+1) :=
  (incoming c C hC hInv Z hZ s).consume f w +
    E25.value A.dimension r 1 zero_lt_one s (c.middle.signedMultiplier r s w)

theorem value_distribution (s : ℤ) (f w : Chart A.dimension r s)
    (hgraph : WeakGraph c C hC Z hZ s f w) (g : SignedTests.Test A.dimension r) :
    SignedTests.distribution A.dimension r (s+1) (value c C hC hInv Z hZ s f w) g =
      SignedTests.distribution A.dimension r s (c.middle.signedMultiplier r s w) g := by
  rw [value,E26.distribution_add,consume_distribution c C hC hInv Z hZ s f w hgraph,
    mainTest_eq,← E26.cutoff_distribution,RealFourierTests.low_value_distribution,
    ← map_add,RealFourierTests.highTest_add_lowTest]

def forcingConstant (s : ℤ) : ℝ := transposeConstant (CutoffWeak.qObject c C hC hInv s)

def remainderConstant (s : ℤ) : ℝ :=
  transposeConstant (CutoffWeak.bObject c C hC hInv Z hZ s) +
    E25.gainConstant 1 s * c.middle.signedBudget r s

theorem consume_bound_finite (s : ℤ) (f w : Chart A.dimension r s) :
    ‖(incoming c C hC hInv Z hZ s).consume f w‖ ≤
      forcingConstant c C hC hInv s * ‖f‖ +
        transposeConstant (CutoffWeak.bObject c C hC hInv Z hZ s) * ‖w‖ := by
  apply (consume_bound c C hC hInv Z hZ s f w).trans
  have h1 := inverseBound_nonneg (s+1)
  have h2 := forwardBound_nonneg (-s)
  have h3 := inverseBound_nonneg (-s-1)
  have h4 := forwardBound_nonneg s
  unfold forcingConstant transposeConstant
  gcongr
  · exact oppositeOperator_norm _
  · exact oppositeOperator_norm _

theorem value_bound (s : ℤ) (f w : Chart A.dimension r s) :
    ‖value c C hC hInv Z hZ s f w‖ ≤
      forcingConstant c C hC hInv s * ‖f‖ +
        remainderConstant c C hC hInv Z hZ s * ‖w‖ := by
  apply (norm_add_le _ _).trans
  have hlow := (E25.value_bound A.dimension r 1 zero_lt_one s
    (c.middle.signedMultiplier r s w)).trans
      (mul_le_mul_of_nonneg_left (c.middle.signedMultiplier_bound r s w)
        (E25.gainConstant_nonneg 1 s))
  exact (add_le_add (consume_bound_finite c C hC hInv Z hZ s f w) hlow).trans_eq
    (by unfold remainderConstant; ring)

/-- E0/L06: the literal w=χ₀u gains one derivative. Equality is on every
original real Schwartz test, including the negative and zero endpoints. -/
theorem inner_gain (s : ℤ) (u f : Chart A.dimension r s)
    (hgraph : WeakGraph c C hC Z hZ s f (c.inner.signedMultiplier r s u)) :
    ∃ v : Chart A.dimension r (s+1),
      (∀ g : SignedTests.Test A.dimension r,
        SignedTests.distribution A.dimension r (s+1) v g =
          SignedTests.distribution A.dimension r s (c.inner.signedMultiplier r s u) g) ∧
      ‖v‖ ≤ forcingConstant c C hC hInv s * ‖f‖ +
        remainderConstant c C hC hInv Z hZ s * ‖c.inner.signedMultiplier r s u‖ := by
  refine ⟨value c C hC hInv Z hZ s f (c.inner.signedMultiplier r s u),?_,
    value_bound c C hC hInv Z hZ s f (c.inner.signedMultiplier r s u)⟩
  intro g
  rw [value_distribution c C hC hInv Z hZ s f _ hgraph,E26.middle_absorbs_inner]

/-- The original finite derivative budget is selected afresh for each order.
The smoothness argument for test admissibility contributes no common bound
over all derivative orders to the quantitative estimate. -/
theorem finite_budget (k : ℕ) (hk : 1 ≤ k) (s : ℤ)
    (hs : 1-(k:ℤ) ≤ s ∧ s ≤ (k:ℤ)+2) :
    2 * FourierWeights.jetHalfOrder A.dimension s + 2 ≤
      FiniteBudget.coefficientJetBudget A.dimension s ∧
    s.natAbs + 2 ≤ FiniteBudget.coefficientJetBudget A.dimension s ∧
    FourierWeights.decayOrder A.dimension s < -(A.dimension : ℤ) :=
  FiniteBudget.every_requested_original_order A.dimension k hk s hs

end P053.E27


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxErrors 1
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs P038.SignedFourier
open P046 P046.SymbolOperator

namespace P053.E27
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

theorem strongTest_eq (B : Fin A.dimension → LocalTranspose.CompactCoefficient A.dimension r)
    (B0 : LocalTranspose.CompactCoefficient A.dimension r)
    (g : SignedTests.Test A.dimension r) :
    E26.strongTest (A:=A) B B0 g = TestComposition.strong B B0 g := by
  ext x : 1
  rw [E26.strongTest_apply,TestComposition.strong_apply]

def compactLeading : Fin A.dimension → P038.WeakFirstOrderCommutator.CompactMatrix
    A.dimension r r :=
  fun j => E26.compactMatrixOfCoefficient (CutoffWeak.outerLeading c C hC j)

def localizedRHS (s : ℤ) (u Pu : Chart A.dimension r s) : Chart A.dimension r s :=
  E26.localizedRHS (A:=A) (compactLeading c C hC) c.inner s u Pu

/-- The input is the actual original weak equation on chart-supported
tests. It does not assume regularity or the desired elliptic estimate. -/
def OriginalGraph (s : ℤ) (u Pu : Chart A.dimension r s) : Prop :=
  ∀ g : SignedTests.Test A.dimension r,
    SignedTests.distribution A.dimension r s u
      (TestComposition.strong (CutoffWeak.outerLeading c C hC)
        (CutoffWeak.outerZero c Z hZ) (c.inner.cutoffTest r g)) =
      SignedTests.distribution A.dimension r s Pu (c.inner.cutoffTest r g)

theorem localized_graph (s : ℤ) (u Pu : Chart A.dimension r s)
    (hPu : OriginalGraph c C hC Z hZ s u Pu) :
    WeakGraph c C hC Z hZ s (localizedRHS c C hC s u Pu)
      (c.inner.signedMultiplier r s u) := by
  intro g
  have h := E26.same_P046_weak_graph_on_inner
    (CutoffWeak.outerLeading c C hC) (CutoffWeak.outerZero c Z hZ)
    c.inner s u Pu (fun f => by rw [strongTest_eq]; exact hPu f) g
  rw [strongTest_eq] at h
  exact h.symm

def localizedValue (s : ℤ) (u Pu : Chart A.dimension r s) : Chart A.dimension r (s+1) :=
  value c C hC hInv Z hZ s (localizedRHS c C hC s u Pu) (c.inner.signedMultiplier r s u)

theorem localizedValue_distribution (s : ℤ) (u Pu : Chart A.dimension r s)
    (hPu : OriginalGraph c C hC Z hZ s u Pu) (g : SignedTests.Test A.dimension r) :
    SignedTests.distribution A.dimension r (s+1)
      (localizedValue c C hC hInv Z hZ s u Pu) g =
        SignedTests.distribution A.dimension r s (c.inner.signedMultiplier r s u) g := by
  rw [localizedValue,value_distribution c C hC hInv Z hZ s _ _
    (localized_graph c C hC Z hZ s u Pu hPu),E26.middle_absorbs_inner]

/-- A completely specified finite constant: q and b are controlled by the
E22 integral majorants, and the commutator by the E12 finite matrix budget. -/
def localConstant (s : ℤ) : ℝ :=
  max 0 (max
    (forcingConstant c C hC hInv s * c.inner.signedBudget r s)
    (forcingConstant c C hC hInv s *
      E26.matrixBudget
        (P038.WeakFirstOrderCommutator.commutatorTranspose (compactLeading c C hC) c.inner).adjoint s +
      max 0 (remainderConstant c C hC hInv Z hZ s) * c.inner.signedBudget r s))

theorem localConstant_nonneg (s : ℤ) : 0 ≤ localConstant c C hC hInv Z hZ s :=
  le_max_left _ _

theorem localizedValue_bound (s : ℤ) (u Pu : Chart A.dimension r s) :
    ‖localizedValue c C hC hInv Z hZ s u Pu‖ ≤
      localConstant c C hC hInv Z hZ s * (‖Pu‖ + ‖u‖) := by
  let q := forcingConstant c C hC hInv s
  let b := max 0 (remainderConstant c C hC hInv Z hZ s)
  let a := c.inner.signedBudget r s
  let m := E26.matrixBudget
    (P038.WeakFirstOrderCommutator.commutatorTranspose (compactLeading c C hC) c.inner).adjoint s
  have hq : 0 ≤ q := transposeConstant_nonneg _
  have hb : 0 ≤ b := le_max_left _ _
  have hA : q*a ≤ localConstant c C hC hInv Z hZ s :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB : q*m+b*a ≤ localConstant c C hC hInv Z hZ s :=
    (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ q * ‖localizedRHS c C hC s u Pu‖ +
        b * ‖c.inner.signedMultiplier r s u‖ :=
      (value_bound c C hC hInv Z hZ s _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    _ ≤ q * (a*‖Pu‖+m*‖u‖) + b * (a*‖u‖) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (E26.localizedRHS_bound (compactLeading c C hC) c.inner s u Pu) hq)
        (mul_le_mul_of_nonneg_left (c.inner.signedMultiplier_bound r s u) hb)
    _ = (q*a)*‖Pu‖+(q*m+b*a)*‖u‖ := by ring
    _ ≤ localConstant c C hC hInv Z hZ s * (‖Pu‖+‖u‖) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg Pu))
        (mul_le_mul_of_nonneg_right hB (norm_nonneg u))

/-- The complete same-input E23--E26 local E0 theorem. -/
theorem original_local_gain (s : ℤ) (u Pu : Chart A.dimension r s)
    (hPu : OriginalGraph c C hC Z hZ s u Pu) :
    ∃ v : Chart A.dimension r (s+1),
      (∀ g : SignedTests.Test A.dimension r,
        SignedTests.distribution A.dimension r (s+1) v g =
          SignedTests.distribution A.dimension r s (c.inner.signedMultiplier r s u) g) ∧
      ‖v‖ ≤ localConstant c C hC hInv Z hZ s * (‖Pu‖+‖u‖) :=
  ⟨localizedValue c C hC hInv Z hZ s u Pu,
    localizedValue_distribution c C hC hInv Z hZ s u Pu hPu,
    localizedValue_bound c C hC hInv Z hZ s u Pu⟩

end P053.E27

