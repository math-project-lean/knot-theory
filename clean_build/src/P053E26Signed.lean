import P046SignedTests
import WeakCommutatorOuterCutoff
import SignedMatrixMultiplier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.FourierCompletedMatrix P038.NegativeFourierDual P038.NegativeMatrixMultiplier
open P038.Cutoffs P038.WeakFirstOrderCommutator P038.SignedFourier

namespace P053.E26

local instance (d r : ℕ) : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (NativeFiniteFourier.realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) _ _ _
    (NativeFiniteFourier.realSpectrum d r)

variable {d r t : ℕ}

/-- The signed multiplier uses the fixed positive graph completion or its
original distribution dual. Its coefficient field is not replaced. -/
def matrixMultiplier (L : CompactMatrix d r t) (s : ℤ) :
    Chart d r s →L[ℝ] Chart d t s :=
  P038.SignedMatrixMultiplier.multiplier s L.value (L.smooth.of_le (by simp))
    L.carrier L.compact L.support

def matrixBudget (L : CompactMatrix d r t) (s : ℤ) : ℝ :=
  P038.SignedMatrixMultiplier.budget s L.value (L.smooth.of_le (by simp))
    L.carrier L.compact L.support

theorem matrixMultiplier_bound (L : CompactMatrix d r t) (s : ℤ) (u : Chart d r s) :
    ‖matrixMultiplier L s u‖ ≤ matrixBudget L s * ‖u‖ :=
  P038.SignedMatrixMultiplier.multiplier_bound s _ _ _ _ _ u

/-- Every signed order has the literal real distribution multiplier formula.
For nonnegative order the proof uses the zero weak jet and physical L2 pairing;
for negative order it uses the original dual evaluation. -/
theorem matrixMultiplier_distribution (L : CompactMatrix d r t) (s : ℤ)
    (u : Chart d r s) (g : P046.SignedTests.Test d t) :
    P046.SignedTests.distribution d t s (matrixMultiplier L s u) g =
      P046.SignedTests.distribution d r s u (L.adjoint.act g) := by
  cases s with
  | ofNat m =>
      change P046.SignedTests.distribution d t (m : ℤ) (matrixMultiplier L (m : ℤ) u) g =
        P046.SignedTests.distribution d r (m : ℤ) u (L.adjoint.act g)
      refine (P046.SignedTests.positive_distribution_original d t m
        (matrixMultiplier L (m : ℤ) u) g).trans ?_
      refine Eq.trans ?_ (P046.SignedTests.positive_distribution_original d r m u
        (L.adjoint.act g)).symm
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [completedCompactMatrix_zero_ae L.value
        (L.smooth.of_le (show (m : ℕ∞) ≤ ∞ by simp)) L.carrier L.compact L.support u,
        g.coeFn_toLp 2 volume,(L.adjoint.act g).coeFn_toLp 2 volume] with x hu hg hLg
      change inner ℝ (completedWeakSlot d t m (zeroJetIndex d m)
        (completedCompactMatrix L.value _ L.carrier L.compact L.support u) x)
          ((g.toLp 2 volume) x) = _
      rw [hu,hg,hLg]
      exact (ContinuousLinearMap.adjoint_inner_right (L.value x) _ (g x)).symm
  | negSucc m =>
      rw [P046.SignedTests.negative_distribution_original,
        P046.SignedTests.negative_distribution_original]
      exact negativeCompactMatrix_distribution L.value L.smooth L.carrier L.compact
        L.support u g

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

/-- Multiplication by the same native cutoff is multiplication of the literal
distribution, including zero and every negative order. -/
theorem cutoff_distribution (c : NativeCutoff A i K) (r : ℕ) (s : ℤ)
    (u : Chart A.dimension r s) (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r s (c.signedMultiplier r s u) g =
      P046.SignedTests.distribution A.dimension r s u (c.cutoffTest r g) := by
  cases s with
  | ofNat m =>
      change P046.SignedTests.distribution A.dimension r (m : ℤ)
        (c.positiveMultiplier r m u) g =
        P046.SignedTests.distribution A.dimension r (m : ℤ) u (c.cutoffTest r g)
      refine (P046.SignedTests.positive_distribution_original A.dimension r m
        (c.positiveMultiplier r m u) g).trans ?_
      refine Eq.trans ?_ (P046.SignedTests.positive_distribution_original A.dimension r m u
        (c.cutoffTest r g)).symm
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [c.positiveMultiplier_original r m u,g.coeFn_toLp 2 volume,
        (c.cutoffTest r g).coeFn_toLp 2 volume] with x hu hg hcg
      change inner ℝ (completedWeakSlot A.dimension r m (zeroJetIndex A.dimension m)
        (c.positiveMultiplier r m u) x) ((g.toLp 2 volume) x) = _
      rw [hu,hg,hcg,NativeCutoff.cutoffTest_apply,
        real_inner_smul_left,real_inner_smul_right]
  | negSucc m =>
      rw [P046.SignedTests.negative_distribution_original,
        P046.SignedTests.negative_distribution_original]
      exact c.negativeMultiplier_original r (m+1) u g

theorem distribution_add (s : ℤ) (u v : Chart d r s)
    (g : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r s (u+v) g =
      P046.SignedTests.distribution d r s u g +
        P046.SignedTests.distribution d r s v g := by
  simp only [P046.SignedTests.distribution_apply,map_add,inner_add_left]

/-- The real transpose symbol is the existing E13 multiplier, at the same
signed order as u, without interpreting a high-norm Riesz vector as L2. -/
def commutatorValue (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NativeCutoff A i K) (s : ℤ) (u : Chart A.dimension r s) :
    Chart A.dimension t s :=
  matrixMultiplier (commutatorTranspose C c).adjoint s u

theorem commutatorValue_distribution (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NativeCutoff A i K) (s : ℤ) (u : Chart A.dimension r s)
    (g : P046.SignedTests.Test A.dimension t) :
    P046.SignedTests.distribution A.dimension t s (commutatorValue C c s u) g =
      P046.SignedTests.distribution A.dimension r s u ((commutatorTranspose C c).act g) := by
  rw [commutatorValue,matrixMultiplier_distribution]
  congr 1
  apply SchwartzMap.ext
  intro x
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint
    ((commutatorTranspose C c).value x)) (g x) = _
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- E26 for an arbitrary original signed distribution. This is a testwise
identity before any regularity estimate is used. -/
theorem signed_commutator (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (Z : CompactMatrix A.dimension t r) (c : NativeCutoff A i K) (s : ℤ)
    (u : Chart A.dimension r s) (g : P046.SignedTests.Test A.dimension t) :
    P046.SignedTests.distribution A.dimension r s (c.signedMultiplier r s u)
        (testOperator C Z g) =
      P046.SignedTests.distribution A.dimension r s u (testOperator C Z (c.cutoffTest t g)) +
        P046.SignedTests.distribution A.dimension t s (commutatorValue C c s u) g := by
  rw [cutoff_distribution,commutatorValue_distribution]
  have h := congrArg (P046.SignedTests.distribution A.dimension r s u)
    (test_commutator C Z c g)
  rw [map_sub] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The localized right-hand side is constructed from the SAME weak-graph
right-hand side Pu and the actual cutoff symbol. -/
def localizedRHS (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NativeCutoff A i K) (s : ℤ) (u : Chart A.dimension r s) (Pu : Chart A.dimension t s) :
    Chart A.dimension t s :=
  c.signedMultiplier t s Pu + commutatorValue C c s u

/-- The sole equation premise is the original weak graph equation Pu=P u.
No gained Sobolev representative or desired elliptic bound is assumed. -/
theorem localized_weak_graph (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (Z : CompactMatrix A.dimension t r) (c : NativeCutoff A i K) (s : ℤ)
    (u : Chart A.dimension r s) (Pu : Chart A.dimension t s)
    (hPu : ∀ g : P046.SignedTests.Test A.dimension t,
      P046.SignedTests.distribution A.dimension r s u (testOperator C Z g) =
        P046.SignedTests.distribution A.dimension t s Pu g)
    (g : P046.SignedTests.Test A.dimension t) :
    P046.SignedTests.distribution A.dimension r s (c.signedMultiplier r s u)
      (testOperator C Z g) =
        P046.SignedTests.distribution A.dimension t s (localizedRHS C c s u Pu) g := by
  rw [signed_commutator,hPu,localizedRHS,distribution_add,cutoff_distribution]

theorem localizedRHS_bound (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NativeCutoff A i K) (s : ℤ) (u : Chart A.dimension r s) (Pu : Chart A.dimension t s) :
    ‖localizedRHS C c s u Pu‖ ≤ c.signedBudget t s * ‖Pu‖ +
      matrixBudget (commutatorTranspose C c).adjoint s * ‖u‖ :=
  (norm_add_le _ _).trans (add_le_add (c.signedMultiplier_bound t s Pu)
    (matrixMultiplier_bound (commutatorTranspose C c).adjoint s u))

/-- Nested support is an equality of completed distributions: the SAME
middle cutoff is literally one on the support of the localized input. -/
theorem middle_absorbs_inner (c : NestedCutoffs A i K) (r : ℕ) (s : ℤ)
    (u : Chart A.dimension r s) :
    c.middle.signedMultiplier r s (c.inner.signedMultiplier r s u) =
      c.inner.signedMultiplier r s u := by
  apply P046.SignedTests.distribution_injective
  apply LinearMap.ext
  intro g
  rw [cutoff_distribution,cutoff_distribution,cutoff_distribution]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [NativeCutoff.cutoffTest_apply]
  by_cases hx : c.inner.value x = 0
  · simp only [hx,zero_smul]
  · have hmem : x ∈ c.inner.carrier := c.inner.support_subset (subset_tsupport _ hx)
    rw [c.middle.one x (c.middle.contains hmem),one_smul]

theorem outer_absorbs_inner (c : NestedCutoffs A i K) (r : ℕ) (s : ℤ)
    (u : Chart A.dimension r s) :
    c.outer.signedMultiplier r s (c.inner.signedMultiplier r s u) =
      c.inner.signedMultiplier r s u := by
  apply P046.SignedTests.distribution_injective
  apply LinearMap.ext
  intro g
  rw [cutoff_distribution,cutoff_distribution,cutoff_distribution]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [NativeCutoff.cutoffTest_apply]
  by_cases hx : c.inner.value x = 0
  · simp only [hx,zero_smul]
  · have hmem : x ∈ c.inner.carrier := c.inner.support_subset (subset_tsupport _ hx)
    rw [c.outer.one x (c.outer.contains (c.actual_nested_supports.2.2.1 hmem)),one_smul]

/-- The same outer cutoff is also one on the produced commutator. The
support proof is inherited from the differentiated actual inner cutoff. -/
theorem outer_absorbs_commutator
    (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NestedCutoffs A i K) (s : ℤ) (u : Chart A.dimension r s) :
    c.outer.signedMultiplier t s (commutatorValue C c.inner s u) =
      commutatorValue C c.inner s u := by
  apply P046.SignedTests.distribution_injective
  apply LinearMap.ext
  intro g
  rw [cutoff_distribution,commutatorValue_distribution,commutatorValue_distribution]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [CompactMatrix.act_apply,NativeCutoff.cutoffTest_apply,map_smul]
  by_cases hx : (commutatorTranspose C c.inner).value x = 0
  · simp only [hx,ContinuousLinearMap.zero_apply,smul_zero]
  · have hmem : x ∈ c.inner.carrier :=
      (commutatorTranspose C c.inner).support (subset_tsupport _ hx)
    rw [c.outer.one x (c.outer.contains (c.actual_nested_supports.2.2.1 hmem)),one_smul]

theorem outer_absorbs_localizedRHS
    (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NestedCutoffs A i K) (s : ℤ) (u : Chart A.dimension r s) (Pu : Chart A.dimension t s) :
    c.outer.signedMultiplier t s (localizedRHS C c.inner s u Pu) =
      localizedRHS C c.inner s u Pu := by
  unfold localizedRHS
  rw [map_add,outer_absorbs_inner,outer_absorbs_commutator]

end P053.E26
