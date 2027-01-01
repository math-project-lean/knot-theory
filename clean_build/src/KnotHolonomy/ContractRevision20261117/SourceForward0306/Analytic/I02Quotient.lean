import Mathlib.Analysis.Normed.Module.Basic
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! Same frozen material unit analytic:I02, quotient component.
The immutable qualified I02 prefix is imported, not rebuilt or renamed.
This component constructs the actual integral pairing and null-seminorm
quotient; it is not a new census unit or a completed global geometry bridge.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}
/-- Bilinearity of the literal intrinsic contraction, directly from all
fixed-coordinate inner products. -/
theorem nativeOrderedPairing_add_left
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (T U Z : NativeOrdered A.dimension q (V i)) :
    nativeOrderedPairing g i x (T+U) Z =
      nativeOrderedPairing g i x T Z + nativeOrderedPairing g i x U Z := by
  simp only [nativeOrderedPairing, ContinuousMultilinearMap.add_apply,
    inner_add_left, mul_add, Finset.sum_add_distrib]

theorem nativeOrderedPairing_smul_left
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (T U : NativeOrdered A.dimension q (V i)) (c : ℝ) :
    nativeOrderedPairing g i x (c • T) U = c * nativeOrderedPairing g i x T U := by
  simp only [nativeOrderedPairing, ContinuousMultilinearMap.smul_apply,
    real_inner_smul_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem nativeOrderedPairing_comm
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {q : ℕ}
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i)
    (T U : NativeOrdered A.dimension q (V i)) :
    nativeOrderedPairing g i x T U = nativeOrderedPairing g i x U T := by
  rw [← nativeOrderedPairing_eq_frame g i x hx T U,
    ← nativeOrderedPairing_eq_frame g i x hx U T]
  apply Finset.sum_congr rfl
  intro a ha
  exact real_inner_comm _ _

/-- Actual finite-order jet pairing on a native chart, before integration. -/
def nativeJetPairing
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (m : ℕ) (i : A.Chart) (x : A.Model) : ℝ :=
  ∑ n ∈ Finset.range (m+1), nativeOrderedPairing g i x
    (orderedCovariantTensorJet C s n i x) (orderedCovariantTensorJet C t n i x)

theorem nativeJetPairing_smooth
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (m : ℕ) (i : A.Chart) : ContDiffOn ℝ ∞ (nativeJetPairing C g s t m i) (A.domain i) := by
  classical
  unfold nativeJetPairing
  apply ContDiffOn.sum
  intro n hn
  exact nativeOrderedPairing_smooth g i _ _
    (orderedCovariantTensorJet_smooth C s hA hΓ n i)
    (orderedCovariantTensorJet_smooth C t hA hΓ n i)

theorem nativeJetPairing_self_eq_energy
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (m : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeJetPairing C g s s m i x = nativeJetEnergy C g s m i x := by
  unfold nativeJetPairing nativeJetEnergy
  apply Finset.sum_congr rfl
  intro n hn
  exact (nativeOrderedEnergy_eq_intrinsic (V := V) g i x hx _).symm

theorem nativeJetPairing_add_left
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s t z : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (m : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeJetPairing C g (s+t) z m i x =
      nativeJetPairing C g s z m i x + nativeJetPairing C g t z m i x := by
  unfold nativeJetPairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [orderedCovariantTensorJet_add C s t hA hΓ n i x hx,
    nativeOrderedPairing_add_left]

theorem nativeJetPairing_smul_left
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (c : ℝ) (m : ℕ) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    nativeJetPairing C g (c • s) t m i x = c * nativeJetPairing C g s t m i x := by
  unfold nativeJetPairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [orderedCovariantTensorJet_smul C s hA hΓ c n i x hx,
    nativeOrderedPairing_smul_left]


section LocalJetQuadraticForm
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (m : ℕ) (i : A.Chart) (cutoff density : A.Model → ℝ)
  (μ : MeasureTheory.Measure A.Model) [MeasureTheory.IsFiniteMeasureOnCompacts μ]

/-- Actual integral pairing of the original core on one native chart cutoff,
including its actual cyclic divisor. This is not yet a global partition law. -/
def localJetPairing
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) : ℝ :=
  (A.order i : ℝ)⁻¹ * ∫ x, localizedChartEnergy (A.domain i) cutoff density
    (nativeJetPairing C g s t m i) x ∂μ

variable (hA : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (A.domain j))
  (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (A.domain j))
  (hc : Continuous cutoff) (hcompact : HasCompactSupport cutoff)
  (hsub : tsupport cutoff ⊆ A.domain i)
  (hd : ContinuousOn density (A.domain i))

include hA hΓ hc hcompact hsub hd in
/-- Mixed local pairing integrability is derived from actual jet smoothness. -/
theorem localJetPairing_integrand_integrable
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    MeasureTheory.Integrable
      (localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g s t m i)) μ :=
  localizedChartEnergy_integrable (A.domain i) (A.domain_open i) cutoff density
    (nativeJetPairing C g s t m i) hc hcompact hd
    (nativeJetPairing_smooth C g s t hA hΓ m i).continuousOn hsub μ

/-- Symmetry is read from the SAME native metric on actual chart points. -/
theorem localJetPairing_comm
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    localJetPairing C g m i cutoff density μ s t = localJetPairing C g m i cutoff density μ t s := by
  have hf : localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g s t m i) =
      localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g t s m i) := by
    funext x
    by_cases hx : x ∈ A.domain i
    · simp only [localizedChartEnergy, Set.indicator_of_mem hx]
      congr 2
      unfold nativeJetPairing
      apply Finset.sum_congr rfl
      intro n hn
      exact nativeOrderedPairing_comm g i x hx _ _
    · simp [localizedChartEnergy, hx]
  unfold localJetPairing
  rw [hf]

include hA hΓ hc hcompact hsub hd in
/-- Additivity of the actual integral follows from proved jet linearity and
proved integrability, not from a desired completed-space linearity field. -/
theorem localJetPairing_add_left
    (s t z : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    localJetPairing C g m i cutoff density μ (s+t) z =
      localJetPairing C g m i cutoff density μ s z + localJetPairing C g m i cutoff density μ t z := by
  have hf : localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g (s+t) z m i) =
      fun x => localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g s z m i) x +
        localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g t z m i) x := by
    funext x
    by_cases hx : x ∈ A.domain i
    · simp only [localizedChartEnergy, Set.indicator_of_mem hx,
        nativeJetPairing_add_left C g s t z hA hΓ m i x hx]
      ring
    · simp [localizedChartEnergy, hx]
  unfold localJetPairing
  rw [hf, MeasureTheory.integral_add
    (localJetPairing_integrand_integrable C g m i cutoff density μ hA hΓ hc hcompact hsub hd s z)
    (localJetPairing_integrand_integrable C g m i cutoff density μ hA hΓ hc hcompact hsub hd t z)]
  ring

include hA hΓ in
theorem localJetPairing_smul_left
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) (c : ℝ) :
    localJetPairing C g m i cutoff density μ (c • s) t =
      c * localJetPairing C g m i cutoff density μ s t := by
  have hf : localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g (c • s) t m i) =
      fun x => c * localizedChartEnergy (A.domain i) cutoff density (nativeJetPairing C g s t m i) x := by
    funext x
    by_cases hx : x ∈ A.domain i
    · simp only [localizedChartEnergy, Set.indicator_of_mem hx,
        nativeJetPairing_smul_left C g s t hA hΓ c m i x hx]
      ring
    · simp [localizedChartEnergy, hx]
  unfold localJetPairing
  rw [hf, MeasureTheory.integral_const_mul]
  ring

/-- Positive semidefiniteness uses the actual SAME-metric jet energy. Only
raw cutoff/density positivity is needed, not injectivity or norm definiteness. -/
theorem localJetPairing_nonneg
    (hcut : ∀ x, 0 ≤ cutoff x) (hden : ∀ x ∈ A.domain i, 0 ≤ density x)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) : 0 ≤ localJetPairing C g m i cutoff density μ s s := by
  unfold localJetPairing
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply MeasureTheory.integral_nonneg
  intro x
  by_cases hx : x ∈ A.domain i
  · simp only [localizedChartEnergy, Set.indicator_of_mem hx,
      nativeJetPairing_self_eq_energy C g s m i x hx]
    apply mul_nonneg (hcut x)
    apply mul_nonneg (hden x hx)
    unfold nativeJetEnergy
    apply Finset.sum_nonneg
    intro n hn
    exact orderedCoefficientEnergy_nonneg _ _
  · simp [localizedChartEnergy, hx]

/-- Construct the positive-semidefinite integral inner product on the SAME
original core. No definiteness, quotient, or physical global norm conclusion
is assumed as a field; global partition/readback remains a separate supplier. -/
def localJetPreInner
    (hcut : ∀ x, 0 ≤ cutoff x) (hden : ∀ x ∈ A.domain i, 0 ≤ density x) :
    PreInnerProductSpace.Core ℝ
      (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
        Rq.toNativeLinearTransport) where
  inner := localJetPairing C g m i cutoff density μ
  conj_inner_symm s t := by
    change localJetPairing C g m i cutoff density μ t s = localJetPairing C g m i cutoff density μ s t
    exact localJetPairing_comm C g m i cutoff density μ t s
  re_inner_nonneg s := by
    change 0 ≤ localJetPairing C g m i cutoff density μ s s
    exact localJetPairing_nonneg C g m i cutoff density μ hcut hden s
  add_left s t z := localJetPairing_add_left C g m i cutoff density μ hA hΓ hc hcompact hsub hd s t z
  smul_left s t c := by
    change localJetPairing C g m i cutoff density μ (c • s) t =
      c * localJetPairing C g m i cutoff density μ s t
    exact localJetPairing_smul_left C g m i cutoff density μ hA hΓ s t c

end LocalJetQuadraticForm

/-- Finite sum of constructed positive-semidefinite forms. This internal
algebraic composition is applied below to the actual chart integral forms. -/
def finiteSumPreInner {ι : Type*} [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (forms : ι → PreInnerProductSpace.Core ℝ E) :
    PreInnerProductSpace.Core ℝ E where
  inner s t := ∑ a, (forms a).inner s t
  conj_inner_symm s t := by
    change (∑ a, (forms a).inner t s) = ∑ a, (forms a).inner s t
    apply Finset.sum_congr rfl
    intro a ha
    exact (forms a).conj_inner_symm s t
  re_inner_nonneg s := by
    change 0 ≤ ∑ a, (forms a).inner s s
    apply Finset.sum_nonneg
    intro a ha
    exact (forms a).re_inner_nonneg s
  add_left s t z := by
    change (∑ a, (forms a).inner (s+t) z) =
      (∑ a, (forms a).inner s z) + ∑ a, (forms a).inner t z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    exact (forms a).add_left s t z
  smul_left s t c := by
    change (∑ a, (forms a).inner (c • s) t) = c * ∑ a, (forms a).inner s t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact (forms a).smul_left s t c

/-- Actual finite native chart integral form, constructed from raw cutoff,
density and measure suppliers and the proved core jet calculus. A partition
identity is NOT smuggled in: equality with the original global norm still
requires the original geometry's partition/change-of-chart readback. -/
def finiteNativeJetPreInner
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) :
    PreInnerProductSpace.Core ℝ
      (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
        Rq.toNativeLinearTransport) :=
  finiteSumPreInner (fun a => localJetPreInner C g m (chart a) (cutoff a) (density a)
    (μ a) hA hΓ (hc a) (hcompact a) (hsub a) (hd a) (hcut a) (hden a))

/-- The null-norm quotient of a constructed preinner form. The norm is derived
from that form, never supplied as an extra physical assumption. -/
def constructedNullQuotient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : Type _ :=
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  SeparationQuotient E

noncomputable instance constructedNullQuotientNormedGroup
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) :
    NormedAddCommGroup (constructedNullQuotient form) := by
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  change NormedAddCommGroup (SeparationQuotient E)
  infer_instance

noncomputable instance constructedNullQuotientNormedSpace
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) :
    NormedSpace ℝ (constructedNullQuotient form) := by
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : NormedSpace ℝ E := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
  change NormedSpace ℝ (SeparationQuotient E)
  infer_instance

def constructedQuotientMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x : E) : constructedNullQuotient form :=
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  SeparationQuotient.mk x

def constructedSeminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x : E) : ℝ :=
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  ‖x‖

theorem constructedQuotientMap_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x y : E) :
    constructedQuotientMap form x = constructedQuotientMap form y ↔
      constructedSeminorm form (x - y) = 0 := by
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  change SeparationQuotient.mk x = SeparationQuotient.mk y ↔ ‖x - y‖ = 0
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]

theorem constructedSeminorm_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x : E) :
    constructedSeminorm form x ^ 2 = form.inner x x := by
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore form
  exact (real_inner_self_eq_norm_sq x).symm

/-- Inner product descends through the actual zero-distance relation. -/
def separatedInner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : SeparationQuotient E) : ℝ :=
  Quotient.liftOn₂ x y (fun a b : E => inner ℝ a b) (by
    intro a b c d hac hbd
    have h1 : inner ℝ a b = inner ℝ c b :=
      (hac.map (show Continuous (fun z : E => inner ℝ z b) from by fun_prop)).eq
    have h2 : inner ℝ c b = inner ℝ c d :=
      (hbd.map (show Continuous (fun z : E => inner ℝ c z) from by fun_prop)).eq
    exact h1.trans h2)

/-- No positive-definiteness premise: separation is precisely the null quotient. -/
def separatedInnerProductSpace {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] : InnerProductSpace ℝ (SeparationQuotient E) where
  inner := separatedInner
  norm_sq_eq_re_inner := by
    intro x
    induction x using Quotient.inductionOn with
    | h a =>
      change ‖SeparationQuotient.mk a‖ ^ 2 = RCLike.re (inner ℝ a a)
      rw [SeparationQuotient.norm_mk]
      exact (real_inner_self_eq_norm_sq a).symm
  conj_inner_symm := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h a b => exact inner_conj_symm a b
  add_left := by
    intro x y z
    induction x using Quotient.inductionOn with
    | h a =>
      induction y, z using Quotient.inductionOn₂ with
      | h b c =>
        change separatedInner (SeparationQuotient.mk a + SeparationQuotient.mk b)
          (SeparationQuotient.mk c) = _
        rw [← SeparationQuotient.mk_add]
        exact inner_add_left a b c
  smul_left := by
    intro x y r
    induction x, y using Quotient.inductionOn₂ with
    | h a b =>
      change separatedInner (r • SeparationQuotient.mk a) (SeparationQuotient.mk b) = _
      rw [← SeparationQuotient.mk_smul]
      exact inner_smul_left a b r

noncomputable instance constructedNullQuotientInnerProductSpace
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) :
    InnerProductSpace ℝ (constructedNullQuotient form) := by
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore form
  exact separatedInnerProductSpace

/-- Actual native finite-jet null quotient, using the proved integral form. -/
def finiteNativeJetQuotient
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) : Type _ :=
  constructedNullQuotient (finiteNativeJetPreInner (Rq := Rq) C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

theorem constructedQuotientMap_norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x : E) :
    ‖constructedQuotientMap form x‖ = constructedSeminorm form x := by
  letI : PreInnerProductSpace.Core ℝ E := form
  letI : SeminormedAddCommGroup E :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  exact SeparationQuotient.norm_mk x

theorem constructedQuotientMap_inner {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x y : E) :
    inner ℝ (constructedQuotientMap form x) (constructedQuotientMap form y) =
      form.inner x y := rfl

theorem constructedQuotientMap_norm_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x : E) :
    ‖constructedQuotientMap form x‖ ^ 2 = form.inner x x := by
  rw [constructedQuotientMap_norm, constructedSeminorm_sq]

/-- The original core maps linearly into its separated pre-Hilbert quotient. -/
def constructedQuotientLinearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : E →ₗ[ℝ] constructedNullQuotient form where
  toFun := constructedQuotientMap form
  map_add' := by
    intro x y
    letI : PreInnerProductSpace.Core ℝ E := form
    letI : SeminormedAddCommGroup E :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
    exact SeparationQuotient.mk_add x y
  map_smul' := by
    intro r x
    letI : PreInnerProductSpace.Core ℝ E := form
    letI : SeminormedAddCommGroup E :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
    letI : NormedSpace ℝ E := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
    exact SeparationQuotient.mk_smul r x

theorem constructedQuotientLinearMap_surjective
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) :
    Function.Surjective (constructedQuotientLinearMap form) := by
  intro x
  induction x using Quotient.inductionOn with
  | h a => exact ⟨a, rfl⟩

/-- Literal finite native chart energy, with the same order factors and measure. -/
theorem finiteNativeJetQuotient_norm_sq
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {q : ℕ} {Rq : NativeOrderedTensorData A V B q}
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Rq.toNativeLinearTransport) :
    ‖constructedQuotientMap
      (finiteNativeJetPreInner C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden) s‖ ^ 2 =
      ∑ a, (A.order (chart a) : ℝ)⁻¹ *
        ∫ x, localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (nativeJetEnergy C g s m (chart a)) x ∂(μ a) := by
  rw [constructedQuotientMap_norm_sq]
  change (∑ a, localJetPairing C g m (chart a) (cutoff a) (density a) (μ a) s s) = _
  apply Finset.sum_congr rfl
  intro a ha
  unfold localJetPairing
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with x
  unfold localizedChartEnergy
  by_cases hx : x ∈ A.domain (chart a)
  · simp only [Set.indicator_of_mem hx]
    rw [nativeJetPairing_self_eq_energy C g s m (chart a) x hx]
  · simp only [Set.indicator_of_notMem hx]

end NativeFiniteJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetPairing_add_left
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.nativeJetPairing_smul_left

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.localJetPreInner

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.finiteNativeJetPreInner

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.constructedQuotientMap_eq_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.constructedSeminorm_sq

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.constructedNullQuotientInnerProductSpace

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.constructedQuotientMap_inner
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.constructedQuotientLinearMap_surjective

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets.finiteNativeJetQuotient_norm_sq
