import GG39bFiniteSquarePartition

/-! Finite positive-deck averaging on the specified native square cover.
The output has invariant scalar functions and invariant nested support guards.
The support cover is explicitly the finite orbit union of the given cover;
all maps in this construction are iterates of the given positive generator. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFiniteOrbit
open GG39bSquareCover

variable {M : Type*}

def orbitSum (T : M → M) (n : ℕ) (f : M → ℝ) (x : M) : ℝ :=
  ∑ j : Fin n, f (T^[j.val] x)

def orbitSet (T : M → M) (n : ℕ) (A : Set M) : Set M :=
  ⋃ j : Fin n, (T^[j.val]) ⁻¹' A

theorem orbitSum_invariant (T : M → M) (n : ℕ) (hT : ∀ x, T^[n] x = x)
    (f : M → ℝ) (x : M) : orbitSum T n f (T x) = orbitSum T n f x := by
  unfold orbitSum
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (T^[j] (T x))) n,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => f (T^[j] x)) n]
  simp_rw [← Function.iterate_succ_apply]
  have h₁ := Finset.sum_range_succ (fun j => f (T^[j] x)) n
  have h₂ := Finset.sum_range_succ' (fun j => f (T^[j] x)) n
  simp only [hT, Function.iterate_zero_apply] at h₁ h₂
  linarith

theorem orbitSum_nonnegative (T : M → M) (n : ℕ) (f : M → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : M) : 0 ≤ orbitSum T n f x :=
  Finset.sum_nonneg (fun j _ => hf _)

theorem self_le_orbitSum (T : M → M) (n : ℕ) (hn : 0<n) (f : M → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : M) : f x ≤ orbitSum T n f x := by
  simpa [orbitSum] using
    (Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin n => f (T^[j.val] x))
      (fun j _ => hf _) (Finset.mem_univ (⟨0,hn⟩ : Fin n)))

variable [TopologicalSpace M]

theorem orbitSet_mono (T : M → M) (n : ℕ) {A B : Set M} (hAB : A ⊆ B) :
    orbitSet T n A ⊆ orbitSet T n B := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j,hAB hj⟩

theorem orbitSet_open (T : M → M) (hT : Continuous T) (n : ℕ)
    {A : Set M} (hA : IsOpen A) : IsOpen (orbitSet T n A) :=
  isOpen_iUnion (fun j => hA.preimage (hT.iterate j.val))

theorem orbitSet_closed (T : M → M) (hT : Continuous T) (n : ℕ)
    {A : Set M} (hA : IsClosed A) : IsClosed (orbitSet T n A) :=
  isClosed_iUnion_of_finite (fun j => hA.preimage (hT.iterate j.val))

theorem orbitSum_tsupport (T : M → M) (hT : Continuous T) (n : ℕ) (f : M → ℝ) :
    tsupport (orbitSum T n f) ⊆ orbitSet T n (tsupport f) := by
  apply closure_minimal _ (orbitSet_closed T hT n isClosed_closure)
  intro x hx
  by_contra h
  have hz : ∀ j : Fin n, f (T^[j.val] x) = 0 := by
    intro j
    by_contra hj
    apply h
    exact mem_iUnion.mpr ⟨j, subset_closure hj⟩
  exact hx (by simp [orbitSum,hz])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] {ι : Type*} [Fintype ι] {U : ι → Set M}

theorem orbitSum_smooth (T : M → M) (hT : ContMDiff I I ∞ T) (n : ℕ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (orbitSum T n f) :=
  ContMDiff.sum (fun j _ => hf.comp (hT.iterate j.val))

def orbitDenominator (T : M → M) (n : ℕ) (p : Data I M ι univ U) (x : M) : ℝ :=
  ∑ i, orbitSum T n (p.scalar i) x ^ 2

theorem orbitDenominator_positive (T : M → M) (n : ℕ) (hn : 0<n)
    (p : Data I M ι univ U) (x : M) : 0 < orbitDenominator T n p x := by
  have hex : ∃ i, 0 < p.scalar i x := by
    by_contra! h
    have hz : ∀ i, p.scalar i x = 0 := fun i => le_antisymm (h i) (p.nonnegative i x)
    have hh := p.square_sum x (mem_univ _)
    simp [hz] at hh
  obtain ⟨i,hi⟩ := hex
  have hp : 0 < orbitSum T n (p.scalar i) x :=
    hi.trans_le (self_le_orbitSum T n hn _ (p.nonnegative i) x)
  unfold orbitDenominator
  exact (sq_pos_of_pos hp).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (orbitSum T n (p.scalar j) x))
      (Finset.mem_univ i))

def scalar (T : M → M) (n : ℕ) (p : Data I M ι univ U) (i : ι) (x : M) : ℝ :=
  orbitSum T n (p.scalar i) x / Real.sqrt (orbitDenominator T n p x)

theorem scalar_smooth (T : M → M) (hT : ContMDiff I I ∞ T) (n : ℕ) (hn : 0<n)
    (p : Data I M ι univ U) (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (scalar T n p i) := by
  have hd : ContMDiff I 𝓘(ℝ) ∞ (orbitDenominator T n p) :=
    ContMDiff.sum (fun j _ => (orbitSum_smooth T hT n _ (p.smooth j)).pow 2)
  intro x
  have hpos := orbitDenominator_positive T n hn p x
  have hsqrt : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => Real.sqrt (orbitDenominator T n p x)) x :=
    (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x (hd x)
  exact (orbitSum_smooth T hT n _ (p.smooth i) x).div₀ hsqrt
    (Real.sqrt_ne_zero'.mpr hpos)

theorem scalar_nonnegative (T : M → M) (n : ℕ) (p : Data I M ι univ U) (i : ι) (x : M) :
    0 ≤ scalar T n p i x :=
  div_nonneg (orbitSum_nonnegative T n _ (p.nonnegative i) x) (Real.sqrt_nonneg _)

theorem scalar_tsupport (T : M → M) (hT : Continuous T) (n : ℕ)
    (p : Data I M ι univ U) (i : ι) :
    tsupport (scalar T n p i) ⊆ orbitSet T n (tsupport (p.scalar i)) := by
  apply (closure_mono ?_).trans (orbitSum_tsupport T hT n _)
  intro x hx
  by_contra h
  exact hx (by simp [scalar, notMem_support.mp h])

theorem scalar_square_sum (T : M → M) (n : ℕ) (hn : 0<n)
    (p : Data I M ι univ U) (x : M) : ∑ i, scalar T n p i x ^ 2 = 1 := by
  simp only [scalar, div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt (orbitDenominator_positive T n hn p x).le]
  exact div_self (orbitDenominator_positive T n hn p x).ne'

theorem scalar_invariant (T : M → M) (n : ℕ) (hT : ∀ x, T^[n] x=x)
    (p : Data I M ι univ U) (i : ι) (x : M) : scalar T n p i (T x) = scalar T n p i x := by
  simp only [scalar, orbitDenominator, orbitSum_invariant T n hT]

def guard (T : M → M) (n : ℕ) (p : Data I M ι univ U) (i : ι) (x : M) : ℝ :=
  Real.smoothTransition (orbitSum T n (p.guard i) x)

theorem guard_smooth (T : M → M) (hT : ContMDiff I I ∞ T) (n : ℕ)
    (p : Data I M ι univ U) (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (guard T n p i) :=
  Real.smoothTransition.contDiff.contMDiff.comp (orbitSum_smooth T hT n _ (p.guard_smooth i))

theorem guard_tsupport (T : M → M) (hT : Continuous T) (n : ℕ)
    (p : Data I M ι univ U) (i : ι) :
    tsupport (guard T n p i) ⊆ orbitSet T n (tsupport (p.guard i)) := by
  apply (closure_mono ?_).trans (orbitSum_tsupport T hT n _)
  intro x hx
  by_contra h
  exact hx (by simp [guard, notMem_support.mp h])

theorem guard_one_nhds (T : M → M) (hT : Continuous T) (n : ℕ)
    (p : Data I M ι univ U) (i : ι) :
    ∀ᶠ x in 𝓝ˢ (tsupport (scalar T n p i)), guard T n p i x = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (scalar_tsupport T hT n p i hx)
  change T^[j.val] x ∈ tsupport (p.scalar i) at hj
  have hg : ∀ᶠ y in 𝓝 (T^[j.val] x), p.guard i y=1 :=
    (p.guard_one_nhds i).filter_mono (nhds_le_nhdsSet hj)
  have hp := Filter.Tendsto.eventually (hT.iterate j.val).continuousAt hg
  filter_upwards [hp] with y hy
  apply Real.smoothTransition.one_of_one_le
  calc
    1 = p.guard i (T^[j.val] y) := hy.symm
    _ ≤ orbitSum T n (p.guard i) y :=
      Finset.single_le_sum (fun k _ => p.guard_nonnegative i (T^[k.val] y))
        (Finset.mem_univ j)

theorem guard_invariant (T : M → M) (n : ℕ) (hT : ∀ x, T^[n] x=x)
    (p : Data I M ι univ U) (i : ι) (x : M) : guard T n p i (T x)=guard T n p i x := by
  simp only [guard, orbitSum_invariant T n hT]

/-- The finite orbit-saturated cover is part of the type of the produced data.
Every new scalar and every guard is genuinely invariant under the original
positive generator, proved separately by `scalar_invariant`/`guard_invariant`. -/
def data (T : M → M) (hT : ContMDiff I I ∞ T) (n : ℕ) (hn : 0<n)
    (p : Data I M ι univ U) : Data I M ι univ (fun i => orbitSet T n (U i)) where
  scalar := scalar T n p
  smooth := scalar_smooth T hT n hn p
  nonnegative := scalar_nonnegative T n p
  support_subordinate i := (scalar_tsupport T hT.continuous n p i).trans
    (orbitSet_mono T n (p.support_subordinate i))
  square_sum x _ := scalar_square_sum T n hn p x
  guard := guard T n p
  guard_smooth := guard_smooth T hT n p
  guard_nonnegative i x := Real.smoothTransition.nonneg _
  guard_le_one i x := Real.smoothTransition.le_one _
  guard_one i x hx := (guard_one_nhds T hT.continuous n p i).self_of_nhdsSet x hx
  guard_one_nhds := guard_one_nhds T hT.continuous n p
  guard_support i := (guard_tsupport T hT.continuous n p i).trans
    (orbitSet_mono T n (p.guard_support i))

#print axioms data
#print axioms scalar_invariant
#print axioms guard_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFiniteOrbit
