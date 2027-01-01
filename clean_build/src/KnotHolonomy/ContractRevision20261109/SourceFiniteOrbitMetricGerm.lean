import KnotHolonomy.ContractRevision20261109.SourceFiniteDeckMetricAverage

/-! A single actual common finite-orbit neighbourhood and exact average
readback. The neighbourhood is internally intersected over all n deck
iterates, rather than chosen separately for each summand or boundary point. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceFiniteOrbitMetricGerm
open SourceSmoothTensorPullback SourceFiniteDeckMetricAverage

section Topological
variable {M : Type*} [TopologicalSpace M]

def finiteOrbitOpen (D : M → M) (hD : Continuous D) (n : ℕ) (V : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens M :=
  ⟨{z | ∀ j : Fin n, D^[j.val] z∈V},by
    have h := isOpen_iInter_of_finite (fun j : Fin n => V.isOpen.preimage (hD.iterate j.val))
    convert h using 1
    ext z
    simp only [Set.mem_setOf_eq,mem_iInter,mem_preimage]
    rfl⟩

theorem finiteOrbitOpen_subset (D : M → M) (hD : Continuous D) (n : ℕ) (hn : 0<n)
    (V : TopologicalSpace.Opens M) : (finiteOrbitOpen D hD n V : Set M) ⊆ V := by
  intro z hz
  exact hz ⟨0,hn⟩

theorem finiteOrbitOpen_covers (D : M → M) (hD : Continuous D) (n : ℕ)
    (V : TopologicalSpace.Opens M) (B : Set M) (hBV : B ⊆ V) (hB : MapsTo D B B) :
    B ⊆ finiteOrbitOpen D hD n V := by
  intro z hz
  have hiter : ∀ j : ℕ, D^[j] z∈B := by
    intro j
    induction j with
    | zero => exact hz
    | succ j ih => rw [Function.iterate_succ_apply']; exact hB ih
  intro j
  exact hBV (hiter j.val)

theorem finiteOrbitOpen_mapsTo (D : M → M) (hD : Continuous D) (n : ℕ) (hn : 0<n)
    (hperiod : ∀ z, D^[n] z=z) (V : TopologicalSpace.Opens M) :
    MapsTo D (finiteOrbitOpen D hD n V) (finiteOrbitOpen D hD n V) := by
  intro z hz j
  rw [←Function.iterate_succ_apply]
  by_cases hj : j.val+1<n
  · exact hz ⟨j.val+1,hj⟩
  · have he : j.val+1=n := by omega
    rw [Nat.succ_eq_add_one,he,hperiod]
    exact finiteOrbitOpen_subset D hD n hn V hz

theorem finiteOrbitOpen_deck_iff (D : M → M) (hD : Continuous D) (n : ℕ) (hn : 0<n)
    (hperiod : ∀ z, D^[n] z=z) (V : TopologicalSpace.Opens M) (z : M) :
    D z∈finiteOrbitOpen D hD n V ↔ z∈finiteOrbitOpen D hD n V := by
  constructor
  · intro hz
    have hiter : ∀ j : ℕ, D^[j] (D z)∈finiteOrbitOpen D hD n V := by
      intro j
      induction j with
      | zero => exact hz
      | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact finiteOrbitOpen_mapsTo D hD n hn hperiod V ih
    have h := hiter (n-1)
    rw [←Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,hperiod] at h
    exact h
  · intro hz
    exact finiteOrbitOpen_mapsTo D hD n hn hperiod V hz
end Topological

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem finiteDeckMetricAverage_eq_of_orbit (D : M → M) (n : ℕ) (hn : 0<n)
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (z : M) (he : ∀ j∈Finset.range n, smoothTensorPullback I I (D^[j]) g z=g z) :
    finiteDeckMetricAverage I D n g z=g z := by
  ext u v
  rw [finiteDeckMetricAverage_apply]
  have hs : (∑ j∈Finset.range n, smoothTensorPullback I I (D^[j]) g z u v)=
      (n:ℝ)*g z u v := by
    calc
      _=∑ j∈Finset.range n, g z u v := Finset.sum_congr rfl (fun j hj => congrArg (fun L => L u v) (he j hj))
      _=_ := by simp
  rw [hs,←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]

#print axioms finiteOrbitOpen_deck_iff
#print axioms finiteDeckMetricAverage_eq_of_orbit
end KnotHolonomy.ContractRevision20261109.SourceFiniteOrbitMetricGerm
