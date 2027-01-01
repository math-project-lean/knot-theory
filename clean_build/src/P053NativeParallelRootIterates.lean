import P053NativeParallelRootJets
import P053NativeOrderedCoercivity

/-! All covariant derivative orders of a parallel root projector.
The recursion is explicit Nat.rec and retains every ordered slot. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
namespace P053.NativeParallelRootIterates
open P053.NativeParallelRootJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (C : LocalConnectionCoefficients A (fun _ => V)) (i : A.Chart)
  (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (H : A.Model → V) (hH : ContDiffOn ℝ ∞ H (A.domain i))
  (hskew : ∀ z ∈ A.domain i, ∀ v a b,
    inner ℝ (C.coefficient i z v a) b + inner ℝ a (C.coefficient i z v b) = 0)
  (hparallel : ∀ z ∈ A.domain i, ∀ v,
    fderiv ℝ H z v + C.coefficient i z v (H z) = 0)

def iterate {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V) :
    (k : ℕ) → A.Model → NativeOrdered A.dimension (q+k) V :=
  Nat.rec (motive := fun k => A.Model → NativeOrdered A.dimension (q+k) V)
    s (fun _ previous => orderedCovariantTensor C i previous)

theorem iterate_zero {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V) :
    iterate A C i s 0 = s := rfl

theorem iterate_succ {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V) (k : ℕ) :
    iterate A C i s (k+1) = orderedCovariantTensor C i (iterate A C i s k) := rfl

include hC hΓ in
theorem iterate_smooth {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iterate A C i s k) (A.domain i) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact orderedCovariantTensor_smooth C i _ _ (A.domain_open i) ih hC hΓ

include hC hΓ hH hskew hparallel in
theorem iterate_map {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (k : ℕ) (z : A.Model) (hz : z ∈ A.domain i) :
    iterate A C i (mapTensor A H s) k z = mapTensor A H (iterate A C i s k) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have he : iterate A C i (mapTensor A H s) k =ᶠ[𝓝 z]
        mapTensor A H (iterate A C i s k) := by
      filter_upwards [(A.domain_open i).mem_nhds hz] with y hy
      exact ih y hy
    rw [iterate_succ,orderedCovariantTensor_congr_germ C i _ _ z (ih z hz) he]
    apply ContinuousMultilinearMap.ext
    intro a
    exact covariant_tensor A C i H hH hskew hparallel (iterate A C i s k)
      (iterate_smooth A C i hC hΓ s hs k) z hz a

variable (g : NativeMetricData A)

theorem ordered_contract (P : V →L[ℝ] V) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    {q : ℕ} (T : NativeOrdered A.dimension q V) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeOrderedPairing (V := fun _ => V) g i z
        (P.compContinuousMultilinearMap T) (P.compContinuousMultilinearMap T) ≤
      nativeOrderedPairing (V := fun _ => V) g i z T T := by
  rw [← nativeOrderedEnergy_eq_intrinsic g i z hz,← nativeOrderedEnergy_eq_intrinsic g i z hz]
  apply Finset.sum_le_sum
  intro a _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hP _)

theorem ordered_selfAdjoint (P : V →L[ℝ] V)
    (hP : ∀ v w, inner ℝ (P v) w = inner ℝ v (P w))
    {q : ℕ} (T U : NativeOrdered A.dimension q V) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeOrderedPairing (V := fun _ => V) g i z (P.compContinuousMultilinearMap T) U =
      nativeOrderedPairing (V := fun _ => V) g i z T (P.compContinuousMultilinearMap U) := by
  let e := Geometry.GG37.nativeMetricFrame A g i z
  have he := Geometry.GG37.nativeMetricFrame_orthonormal A g i z hz
  rw [← pairing_in_any_actual_orthonormalFrame g i z e he,
    ← pairing_in_any_actual_orthonormalFrame g i z e he]
  apply Finset.sum_congr rfl
  intro a _
  exact hP _ _

include hC hΓ hH hskew hparallel in
theorem iterate_energy_le {q : ℕ} (s : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (k : ℕ) (z : A.Model) (hz : z ∈ A.domain i)
    (hunit : ‖H z‖ = 1) :
    nativeOrderedPairing (V := fun _ => V) g i z
      (iterate A C i (mapTensor A H s) k z) (iterate A C i (mapTensor A H s) k z) ≤
      nativeOrderedPairing (V := fun _ => V) g i z (iterate A C i s k z) (iterate A C i s k z) := by
  rw [iterate_map A C i hC hΓ H hH hskew hparallel s hs k z hz]
  exact ordered_contract A i g (ParallelRootProjection.value (H z))
    (ParallelRootProjection.norm_le (H z) hunit) (iterate A C i s k z) z hz

include hC hΓ hH hskew hparallel in
theorem iterate_selfAdjoint {q : ℕ} (s t : A.Model → NativeOrdered A.dimension q V)
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (k : ℕ) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeOrderedPairing (V := fun _ => V) g i z
      (iterate A C i (mapTensor A H s) k z) (iterate A C i t k z) =
      nativeOrderedPairing (V := fun _ => V) g i z
        (iterate A C i s k z) (iterate A C i (mapTensor A H t) k z) := by
  rw [iterate_map A C i hC hΓ H hH hskew hparallel s hs k z hz,
    iterate_map A C i hC hΓ H hH hskew hparallel t ht k z hz]
  exact ordered_selfAdjoint A i g (ParallelRootProjection.value (H z))
    (ParallelRootProjection.selfAdjoint (H z)) (iterate A C i s k z) (iterate A C i t k z) z hz

#print axioms iterate
#print axioms iterate_smooth
#print axioms iterate_map
#print axioms ordered_contract
#print axioms ordered_selfAdjoint
#print axioms iterate_energy_le
#print axioms iterate_selfAdjoint
end P053.NativeParallelRootIterates
