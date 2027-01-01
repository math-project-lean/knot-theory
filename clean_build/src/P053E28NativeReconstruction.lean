import P053E28SquareNormalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01

/-! The finite square partition acts on the unchanged full native test core.
The action is constructed from the actual scalar pullbacks. It preserves every
deck equation, every overlap equation, and the test's original compact support.
The distribution statement is evaluation on this same test carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
universe u v w
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F)

/-- Scalar multiplication on I01's literal full-native compact core.
No replacement frame, section carrier, or compact support is introduced. -/
def nativeScalarCore (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (s : NativeCompactCore.Core A F R) : NativeCompactCore.Core A F R := by
  refine ⟨(fun i z => rho (A.projection i z) • s.val i z),
    (fun i => (hrho i).smul (NativeCompactCore.core_smooth s i)), ?_, ?_, ?_⟩
  · constructor
    · intro i g z hz
      change rho (A.projection i (A.deck i g z)) • s.val i (A.deck i g z) =
        R.deck i g z (rho (A.projection i z) • s.val i z)
      rw [map_smul, A.deck_projection i g z hz,
        (NativeCompactCore.core_compatible s).1 i g z hz]
    · intro a z hz
      change rho (A.projection (A.targetChart a) (A.arrow a z)) •
        s.val (A.targetChart a) (A.arrow a z) =
        R.overlap a z (rho (A.projection (A.sourceChart a) z) • s.val (A.sourceChart a) z)
      rw [map_smul, A.arrow_projection a z hz,
        (NativeCompactCore.core_compatible s).2 a z hz]
  · obtain ⟨K,hK,hKs⟩ := NativeCompactCore.core_compactlySupported s
    refine ⟨K,hK,?_⟩
    intro i z hz hKz
    change rho (A.projection i z) • s.val i z = 0
    rw [hKs i z hz hKz, smul_zero]
  · intro i z hz
    change rho (A.projection i z) • s.val i z = 0
    rw [s.property.2.2.2 i z hz, smul_zero]

@[simp] theorem nativeScalarCore_apply (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (s : NativeCompactCore.Core A F R) (i : A.Chart) (z : A.Model) :
    (nativeScalarCore A F R rho hrho s).val i z =
      rho (A.projection i z) • s.val i z := rfl

def nativeScalar (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i)) :
    NativeCompactCore.Core A F R →ₗ[ℝ] NativeCompactCore.Core A F R where
  toFun := nativeScalarCore A F R rho hrho
  map_add' := by
    intro s t
    apply NativeCompactCore.ext
    intro i z
    simp only [nativeScalarCore_apply, NativeCompactCore.add_apply, smul_add]
  map_smul' := by
    intro c s
    apply NativeCompactCore.ext
    intro i z
    simp only [nativeScalarCore_apply, NativeCompactCore.smul_apply, smul_smul,
      RingHom.id_apply]
    rw [mul_comm]

@[simp] theorem nativeScalar_apply (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (s : NativeCompactCore.Core A F R) (i : A.Chart) (z : A.Model) :
    (nativeScalar A F R rho hrho s).val i z =
      rho (A.projection i z) • s.val i z :=
  nativeScalarCore_apply A F R rho hrho s i z

variable {ι : Type w} [Fintype ι] (rho : ι → M → ℝ)
  (hrho : ∀ a i, ContDiffOn ℝ ∞ (fun z => rho a (A.projection i z)) (A.domain i))

/-- A proved square partition acts directly, without renormalizing any
of the original scalar profiles supplied by GC10/GG39b. -/
theorem native_partition_reconstruction
    (s : NativeCompactCore.Core A F R) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K → s.val i z = 0)
    (hsquare : ∀ x ∈ K, ∑ a, rho a x ^ 2 = 1) :
    ∑ a, nativeScalar A F R (rho a) (hrho a)
      (nativeScalar A F R (rho a) (hrho a) s) = s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  simp only [Submodule.coe_sum, Finset.sum_apply, nativeScalar_apply, smul_smul, ← pow_two]
  by_cases hp : A.projection i z ∈ K
  · rw [← Finset.sum_smul, hsquare _ hp, one_smul]
  · simp only [hsK i z hz hp, smul_zero, Finset.sum_const_zero]

theorem native_distribution_partition {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core A F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core A F R) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K → s.val i z = 0)
    (hsquare : ∀ x ∈ K, ∑ a, rho a x ^ 2 = 1) :
    ∑ a, T (nativeScalar A F R (rho a) (hrho a)
      (nativeScalar A F R (rho a) (hrho a) s)) = T s := by
  rw [← map_sum, native_partition_reconstruction A F R rho hrho s K hsK hsquare]

theorem native_guard_absorbs
    (eta chi : M → ℝ)
    (heta : ∀ i, ContDiffOn ℝ ∞ (fun z => eta (A.projection i z)) (A.domain i))
    (hchi : ∀ i, ContDiffOn ℝ ∞ (fun z => chi (A.projection i z)) (A.domain i))
    (hone : ∀ x ∈ tsupport chi, eta x = 1)
    (s : NativeCompactCore.Core A F R) :
    nativeScalar A F R eta heta (nativeScalar A F R chi hchi s) =
      nativeScalar A F R chi hchi s := by
  apply NativeCompactCore.ext
  intro i z
  simp only [nativeScalar_apply]
  by_cases hz : chi (A.projection i z) = 0
  · simp [hz]
  · rw [hone _ (subset_tsupport _ hz), one_smul]

include hrho in
theorem native_square_smooth (a : ι) (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => squareNormalize rho a (A.projection i z)) (A.domain i) :=
  squareNormalize_smooth (fun b z => rho b (A.projection i z)) (fun b => hrho b i) a

def nativeSquareScalar (a : ι) :
    NativeCompactCore.Core A F R →ₗ[ℝ] NativeCompactCore.Core A F R :=
  nativeScalar A F R (squareNormalize rho a) (native_square_smooth A rho hrho a)

@[simp] theorem nativeSquareScalar_apply (a : ι)
    (s : NativeCompactCore.Core A F R) (i : A.Chart) (z : A.Model) :
    (nativeSquareScalar A F R rho hrho a s).val i z =
      squareNormalize rho a (A.projection i z) • s.val i z :=
  nativeScalar_apply A F R _ _ s i z

/-- The actual compactly supported native test is reconstructed in its
own carrier. The partition only has to equal one on its original support. -/
theorem native_square_reconstruction
    (s : NativeCompactCore.Core A F R) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K → s.val i z = 0)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) :
    ∑ a, nativeSquareScalar A F R rho hrho a
      (nativeSquareScalar A F R rho hrho a s) = s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  simp only [Submodule.coe_sum, Finset.sum_apply, nativeSquareScalar_apply,
    smul_smul, ← pow_two]
  by_cases hp : A.projection i z ∈ K
  · rw [← Finset.sum_smul, squareNormalize_square_sum rho _ (hone _ hp), one_smul]
  · simp only [hsK i z hz hp, smul_zero, Finset.sum_const_zero]

/-- The finite partition reconstructs a distribution by acting on exactly
the same full-native tests, including all axis fibres and overlap laws. -/
theorem native_distribution_reconstruction {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core A F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core A F R) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K → s.val i z = 0)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) :
    ∑ a, T (nativeSquareScalar A F R rho hrho a
      (nativeSquareScalar A F R rho hrho a s)) = T s := by
  rw [← map_sum, native_square_reconstruction A F R rho hrho s K hsK hone]

/-- The global formula has no support premise when GC10 supplies unity
on the actual compact space. -/
theorem native_distribution_reconstruction_global {G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core A F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core A F R)
    (hone : ∀ x, ∑ a, rho a x = 1) :
    ∑ a, T (nativeSquareScalar A F R rho hrho a
      (nativeSquareScalar A F R rho hrho a s)) = T s :=
  native_distribution_reconstruction A F R rho hrho T s univ
    (fun _ _ _ h => False.elim (h (mem_univ _))) (fun x _ => hone x)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
