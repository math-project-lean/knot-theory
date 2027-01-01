import P053E28NativeReconstruction

/-! The same partition action on I01's genuine scalar plus self-dual
target. Self-duality is preserved by the actual linear Hodge star. -/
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
  (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)

def nativeHodgeScalar (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i)) :
    ActualNativeCores.SelfDual A V B Ra H →ₗ[ℝ]
      ActualNativeCores.SelfDual A V B Ra H where
  toFun s := ⟨nativeScalar A (fun i => NativeAlternating A.dimension 2 (V i))
    Ra.toNativeLinearTransport rho hrho s.val, by
      intro i z hz
      change H.star i z (rho (A.projection i z) • s.val.val i z) =
        rho (A.projection i z) • s.val.val i z
      rw [map_smul, s.property i z hz]⟩
  map_add' := by
    intro s t
    apply Subtype.ext
    exact (nativeScalar A _ Ra.toNativeLinearTransport rho hrho).map_add s.val t.val
  map_smul' := by
    intro c s
    apply Subtype.ext
    exact (nativeScalar A _ Ra.toNativeLinearTransport rho hrho).map_smul c s.val

@[simp] theorem nativeHodgeScalar_value (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (s : ActualNativeCores.SelfDual A V B Ra H) :
    (nativeHodgeScalar A V B Ra H rho hrho s).val =
      nativeScalar A (fun i => NativeAlternating A.dimension 2 (V i))
        Ra.toNativeLinearTransport rho hrho s.val := rfl

variable (R0 : NativeOrderedTensorData A V B 0)

/-- The first component remains the actual scalar core, and the second
remains the actual alternating Hodge-fixed core. -/
def nativeTargetScalar (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i)) :
    ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ]
      ActualNativeCores.Target A V B Ra H R0 :=
  (nativeScalar A (fun i => NativeOrdered A.dimension 0 (V i))
    R0.toNativeLinearTransport rho hrho).prodMap (nativeHodgeScalar A V B Ra H rho hrho)

variable {ι : Type w} [Fintype ι] (rho : ι → M → ℝ)
  (hrho : ∀ a i, ContDiffOn ℝ ∞ (fun z => rho a (A.projection i z)) (A.domain i))

/-- The original supplied square partition is used literally on both
components of the genuine target. -/
theorem native_target_partition_reconstruction
    (s : ActualNativeCores.Target A V B Ra H R0) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K →
      s.1.val i z = 0 ∧ s.2.val.val i z = 0)
    (hsquare : ∀ x ∈ K, ∑ a, rho a x ^ 2 = 1) :
    ∑ a, nativeTargetScalar A V B Ra H R0 (rho a) (hrho a)
      (nativeTargetScalar A V B Ra H R0 (rho a) (hrho a) s) = s := by
  apply Prod.ext
  · change (LinearMap.fst ℝ (ActualNativeCores.Scalar A V B R0)
      (ActualNativeCores.SelfDual A V B Ra H))
      (∑ a, nativeTargetScalar A V B Ra H R0 (rho a) (hrho a)
        (nativeTargetScalar A V B Ra H R0 (rho a) (hrho a) s)) = s.1
    rw [map_sum]
    change (∑ a, nativeScalar A _ R0.toNativeLinearTransport (rho a) (hrho a)
      (nativeScalar A _ R0.toNativeLinearTransport (rho a) (hrho a) s.1)) = s.1
    exact native_partition_reconstruction A _ R0.toNativeLinearTransport rho hrho
      s.1 K (fun i z hz hK => (hsK i z hz hK).1) hsquare
  · change (LinearMap.snd ℝ (ActualNativeCores.Scalar A V B R0)
      (ActualNativeCores.SelfDual A V B Ra H))
      (∑ a, nativeTargetScalar A V B Ra H R0 (rho a) (hrho a)
        (nativeTargetScalar A V B Ra H R0 (rho a) (hrho a) s)) = s.2
    rw [map_sum]
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    change (∑ a, nativeScalar A _ Ra.toNativeLinearTransport (rho a) (hrho a)
      (nativeScalar A _ Ra.toNativeLinearTransport (rho a) (hrho a) s.2.val)) = s.2.val
    exact native_partition_reconstruction A _ Ra.toNativeLinearTransport rho hrho
      s.2.val K (fun i z hz hK => (hsK i z hz hK).2) hsquare

theorem native_target_distribution_partition {G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (T : ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] G)
    (s : ActualNativeCores.Target A V B Ra H R0) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K →
      s.1.val i z = 0 ∧ s.2.val.val i z = 0)
    (hsquare : ∀ x ∈ K, ∑ a, rho a x ^ 2 = 1) :
    ∑ a, T (nativeTargetScalar A V B Ra H R0 (rho a) (hrho a)
      (nativeTargetScalar A V B Ra H R0 (rho a) (hrho a) s)) = T s := by
  rw [← map_sum,
    native_target_partition_reconstruction A V B Ra H R0 rho hrho s K hsK hsquare]

def nativeTargetSquare (a : ι) :
    ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ]
      ActualNativeCores.Target A V B Ra H R0 :=
  nativeTargetScalar A V B Ra H R0 (squareNormalize rho a)
    (native_square_smooth A rho hrho a)

theorem native_target_square_reconstruction
    (s : ActualNativeCores.Target A V B Ra H R0)
    (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K →
      s.1.val i z = 0 ∧ s.2.val.val i z = 0)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) :
    ∑ a, nativeTargetSquare A V B Ra H R0 rho hrho a
      (nativeTargetSquare A V B Ra H R0 rho hrho a s) = s := by
  apply Prod.ext
  · change (LinearMap.fst ℝ (ActualNativeCores.Scalar A V B R0)
      (ActualNativeCores.SelfDual A V B Ra H))
      (∑ a, nativeTargetSquare A V B Ra H R0 rho hrho a
        (nativeTargetSquare A V B Ra H R0 rho hrho a s)) = s.1
    rw [map_sum]
    change (∑ a, nativeSquareScalar A _ R0.toNativeLinearTransport rho hrho a
        (nativeSquareScalar A _ R0.toNativeLinearTransport rho hrho a s.1)) = s.1
    exact native_square_reconstruction A _ R0.toNativeLinearTransport rho hrho
      s.1 K (fun i z hz hK => (hsK i z hz hK).1) hone
  · change (LinearMap.snd ℝ (ActualNativeCores.Scalar A V B R0)
      (ActualNativeCores.SelfDual A V B Ra H))
      (∑ a, nativeTargetSquare A V B Ra H R0 rho hrho a
        (nativeTargetSquare A V B Ra H R0 rho hrho a s)) = s.2
    rw [map_sum]
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    change (∑ a, nativeSquareScalar A _ Ra.toNativeLinearTransport rho hrho a
      (nativeSquareScalar A _ Ra.toNativeLinearTransport rho hrho a s.2.val)) = s.2.val
    exact native_square_reconstruction A _ Ra.toNativeLinearTransport rho hrho
      s.2.val K (fun i z hz hK => (hsK i z hz hK).2) hone

/-- Distribution reconstruction on the genuine target, in its unchanged
test pairing; no ambient ordered target replaces the Hodge-fixed carrier. -/
theorem native_target_distribution_reconstruction {G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (T : ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] G)
    (s : ActualNativeCores.Target A V B Ra H R0) (K : Set M)
    (hsK : ∀ i z, z ∈ A.domain i → A.projection i z ∉ K →
      s.1.val i z = 0 ∧ s.2.val.val i z = 0)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) :
    ∑ a, T (nativeTargetSquare A V B Ra H R0 rho hrho a
      (nativeTargetSquare A V B Ra H R0 rho hrho a s)) = T s := by
  rw [← map_sum, native_target_square_reconstruction A V B Ra H R0 rho hrho s K hsK hone]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
