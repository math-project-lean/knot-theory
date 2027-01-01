import KnotHolonomy.ContractRevision20261021.ScalarJetNaturality
import KnotHolonomy.ContractRevision20261021.ScalarJetAlgebra
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm

/-!
UNVERIFIED DRAFT. Intrinsic scalar-jet norm naturality under the genuine
metric differential. Only pointwise scalar identities from the old metric
norm are used. No old vector-valued measurability, eLpNorm, or old/new carrier
equivalence is inferred from equality of norms.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open ScalarNativeJets ScalarJetNaturality ScalarJetAlgebra

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]
  [SecondCountableTopology M] [SecondCountableTopology N]
  (g : SmoothMetric (n := 4) M) (h : SmoothMetric (n := 4) N)

/-- The same actual scalar tensor and the same metric pullback map are
used in every covariant slot. The genuine inverse Gram identities give
norm equality in every finite rank. -/
theorem scalarTensorNorm_pullback {p : ℕ}
    (P : Tensor (n := 4) (V := Bundle.Trivial M ℝ) p)
    (T : Tensor (n := 4) (V := Bundle.Trivial N ℝ) p)
    (x : M) (y : N) (L : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) y)
    (hmetric : ∀ v w, g.tensor x v w = h.tensor y (L v) (L w))
    (heq : ∀ v : Fin p → TangentSpace (𝓡 4) x, P x v = T y (fun j => L (v j))) :
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ℝ g scalarBasis (fun _ => 1) P x‖ =
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ℝ h scalarBasis (fun _ => 1) T y‖ := by
  have hL : Bijective L := actualMetricPullback_bijective_of_positive h y L.toLinearMap
    (by
      intro v hv
      exact lt_of_lt_of_eq (g.positive x v hv) (hmetric v v))
  have hsource := actualWeightedTensor_norm_sq_of_pullback g x ℝ scalarBasis P
    (LinearMap.id : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) x)
    Function.bijective_id (LinearIsometryEquiv.refl ℝ ℝ) (P x) (fun _ => rfl)
  have htarget := actualWeightedTensor_norm_sq_of_pullback h y ℝ scalarBasis T
    L.toLinearMap hL (LinearIsometryEquiv.refl ℝ ℝ) (P x) heq
  have hGram : actualTangentPullbackGram g x
      (LinearMap.id : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) x) =
      actualTangentPullbackGram h y L.toLinearMap := by
    ext i j
    exact hmetric _ _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original,
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original,
    hsource,htarget,hGram]

variable [T2Space M] [T2Space N]

theorem scalarJetNorm_pullback
    (f : M → N) (U : Set M) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 4) (𝓡 4) f x).IsInvertible)
    (hmetric : ∀ x ∈ U, ∀ v w, g.tensor x v w =
      h.tensor (f x) (mfderiv (𝓡 4) (𝓡 4) f x v)
        (mfderiv (𝓡 4) (𝓡 4) f x w))
    (phi : M → ℝ) (psi : N → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (hpsi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi)
    (heq : ∀ x ∈ U, phi x = psi (f x)) (j : ℕ) (x : M) (hx : x ∈ U) :
    scalarJetNorm g phi hphi j x = scalarJetNorm h psi hpsi j (f x) :=
  scalarTensorNorm_pullback g h (scalarJet g phi hphi j).val
    (scalarJet h psi hpsi j).val x (f x) (mfderiv (𝓡 4) (𝓡 4) f x)
    (hmetric x hx)
    (scalarJet_pullback g h f U hU hf hi hmetric phi psi hphi hpsi heq j x hx)

/-- Scalar multiplication scales the actual intrinsic jet norm. -/
theorem scalarJetNorm_const_mul (c : ℝ) (phi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi) (j : ℕ) (x : M) :
    scalarJetNorm g (fun q => c*phi q) (contMDiff_const.mul hphi) j x =
      |c| * scalarJetNorm g phi hphi j x := by
  have heq : (scalarJet g (fun q => c*phi q) (contMDiff_const.mul hphi) j).val =
      c • (scalarJet g phi hphi j).val :=
    funext (scalarJet_const_mul g c phi hphi j)
  unfold scalarJetNorm
  rw [heq,TensorReconstruction.weightedTensor_smul]
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]

#print axioms scalarTensorNorm_pullback
#print axioms scalarJetNorm_pullback
#print axioms scalarJetNorm_const_mul

end KnotHolonomy.ContractRevision20261021.ScalarJetNormNaturality
