import KnotHolonomy.ContractRevision20261021.ScalarNativeJets
import KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
import KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

/-!
UNVERIFIED DRAFT. Naturality of the literal scalar native jets under an
actual local metric isometry. Both jets are computed from their same scalar
input and the actual trivial real connection; no derivative family is an
input. The metric and derivative hypotheses below belong to this geometric
lemma. They must be supplied by the original exact end metric before this
lemma can establish a bound for every original regular weight.

The source and target Levi-Civita corrections use one shared family of
target fields and its genuine pullback, with all tangent slots retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarJetNaturality
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
open KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues
open ScalarNativeJets

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [T2Space N]
  (g : SmoothMetric (n := n) M) (h : SmoothMetric (n := n) N)
  (f : M → N) (U : Set M) (hU : IsOpen U)
  (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f U)
  (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
  (hmetric : ∀ x ∈ U, ∀ v w, g.tensor x v w =
    h.tensor (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w))

include hU hf hi hmetric

/-- Pullback compatibility is propagated by the genuine covariant
derivative, including every tangent correction. -/
theorem scalarCovariantTensor_pullback {p : ℕ}
    (P : Tensor (n := n) (V := Bundle.Trivial M ℝ) p)
    (T : Tensor (n := n) (V := Bundle.Trivial N ℝ) p)
    (hP : SmoothTensor ℝ P) (hT : SmoothTensor ℝ T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 n) x,
      P x v = T (f x) (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j)))
    (x : M) (hx : x ∈ U)
    (v : Fin (p+1) → TangentSpace (𝓡 n) x) :
    nativeCovariantTensor ℝ g scalarConnection P hP x v =
      nativeCovariantTensor ℝ h scalarConnection T hT (f x)
        (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j)) := by
  have hfx := hf.contMDiffAt (hU.mem_nhds hx)
  have hix := hi x hx
  have hig : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible :=
    Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => hi y hy)
  have hmg : ∀ᶠ y in 𝓝 x, ∀ a b, g.tensor y a b =
      h.tensor (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b) :=
    Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => hmetric y hy)
  obtain ⟨X,hXs,hXvalue⟩ := exists_globalSmoothTangentValues (f x)
    (fun j : Fin (p+1) => mfderiv (𝓡 n) (𝓡 n) f x (v j))
  let Y : Fin (p+1) → VectorField (n := n) (M := M) :=
    fun j => _root_.VectorField.mpullback (𝓡 n) (𝓡 n) f (X j)
  have hYvalue (j : Fin (p+1)) : Y j x = v j := by
    change (mfderiv (𝓡 n) (𝓡 n) f x).inverse (X j (f x)) = v j
    rw [hXvalue j]
    exact hix.inverse_apply_self (v j)
  have hYs (j : Fin (p+1)) :
      ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
        (fun y => (⟨y,Y j y⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) x :=
    (hXs j (f x)).mpullback_vectorField_preimage hfx hix (by simp)
  let u : N → ℝ := fun y => T y (fun j : Fin p => X j.succ y)
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ u :=
    (contMDiff_trivial_section_iff (𝓡 n) ℝ u).mp
      (smoothTensor_contraction_contMDiff ℝ T hT
        (fun j : Fin p => X j.succ) (fun j => hXs j.succ))
  have he : (fun y => P y (fun j : Fin p => Y j.succ y)) =ᶠ[𝓝 x] u ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [heq y hy]
    apply congrArg (T (f y))
    funext j
    exact (hi y hy).self_apply_inverse (X j.succ (f y))
  have hd : scalarConnection (fun y => P y (fun j : Fin p => Y j.succ y))
      x (Y 0 x) = scalarConnection u (f x) (X 0 (f x)) := by
    have hed := he.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ,ℝ))
    change mvfderiv (𝓡 n) (fun y => P y (fun j : Fin p => Y j.succ y))
        x (Y 0 x) = mvfderiv (𝓡 n) u (f x) (X 0 (f x))
    have hder : mvfderiv (𝓡 n) (fun y => P y (fun j : Fin p => Y j.succ y)) x =
        mvfderiv (𝓡 n) (u ∘ f) x := by
      apply ContinuousLinearMap.ext
      intro a
      exact congrArg (fun L => L a) hed
    rw [hder,mvfderiv_comp_apply x ((hu (f x)).mdifferentiableAt (by simp))
      (hfx.mdifferentiableAt (by simp))]
    exact congrArg (mvfderiv (𝓡 n) u (f x))
      (hix.self_apply_inverse (X 0 (f x)))
  have hcorr (slot : Fin p) :
      P x (Function.update (fun j : Fin p => Y j.succ x) slot
        (leviCivitaFormula g (Y slot.succ) (Y 0) x)) =
      T (f x) (Function.update (fun j : Fin p => X j.succ (f x)) slot
        (leviCivitaFormula h (X slot.succ) (X 0) (f x))) := by
    rw [heq x hx]
    apply congrArg (T (f x))
    funext j
    by_cases hj : j = slot
    · subst j
      simp only [Function.update_self]
      exact nativeLeviCivita_mpullback g h f x hfx hig hmg (X 0)
        (X slot.succ) (hXs 0 (f x)) (hXs slot.succ (f x))
    · simp only [Function.update_of_ne hj]
      exact hix.self_apply_inverse (X j.succ (f x))
  have hp := nativeCovariantTensor_on_differentiable_fields ℝ g
    scalarConnection P hP Y x (fun j => (hYs j).mdifferentiableAt (by simp))
  have ht := nativeCovariantTensor_on_differentiable_fields ℝ h
    scalarConnection T hT X (f x)
    (fun j => (hXs j (f x)).mdifferentiableAt (by simp))
  rw [nativeCovariantStep_eq_action] at hp ht
  change nativeCovariantTensor ℝ g scalarConnection P hP x (fun j => Y j x) =
    scalarConnection (fun y => P y (fun j : Fin p => Y j.succ y)) x (Y 0 x) -
      ∑ slot : Fin p, P x (Function.update (fun j : Fin p => Y j.succ x) slot
        (leviCivitaFormula g (Y slot.succ) (Y 0) x)) at hp
  change nativeCovariantTensor ℝ h scalarConnection T hT (f x) (fun j => X j (f x)) =
    scalarConnection u (f x) (X 0 (f x)) -
      ∑ slot : Fin p, T (f x) (Function.update (fun j : Fin p => X j.succ (f x)) slot
        (leviCivitaFormula h (X slot.succ) (X 0) (f x))) at ht
  have hyv : (fun j => Y j x) = v := funext hYvalue
  have hxv : (fun j => X j (f x)) =
      (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j)) := funext hXvalue
  rw [hyv] at hp
  rw [hxv] at ht
  rw [hp,ht,hd]
  congr 1
  exact Finset.sum_congr rfl (fun slot _ => hcorr slot)

/-- Every finite native scalar derivative of the same input commutes with
the actual local isometry. Higher derivatives are conclusions, not input
lift hypotheses. -/
theorem scalarJet_pullback
    (phi : M → ℝ) (psi : N → ℝ)
    (hphi : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ phi)
    (hpsi : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ psi)
    (heq : ∀ x ∈ U, phi x = psi (f x)) (j : ℕ) :
    ∀ (x : M) (hx : x ∈ U) (v : Fin (tensorRank 0 j) → TangentSpace (𝓡 n) x),
      (scalarJet g phi hphi j).val x v =
        (scalarJet h psi hpsi j).val (f x)
          (fun i => mfderiv (𝓡 n) (𝓡 n) f x (v i)) := by
  induction j with
  | zero =>
      intro x hx v
      change (scalarTensor phi x) (fun i : Fin 0 => v i) =
        (scalarTensor psi (f x))
          (fun i : Fin 0 => mfderiv (𝓡 n) (𝓡 n) f x (v i))
      simpa only [scalarTensor_apply] using heq x hx
  | succ j ih =>
      intro x hx v
      exact scalarCovariantTensor_pullback g h f U hU hf hi hmetric
        (scalarJet g phi hphi j).val (scalarJet h psi hpsi j).val
        (scalarJet g phi hphi j).property (scalarJet h psi hpsi j).property
        ih x hx v

#print axioms scalarCovariantTensor_pullback
#print axioms scalarJet_pullback

end KnotHolonomy.ContractRevision20261021.ScalarJetNaturality
