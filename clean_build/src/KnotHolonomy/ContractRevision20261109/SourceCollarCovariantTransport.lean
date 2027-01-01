import KnotHolonomy.ContractRevision20261020.NativeSmoothTensorJet
import KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
import KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

/-!
Local transport of the actual covariant tensors on two different manifolds.
The geometric input is a local metric isometry and a fibre map preserving
the first covariant derivative of smooth sections.  Every tensor correction
and every finite original jet are conclusions.  No Sobolev transport, norm
estimate, cap model, or cap matching data are supplied by this module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceCollarCovariantTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeLeviCivitaPullback
open KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [T2Space N]
  (F H : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace H W)] [FiberBundle H W] [VectorBundle ℝ H W]
  [ContMDiffVectorBundle ∞ H W (𝓡 n)]
  (g : SmoothMetric (n := n) M) (h : SmoothMetric (n := n) N)
  (A : CovariantDerivative (𝓡 n) F V)
  (B : CovariantDerivative (𝓡 n) H W)
  (f : M → N) (U : Set M)
  (L : ∀ x, W (f x) →L[ℝ] V x)

/-- First-order parallelness of the actual fibre map, stated on local
germs of smooth sections.  It asserts no higher jet or completion bound. -/
def ConnectionPreservingOn : Prop :=
  ∀ (s : ∀ x, V x) (t : ∀ y, W y),
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,H)) ∞
      (fun y => (⟨y,t y⟩ : TotalSpace H W)) →
    ∀ x ∈ U,
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F))
        (fun y => (⟨y,s y⟩ : TotalSpace F V)) x →
      (∀ᶠ y in 𝓝 x, s y = L y (t (f y))) →
      ∀ v : TangentSpace (𝓡 n) x,
        A s x v = L x (B t (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))

variable (hU : IsOpen U) (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f U)
  (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
  (hmetric : ∀ x ∈ U, ∀ v w, g.tensor x v w =
    h.tensor (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w))
  (hconnection : ConnectionPreservingOn F H A B f U L)

include hU hf hi hmetric hconnection in
/-- One actual tensor derivative commutes with local parallel isometry.
The Levi-Civita corrections in all slots are proved from the metric. -/
theorem covariantTensor_pullback {p : ℕ}
    (P : Tensor (n := n) (V := V) p) (T : Tensor (n := n) (V := W) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor H T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 n) x,
      P x v = L x (T (f x) (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j))))
    (x : M) (hx : x ∈ U) (v : Fin (p+1) → TangentSpace (𝓡 n) x) :
    nativeCovariantTensor F g A P hP x v =
      L x (nativeCovariantTensor H h B T hT (f x)
        (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j))) := by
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
  let t : ∀ y, W y := fun y => T y (fun j : Fin p => X j.succ y)
  have htSmooth : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,H)) ∞
      (fun y => (⟨y,t y⟩ : TotalSpace H W)) :=
    smoothTensor_contraction_contMDiff H T hT
      (fun j : Fin p => X j.succ) (fun j => hXs j.succ)
  have hsSmooth := smoothTensor_contraction_mdifferentiableAt F P hP x
    (fun j : Fin p => Y j.succ)
    (fun j => (hYs j.succ).mdifferentiableAt (by simp))
  have he : ∀ᶠ y in 𝓝 x,
      P y (fun j : Fin p => Y j.succ y) = L y (t (f y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [heq y hy]
    apply congrArg (L y)
    apply congrArg (T (f y))
    funext j
    exact (hi y hy).self_apply_inverse (X j.succ (f y))
  have hd : A (fun y => P y (fun j : Fin p => Y j.succ y)) x (Y 0 x) =
      L x (B t (f x) (X 0 (f x))) := by
    have hc := hconnection (fun y => P y (fun j : Fin p => Y j.succ y))
      t htSmooth x hx hsSmooth he (Y 0 x)
    rw [show mfderiv (𝓡 n) (𝓡 n) f x (Y 0 x) = X 0 (f x) from
      hix.self_apply_inverse (X 0 (f x))] at hc
    exact hc
  have hcorr (slot : Fin p) :
      P x (Function.update (fun j : Fin p => Y j.succ x) slot
        (leviCivitaFormula g (Y slot.succ) (Y 0) x)) =
      L x (T (f x) (Function.update (fun j : Fin p => X j.succ (f x)) slot
        (leviCivitaFormula h (X slot.succ) (X 0) (f x)))) := by
    rw [heq x hx]
    apply congrArg (L x)
    apply congrArg (T (f x))
    funext j
    by_cases hj : j = slot
    · subst j
      simp only [Function.update_self]
      exact nativeLeviCivita_mpullback g h f x hfx hig hmg (X 0)
        (X slot.succ) (hXs 0 (f x)) (hXs slot.succ (f x))
    · simp only [Function.update_of_ne hj]
      exact hix.self_apply_inverse (X j.succ (f x))
  have hp := nativeCovariantTensor_on_differentiable_fields F g A P hP Y x
    (fun j => (hYs j).mdifferentiableAt (by simp))
  have ht := nativeCovariantTensor_on_differentiable_fields H h B T hT X (f x)
    (fun j => (hXs j (f x)).mdifferentiableAt (by simp))
  rw [nativeCovariantStep_eq_action] at hp ht
  change nativeCovariantTensor F g A P hP x (fun j => Y j x) =
    A (fun y => P y (fun j : Fin p => Y j.succ y)) x (Y 0 x) -
      ∑ slot : Fin p, P x (Function.update (fun j : Fin p => Y j.succ x) slot
        (leviCivitaFormula g (Y slot.succ) (Y 0) x)) at hp
  change nativeCovariantTensor H h B T hT (f x) (fun j => X j (f x)) =
    B t (f x) (X 0 (f x)) -
      ∑ slot : Fin p, T (f x) (Function.update (fun j : Fin p => X j.succ (f x)) slot
        (leviCivitaFormula h (X slot.succ) (X 0) (f x))) at ht
  have hyv : (fun j => Y j x) = v := funext hYvalue
  have hxv : (fun j => X j (f x)) =
      (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j)) := funext hXvalue
  rw [hyv] at hp
  rw [hxv] at ht
  rw [hp,ht,hd,map_sub,map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun slot _ => hcorr slot)

variable {r s : ℕ} (b : Module.Basis (Fin r) ℝ F) (c : Module.Basis (Fin s) ℝ H)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hB : CovariantDerivative.ContMDiffCovariantDerivative B ∞)

include hU hf hi hmetric hconnection in
/-- A single actual transported tensor supplies all its native higher
derivatives; no family of independently chosen jets is an input. -/
theorem smoothTensorJet_pullback {p : ℕ}
    (P : Tensor (n := n) (V := V) p) (T : Tensor (n := n) (V := W) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor H T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 n) x,
      P x v = L x (T (f x) (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j))))
    (j : ℕ) :
    ∀ (x : M), x ∈ U → ∀ v : Fin (tensorRank p j) → TangentSpace (𝓡 n) x,
      (nativeSmoothTensorJet F b g A hA P hP j).val x v =
        L x ((nativeSmoothTensorJet H c h B hB T hT j).val (f x)
          (fun i => mfderiv (𝓡 n) (𝓡 n) f x (v i))) := by
  induction j with
  | zero => exact heq
  | succ j ih =>
      intro x hx v
      exact covariantTensor_pullback F H g h A B f U L hU hf hi hmetric hconnection
        (nativeSmoothTensorJet F b g A hA P hP j).val
        (nativeSmoothTensorJet H c h B hB T hT j).val
        (nativeSmoothTensorJet F b g A hA P hP j).property
        (nativeSmoothTensorJet H c h B hB T hT j).property ih x hx v

include hU hf hi hmetric hconnection b c hA hB in
/-- Equality of the literal original jetAt values on every actual tangent
slot.  This is the bridge used by original covariant Sobolev norms. -/
theorem originalJet_pullback {p : ℕ}
    (P : Tensor (n := n) (V := V) p) (T : Tensor (n := n) (V := W) p)
    (hP : SmoothTensor F P) (hT : SmoothTensor H T)
    (heq : ∀ x ∈ U, ∀ v : Fin p → TangentSpace (𝓡 n) x,
      P x v = L x (T (f x) (fun j => mfderiv (𝓡 n) (𝓡 n) f x (v j))))
    (j : ℕ) (x : M) (hx : x ∈ U)
    (v : Fin (tensorRank p j) → TangentSpace (𝓡 n) x) :
    jetAt F g A P j x v = L x (jetAt H h B T j (f x)
      (fun i => mfderiv (𝓡 n) (𝓡 n) f x (v i))) := by
  rw [← nativeSmoothTensorJet_eq_jetAt F b g A hA P hP j,
    ← nativeSmoothTensorJet_eq_jetAt H c h B hB T hT j]
  exact smoothTensorJet_pullback F H g h A B f U L hU hf hi hmetric hconnection
    b c hA hB P T hP hT heq j x hx v

end KnotHolonomy.ContractRevision20261109.SourceCollarCovariantTransport
