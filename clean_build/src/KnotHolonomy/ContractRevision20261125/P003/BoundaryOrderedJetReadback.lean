import KnotHolonomy.ContractRevision20261125.P003.BoundaryOriginalJetRanks
import KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedMovingSlots

/-!
Induction from primitive scalar-connection and Levi-Civita coordinate
readbacks to every original ordered covariant jet. The native iteration is
proved equal to CovariantSobolev.iteratedCovariantJet in OriginalJetRanks;
the local tensors below are the adopted I02.orderedCovariantTensorJet.
No higher-jet regularity, jet equality, norm bound or integrability is an
input. Local smoothness is derived at every step from the two primitive
connections. The geometric hypotheses are internal supplier interfaces,
to be instantiated from the same actual S/hS and actual full atlas.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetReadback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets BoundaryOriginalJetRanks BoundaryOrderedMovingSlots

universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev SmoothVectorOn (V : Set M) (X : VectorField (n := n) (M := M)) : Prop :=
  ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
    (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 n) M)) V

/-- Only smoothness of the initial tensor and the two original primitive
connections is needed for every moving-field native contraction. -/
theorem nativeJet_smoothOn (g : SmoothMetric (n := n) M)
    (Aconn : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    {p : ℕ} (a : Tensor (n := n) (V := fun _ : M => H) p) (V : Set M)
    (hbase : ∀ X : Fin p → VectorField (n := n) (M := M),
      (∀ j, SmoothVectorOn V (X j)) →
        ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (fun q => a q (fun j => X j q)) V)
    (hscalar : ∀ (f : M → H) (X : VectorField (n := n) (M := M)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ f V → SmoothVectorOn V X →
        ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (fun q => Aconn f q (X q)) V)
    (hLC : ∀ Y X : VectorField (n := n) (M := M),
      SmoothVectorOn V Y → SmoothVectorOn V X → SmoothVectorOn V (leviCivitaFormula g Y X))
    (k : ℕ) (X : Fin (p+k) → VectorField (n := n) (M := M))
    (hX : ∀ j, SmoothVectorOn V (X j)) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (nativeJet g Aconn a k X) V := by
  induction k with
  | zero => exact hbase X hX
  | succ k ih =>
    have htail : ∀ j, SmoothVectorOn V (Fin.tail X j) := fun j => hX j.succ
    have hupdate : ∀ j : Fin (p+k), ∀ l,
        SmoothVectorOn V
          (Function.update (Fin.tail X) j (leviCivitaFormula g (X j.succ) (X 0)) l) := by
      intro j l
      by_cases h : l = j
      · subst l
        simpa only [Function.update_self] using hLC (X j.succ) (X 0) (hX j.succ) (hX 0)
      · simpa only [Function.update_of_ne h] using htail l
    exact (hscalar _ _ (ih (Fin.tail X) htail) (hX 0)).sub
      (contMDiffOn_finsetSum (fun j _ => ih _ (hupdate j)))

variable {Base : Type w} [TopologicalSpace Base] [T2Space Base]
  {Atlas : NativeAtlasData Base}
  {B : NativeAdjointData Atlas (fun _ => H)} {p : ℕ}
  {R : NativeOrderedTensorData Atlas (fun _ => H) B p}

/-- The literal I02 tensor is the coordinate expression of the original
native jet, for every finite derivative order and every locally smooth
family of old tangent slots. All derivative slots retain their order. -/
theorem nativeJet_readback
    (g : SmoothMetric (n := n) M)
    (Aconn : CovariantDerivative (𝓡 n) H (fun _ : M => H))
    (a : Tensor (n := n) (V := fun _ : M => H) p)
    (s : NativeCompactCore.Core Atlas (fun _ => NativeOrdered Atlas.dimension p H)
      R.toNativeLinearTransport)
    (C : LocalConnectionCoefficients Atlas (fun _ => H)) (i : Atlas.Chart)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C.coefficient j) (Atlas.domain j))
    (hΓ : ∀ j, ContDiffOn ℝ ∞ (C.christoffel j) (Atlas.domain j))
    (P : Atlas.Model → M)
    (rho : (x : Atlas.Model) → TangentSpace (𝓡 n) (P x) →L[ℝ] Atlas.Model)
    (e : Atlas.Model → H →L[ℝ] H)
    (U : Set Atlas.Model) (hU : IsOpen U) (hUdomain : U ⊆ Atlas.domain i) (V : Set M)
    (hbase : ∀ X : Fin p → VectorField (n := n) (M := M),
      (∀ j, SmoothVectorOn V (X j)) →
        ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (fun q => a q (fun j => X j q)) V)
    (hscalar : ∀ (f : M → H) (X : VectorField (n := n) (M := M)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ f V → SmoothVectorOn V X →
        ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ (fun q => Aconn f q (X q)) V)
    (hLC : ∀ Y X : VectorField (n := n) (M := M),
      SmoothVectorOn V Y → SmoothVectorOn V X → SmoothVectorOn V (leviCivitaFormula g Y X))
    (hcoord : ∀ X : VectorField (n := n) (M := M), SmoothVectorOn V X →
      ∀ x ∈ U, DifferentiableAt ℝ (fun y => rho y (X (P y))) x)
    (hscalarRead : ∀ (f : M → H) (X : VectorField (n := n) (M := M)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ,H) ∞ f V → SmoothVectorOn V X → ∀ x ∈ U,
        e x (Aconn f (P x) (X (P x))) =
          fderiv ℝ (fun y => e y (f (P y))) x (rho x (X (P x))) +
            C.coefficient i x (rho x (X (P x))) (e x (f (P x))))
    (hLCRead : ∀ Y X : VectorField (n := n) (M := M),
      SmoothVectorOn V Y → SmoothVectorOn V X → ∀ x ∈ U,
        rho x (leviCivitaFormula g Y X (P x)) =
          fderiv ℝ (fun y => rho y (Y (P y))) x (rho x (X (P x))) +
            C.christoffel i x (rho x (X (P x))) (rho x (Y (P x))))
    (hzero : ∀ (x : Atlas.Model), x ∈ U →
      ∀ v : Fin p → TangentSpace (𝓡 n) (P x),
        e x (a (P x) v) = s.val i x (fun j => rho x (v j)))
    (k : ℕ) (X : Fin (p+k) → VectorField (n := n) (M := M))
    (hX : ∀ j, SmoothVectorOn V (X j)) (x : Atlas.Model) (hx : x ∈ U) :
    e x (nativeJet g Aconn a k X (P x)) =
      orderedCovariantTensorJet C s k i x (fun j => rho x (X j (P x))) := by
  induction k generalizing x with
  | zero => exact hzero x hx (fun j => X j (P x))
  | succ k ih =>
    have htail : ∀ j, SmoothVectorOn V (Fin.tail X j) := fun j => hX j.succ
    have hupdate : ∀ j : Fin (p+k), ∀ l,
        SmoothVectorOn V
          (Function.update (Fin.tail X) j (leviCivitaFormula g (X j.succ) (X 0)) l) := by
      intro j l
      by_cases h : l = j
      · subst l
        simpa only [Function.update_self] using hLC (X j.succ) (X 0) (hX j.succ) (hX 0)
      · simpa only [Function.update_of_ne h] using htail l
    have hsmooth := nativeJet_smoothOn g Aconn a V hbase hscalar hLC k (Fin.tail X) htail
    have hgerm : (fun y => e y (nativeJet g Aconn a k (Fin.tail X) (P y))) =ᶠ[𝓝 x]
        (fun y => orderedCovariantTensorJet C s k i y
          (fun j => rho y (X j.succ (P y)))) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (Fin.tail X) htail y hy
    have hsum :
        (∑ j : Fin (p+k), e x (nativeJet g Aconn a k
          (Function.update (Fin.tail X) j (leviCivitaFormula g (X j.succ) (X 0))) (P x))) =
        ∑ j : Fin (p+k), orderedCovariantTensorJet C s k i x
          (Function.update (fun l => rho x (X l.succ (P x))) j
            (fderiv ℝ (fun y => rho y (X j.succ (P y))) x (rho x (X 0 (P x))) +
              C.christoffel i x (rho x (X 0 (P x))) (rho x (X j.succ (P x))))) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih _ (hupdate j) x hx]
      congr 1
      funext l
      by_cases h : l = j
      · subst l
        simp only [Function.update_self]
        exact hLCRead _ _ (hX j.succ) (hX 0) x hx
      · simp only [Function.update_of_ne h]
        rfl
    rw [nativeJet_succ, map_sub, map_sum,
      hscalarRead _ _ hsmooth (hX 0) x hx, hgerm.fderiv_eq, hgerm.eq_of_nhds, hsum]
    have hT : DifferentiableAt ℝ (orderedCovariantTensorJet C s k i) x :=
      ((orderedCovariantTensorJet_smooth C s hC hΓ k i).contDiffAt
        ((Atlas.domain_open i).mem_nhds (hUdomain hx))).differentiableAt (by simp)
    have hm := orderedCovariantTensor_moving_slots C i (orderedCovariantTensorJet C s k i)
      (fun j y => rho y (X j.succ (P y))) x (rho x (X 0 (P x))) hT
      (fun j => hcoord (X j.succ) (hX j.succ) x hx)
    have hcons : Fin.cons (rho x (X 0 (P x))) (fun j => rho x (X j.succ (P x))) =
        (fun j => rho x (X j (P x))) := by
      funext j
      cases j using Fin.cases <;> rfl
    exact hm.symm.trans (congrArg
      (orderedCovariantTensor C i (orderedCovariantTensorJet C s k i) x) hcons)

#print axioms nativeJet_smoothOn
#print axioms nativeJet_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetReadback
