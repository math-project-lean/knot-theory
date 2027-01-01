import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Core
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-!
The actual three-dimensional I01 scalar/covector pair, split into literal
ordered degree zero and degree one tensors. Coefficient energy is a sum of
all scalar and one-form coefficients. No product or multilinear operator
norm is substituted for that energy. This is the algebra/core adapter;
the original actual-S connection and metric still have to supply C and g.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryPairOrderedJets
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace CompatibleCover
open KnotHolonomy.ContractRevision20261117.SourceForward0306 NativeFiniteJets
open BoundaryI01Atlas BoundaryI01Transport

abbrev E3 := BoundaryI01Atlas.E3
abbrev Fiber := BoundaryI01Transport.Fiber
abbrev Rank (q : ℕ) := NativeOrdered 3 q HilbertSU2

def scalarTensor : HilbertSU2 ≃L[ℝ] Rank 0 :=
  (continuousMultilinearCurryFin0 ℝ E3 HilbertSU2).symm.toContinuousLinearEquiv

def covectorTensor : (E3 →L[ℝ] HilbertSU2) ≃L[ℝ] Rank 1 :=
  (continuousMultilinearCurryFin1 ℝ E3 HilbertSU2).symm.toContinuousLinearEquiv

@[simp] theorem scalarTensor_apply (u : HilbertSU2) (v : Fin 0 → E3) :
    scalarTensor u v = u := rfl

@[simp] theorem covectorTensor_apply (u : E3 →L[ℝ] HilbertSU2) (v : Fin 1 → E3) :
    covectorTensor u v = u (v 0) := rfl

def scalarProjection : Fiber →L[ℝ] Rank 0 :=
  scalarTensor.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)

def covectorProjection : Fiber →L[ℝ] Rank 1 :=
  covectorTensor.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] theorem scalarProjection_apply (u : Fiber) (v : Fin 0 → E3) :
    scalarProjection u v = u.1 := rfl

@[simp] theorem covectorProjection_apply (u : Fiber) (v : Fin 1 → E3) :
    covectorProjection u v = u.2 (v 0) := rfl

def orderedPair : Fiber →ₗ[ℝ] (Rank 0 × Rank 1) :=
  scalarProjection.toLinearMap.prod covectorProjection.toLinearMap

theorem orderedPair_injective : Injective orderedPair := by
  intro u v h
  apply Prod.ext
  · apply scalarTensor.injective
    exact congrArg Prod.fst h
  · apply covectorTensor.injective
    exact congrArg Prod.snd h

theorem scalarCoefficientEnergy (e : Fin 3 → E3) (u : Fiber) :
    orderedCoefficientEnergy e (scalarProjection u) = ‖u.1‖ ^ 2 := by
  simp [orderedCoefficientEnergy]

theorem covectorCoefficientEnergy (e : Fin 3 → E3) (u : Fiber) :
    orderedCoefficientEnergy e (covectorProjection u) =
      ∑ j : Fin 3, ‖u.2 (e j)‖ ^ 2 := by
  unfold orderedCoefficientEnergy
  simp only [covectorProjection_apply]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ (fun _ => rfl)

def coefficientEnergy (e : Fin 3 → E3) (u : Fiber) : ℝ :=
  orderedCoefficientEnergy e (scalarProjection u) +
    orderedCoefficientEnergy e (covectorProjection u)

/-- Exactly one scalar and all three covector coefficients, with no extra
factor and with the actual supplied tangent frame retained. -/
theorem coefficientEnergy_eq (e : Fin 3 → E3) (u : Fiber) :
    coefficientEnergy e u = ‖u.1‖ ^ 2 + ∑ j : Fin 3, ‖u.2 (e j)‖ ^ 2 := by
  rw [coefficientEnergy, scalarCoefficientEnergy, covectorCoefficientEnergy]

theorem coefficientEnergy_nativeFrame (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (g : NativeMetricData (taggedAtlas K n hn)) (i : BoundaryChart K) (x : E3)
    (u : Fiber) :
    coefficientEnergy (Geometry.GG37.nativeMetricFrame (taggedAtlas K n hn) g i x) u =
      ‖u.1‖ ^ 2 + ∑ j : Fin 3,
        ‖u.2 (Geometry.GG37.nativeMetricFrame (taggedAtlas K n hn) g i x j)‖ ^ 2 :=
  coefficientEnergy_eq _ u

/-- The same colour map and inverse coordinate derivative act in every slot. -/
def orderedTransport (q : ℕ) (G : SU2) (D : E3 ≃L[ℝ] E3) : Rank q →L[ℝ] Rank q :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => E3) HilbertSU2 HilbertSU2 (colourMap G)).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin q => D.symm.toContinuousLinearMap))

@[simp] theorem orderedTransport_apply (q : ℕ) (G : SU2) (D : E3 ≃L[ℝ] E3)
    (T : Rank q) (v : Fin q → E3) :
    orderedTransport q G D T v =
      gaugeLinear G (T (fun j => D.symm (v j))) := rfl

theorem scalarProjection_transport (G : SU2) (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    scalarProjection (pairTransport G D u) = orderedTransport 0 G D (scalarProjection u) := by
  ext v
  rfl

theorem covectorProjection_transport (G : SU2) (D : E3 ≃L[ℝ] E3) (u : Fiber) :
    covectorProjection (pairTransport G D u) = orderedTransport 1 G D (covectorProjection u) := by
  ext v
  rfl

def rankTransport (K : Representative) (n ell : ℕ) (hn : n ≠ 0) (q : ℕ) :
    NativeLinearTransport (taggedAtlas K n hn) (fun _ => Rank q) where
  deck := fun i => match i with
    | .inl _ => fun g _ => orderedTransport q (deckGauge ell (deckRoot n hn g)) (fullDeck n hn g)
    | .inr _ => fun _ _ => ContinuousLinearMap.id ℝ (Rank q)
  overlap := fun a x => orderedTransport q (transitionColour K n ell hn a x)
    (arrowDerivative (transitionArrow K n hn a) x)

abbrev OrderedCore (K : Representative) (n ell : ℕ) (hn : n ≠ 0) (q : ℕ) :=
  NativeCompactCore.Core (taggedAtlas K n hn) (fun _ => Rank q) (rankTransport K n ell hn q)

def projectCore (K : Representative) (n ell : ℕ) (hn : n ≠ 0) (q : ℕ)
    (P : Fiber →L[ℝ] Rank q)
    (hP : ∀ G D u, P (pairTransport G D u) = orderedTransport q G D (P u)) :
    BoundaryI01Core.I01Core K n ell hn →ₗ[ℝ] OrderedCore K n ell hn q where
  toFun s := ⟨fun i x => P (s.val i x), by
    constructor
    · intro i
      exact P.contDiff.comp_contDiffOn (s.property.1 i)
    constructor
    · constructor
      · intro i g x hx
        change P (s.val i ((taggedAtlas K n hn).deck i g x)) =
          (rankTransport K n ell hn q).deck i g x (P (s.val i x))
        rw [s.property.2.1.1 i g x hx]
        cases i with
        | inl t => exact hP _ _ _
        | inr p => rfl
      · intro a x hx
        change P (s.val ((taggedAtlas K n hn).targetChart a)
          ((taggedAtlas K n hn).arrow a x)) = _
        rw [s.property.2.1.2 a x hx]
        exact hP _ _ _
    constructor
    · obtain ⟨L,hL,hSupp⟩ := s.property.2.2.1
      refine ⟨L,hL,?_⟩
      intro i x hx hout
      change P (s.val i x) = 0
      rw [hSupp i x hx hout, map_zero]
    · intro i x hx
      change P (s.val i x) = 0
      rw [s.property.2.2.2 i x hx, map_zero]⟩
  map_add' s t := by
    apply Subtype.ext
    funext i x
    exact P.map_add _ _
  map_smul' r s := by
    apply Subtype.ext
    funext i x
    exact P.map_smul r _

def scalarCore (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    BoundaryI01Core.I01Core K n ell hn →ₗ[ℝ] OrderedCore K n ell hn 0 :=
  projectCore K n ell hn 0 scalarProjection scalarProjection_transport

def covectorCore (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    BoundaryI01Core.I01Core K n ell hn →ₗ[ℝ] OrderedCore K n ell hn 1 :=
  projectCore K n ell hn 1 covectorProjection covectorProjection_transport

@[simp] theorem scalarCore_apply (K : Representative) (n ell : ℕ) (hn : n ≠ 0)
    (s : BoundaryI01Core.I01Core K n ell hn) (i : BoundaryChart K) (x : E3)
    (v : Fin 0 → E3) : (scalarCore K n ell hn s).val i x v = (s.val i x).1 := rfl

@[simp] theorem covectorCore_apply (K : Representative) (n ell : ℕ) (hn : n ≠ 0)
    (s : BoundaryI01Core.I01Core K n ell hn) (i : BoundaryChart K) (x : E3)
    (v : Fin 1 → E3) : (covectorCore K n ell hn s).val i x v = (s.val i x).2 (v 0) := rfl

def splitCore (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    BoundaryI01Core.I01Core K n ell hn →ₗ[ℝ]
      (OrderedCore K n ell hn 0 × OrderedCore K n ell hn 1) :=
  (scalarCore K n ell hn).prod (covectorCore K n ell hn)

theorem splitCore_injective (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    Injective (splitCore K n ell hn) := by
  intro s t h
  apply NativeCompactCore.ext
  intro i x
  apply orderedPair_injective
  apply Prod.ext
  · exact congrArg (fun p => p.1.val i x) h
  · exact congrArg (fun p => p.2.val i x) h

/-- Literal derivative-slot-first scalar readout, with colour connection. -/
theorem scalar_step_readout (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (C : LocalConnectionCoefficients (taggedAtlas K n hn) (fun _ => HilbertSU2))
    (i : BoundaryChart K) (f : E3 → Fiber) (x : E3)
    (hf : DifferentiableAt ℝ f x) (v : Fin 1 → E3) :
    orderedCovariantTensor C i (fun y => scalarProjection (f y)) x v =
      fderiv ℝ (fun y => (f y).1) x (v 0) + C.coefficient i x (v 0) (f x).1 := by
  have h := orderedCovariantTensor_eq_readout C i
    (fun y => scalarProjection (f y)) x
    (scalarProjection.differentiableAt.comp x hf) v
  change orderedCovariantTensor C i (fun y => scalarProjection (f y)) x v =
    fderiv ℝ (fun y => (f y).1) x (v 0) + C.coefficient i x (v 0) (f x).1 -
      ∑ _j : Fin 0, (f x).1 at h
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using h

/-- The first slot differentiates. The second is the original covector
slot, with its single signed Levi-Civita correction retained. -/
theorem covector_step_readout (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (C : LocalConnectionCoefficients (taggedAtlas K n hn) (fun _ => HilbertSU2))
    (i : BoundaryChart K) (f : E3 → Fiber) (x : E3)
    (hf : DifferentiableAt ℝ f x) (v : Fin 2 → E3) :
    orderedCovariantTensor C i (fun y => covectorProjection (f y)) x v =
      fderiv ℝ (fun y => (f y).2 (v 1)) x (v 0) +
      C.coefficient i x (v 0) ((f x).2 (v 1)) -
      (f x).2 (C.christoffel i x (v 0) (v 1)) := by
  have h := orderedCovariantTensor_eq_readout C i
    (fun y => covectorProjection (f y)) x
    (covectorProjection.differentiableAt.comp x hf) v
  change orderedCovariantTensor C i (fun y => covectorProjection (f y)) x v =
    fderiv ℝ (fun y => (f y).2 ((Fin.tail v) 0)) x (v 0) +
      C.coefficient i x (v 0) ((f x).2 ((Fin.tail v) 0)) -
      ∑ j : Fin 1, (f x).2 ((Function.update (Fin.tail v) j
        (C.christoffel i x (v 0) (v j.succ))) 0) at h
  simpa [Fin.sum_univ_one, Fin.tail] using h

#print axioms coefficientEnergy_eq
#print axioms splitCore_injective
#print axioms covector_step_readout

end KnotHolonomy.ContractRevision20261125.P003.BoundaryPairOrderedJets
