import KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic.Ring

/-!
The four-dimensional Leibniz calculation for the actual trace pairing.
The six terms agree with the original 01,02,03,23,31,12 convention. The
derivative below is taken of the three actual scalar coefficient functions;
it is not assigned to equal a desired Chern--Weil expression.

The algebra applies to covariant jets as well. Supplying their metric
compatibility and Bianchi identities, and then passing from original smooth
cores to the same weak fields, remains separate from this coefficient rule.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.TraceOneTwoExteriorAlgebra

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds

universe u
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

def oneTwoCoefficient (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a : Fin 4 → W) (F : Fin 4 → Fin 4 → W) (i j k : Fin 4) : ℝ :=
  B (a i) (F j k) - B (a j) (F i k) + B (a k) (F i j)

def antisymFirst (D : Fin 4 → Fin 4 → W) (i j : Fin 4) : W := D i j - D j i

def cyclicSecond (K : Fin 4 → Fin 4 → Fin 4 → W) (i j k : Fin 4) : W :=
  K i j k - K j i k + K k i j

def twoTwoCoefficient (B : W →L[ℝ] W →L[ℝ] ℝ)
    (D F : Fin 4 → Fin 4 → W) : ℝ :=
  B (D 0 1) (F 2 3) - B (D 0 2) (F 1 3) + B (D 0 3) (F 1 2) +
  B (D 2 3) (F 0 1) - B (D 1 3) (F 0 2) + B (D 1 2) (F 0 3)

def oneThreeCoefficient (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a : Fin 4 → W) (H : Fin 4 → Fin 4 → Fin 4 → W) : ℝ :=
  B (a 0) (H 1 2 3) - B (a 1) (H 0 2 3) +
  B (a 2) (H 0 1 3) - B (a 3) (H 0 1 2)

def oneTwoJet (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a : Fin 4 → W) (F D : Fin 4 → Fin 4 → W)
    (K : Fin 4 → Fin 4 → Fin 4 → W) (l i j k : Fin 4) : ℝ :=
  (B (D l i) (F j k) + B (a i) (K l j k)) -
  (B (D l j) (F i k) + B (a j) (K l i k)) +
  (B (D l k) (F i j) + B (a k) (K l i j))

/-- Pure tensor algebra, with no field equations assumed. The second
term displays the complete cyclic derivative of the same F. -/
theorem oneTwoJet_alternation (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a : Fin 4 → W) (F D : Fin 4 → Fin 4 → W)
    (K : Fin 4 → Fin 4 → Fin 4 → W) :
    oneTwoJet B a F D K 0 1 2 3 - oneTwoJet B a F D K 1 0 2 3 +
      oneTwoJet B a F D K 2 0 1 3 - oneTwoJet B a F D K 3 0 1 2 =
      twoTwoCoefficient B (antisymFirst D) F -
        oneThreeCoefficient B a (cyclicSecond K) := by
  simp only [oneTwoJet, twoTwoCoefficient, antisymFirst, oneThreeCoefficient,
    cyclicSecond, map_sub, map_add, ContinuousLinearMap.sub_apply]
  ring

/-- Exact agreement with the six-shuffle convention in the original
physical curvature square. In particular the 31 entry retains its sign. -/
theorem twoTwoCoefficient_eq_original_six (B : W →L[ℝ] W →L[ℝ] ℝ)
    (D F : Fin 4 → Fin 4 → W)
    (hD : ∀ i j, D j i = -D i j) (hF : ∀ i j, F j i = -F i j) :
    twoTwoCoefficient B D F =
      ∑ i : Fin 6, B (D (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i))
        (F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.head_fin_const]
  norm_num
  rw [hF 1 3, hD 1 3]
  simp only [twoTwoCoefficient, map_neg, ContinuousLinearMap.neg_apply]
  ring

private theorem bilinear_fderiv_apply (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a b : Model 4 → W) (x v : Model 4)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    fderiv ℝ (fun y => B (a y) (b y)) x v =
      B (fderiv ℝ a x v) (b x) + B (a x) (fderiv ℝ b x v) := by
  rw [B.fderiv_of_bilinear ha hb]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply]
  exact add_comm _ _

theorem oneTwoCoefficient_fderiv
    (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a : Fin 4 → Model 4 → W) (F : Fin 4 → Fin 4 → Model 4 → W)
    (x v : Model 4) (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (hF : ∀ i j, DifferentiableAt ℝ (F i j) x) (i j k : Fin 4) :
    fderiv ℝ (fun y => oneTwoCoefficient B (fun i => a i y) (fun i j => F i j y) i j k) x v =
      (B (fderiv ℝ (a i) x v) (F j k x) + B (a i x) (fderiv ℝ (F j k) x v)) -
      (B (fderiv ℝ (a j) x v) (F i k x) + B (a j x) (fderiv ℝ (F i k) x v)) +
      (B (fderiv ℝ (a k) x v) (F i j x) + B (a k x) (fderiv ℝ (F i j) x v)) := by
  have hd (i j k : Fin 4) :=
    B.hasFDerivAt_of_bilinear (ha i).hasFDerivAt (hF j k).hasFDerivAt
  have h := ((hd i j k).sub (hd j i k)).add (hd k i j)
  change HasFDerivAt
    (fun y : Model 4 => B (a i y) (F j k y) - B (a j y) (F i k y) +
      B (a k y) (F i j y)) _ x at h
  simp only [oneTwoCoefficient]
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  ring

/-- The literal alternating derivative of tr(a wedge F), for actual
differentiable coefficient functions, obeys the four-dimensional product
rule. No prescribed exterior derivative or integrated identity is input. -/
theorem oneTwoCoefficient_exterior_derivative
    (B : W →L[ℝ] W →L[ℝ] ℝ)
    (a : Fin 4 → Model 4 → W) (F : Fin 4 → Fin 4 → Model 4 → W)
    (x : Model 4) (v : Fin 4 → Model 4)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (hF : ∀ i j, DifferentiableAt ℝ (F i j) x) :
    let W3 := fun i j k y => oneTwoCoefficient B (fun i => a i y) (fun i j => F i j y) i j k
    let D := fun i j => fderiv ℝ (a j) x (v i)
    let K := fun i j k => fderiv ℝ (F j k) x (v i)
    fderiv ℝ (W3 1 2 3) x (v 0) - fderiv ℝ (W3 0 2 3) x (v 1) +
      fderiv ℝ (W3 0 1 3) x (v 2) - fderiv ℝ (W3 0 1 2) x (v 3) =
      twoTwoCoefficient B (antisymFirst D) (fun i j => F i j x) -
        oneThreeCoefficient B (fun i => a i x) (cyclicSecond K) := by
  dsimp only
  simp only [oneTwoCoefficient_fderiv B a F x _ ha hF]
  exact oneTwoJet_alternation B (fun i => a i x) (fun i j => F i j x)
    (fun i j => fderiv ℝ (a j) x (v i))
    (fun i j k => fderiv ℝ (F j k) x (v i))

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

def actualTracePairing : ASDAdjoint.AdjointFiber V →L[ℝ]
    ASDAdjoint.AdjointFiber V →L[ℝ] ℝ :=
  (-2 : ℝ) • innerSL ℝ (E := ASDAdjoint.AdjointFiber V)

theorem actualTracePairing_apply (a b : ASDAdjoint.AdjointFiber V) :
    actualTracePairing V a b = realTraceProduct V a b := by
  change (-2 : ℝ) * ⟪a,b⟫_ℝ = realTraceProduct V a b
  exact (realTraceProduct_eq V a b).symm

open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-- The connection terms cancel for the ORIGINAL endomorphism commutator
and ORIGINAL trace. No invariant pairing axiom is added. -/
theorem actualTracePairing_commutator_cancel
    (a b c : ASDAdjoint.AdjointFiber V) :
    actualTracePairing V (actualCommutator V a b) c +
      actualTracePairing V b (actualCommutator V a c) = 0 := by
  rw [actualTracePairing_apply, actualTracePairing_apply]
  let A := (ASDAdjoint.AdjointFiber.toEnd V a).toLinearMap
  let B := (ASDAdjoint.AdjointFiber.toEnd V b).toLinearMap
  let C := (ASDAdjoint.AdjointFiber.toEnd V c).toLinearMap
  change (LinearMap.trace ℂ V ((A.comp B - B.comp A).comp C)).re +
    (LinearMap.trace ℂ V (B.comp (A.comp C - C.comp A))).re = 0
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub, Complex.sub_re]
  have hcyclic : LinearMap.trace ℂ V ((A.comp B).comp C) =
      LinearMap.trace ℂ V (B.comp (C.comp A)) := by
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    rfl
  rw [hcyclic, LinearMap.comp_assoc]
  ring

theorem actualTracePairing_covariant_product
    (g a b da db : ASDAdjoint.AdjointFiber V) :
    actualTracePairing V (da + actualCommutator V g a) b +
      actualTracePairing V a (db + actualCommutator V g b) =
      actualTracePairing V da b + actualTracePairing V a db := by
  simp only [map_add, ContinuousLinearMap.add_apply]
  have h := actualTracePairing_commutator_cancel V g a b
  linarith

#print axioms oneTwoJet_alternation
#print axioms twoTwoCoefficient_eq_original_six
#print axioms oneTwoCoefficient_exterior_derivative
#print axioms actualTracePairing_apply
#print axioms actualTracePairing_commutator_cancel
#print axioms actualTracePairing_covariant_product

end KnotHolonomy.ContractRevision20261029.TraceOneTwoExteriorAlgebra
