import I07I06FibreMaps
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

set_option maxHeartbeats 8000000

/-!
Constructive first-order readout of the native covariant contraction on the
accepted I06 carriers. The target is scalar plus an actual alternating
two-tensor. The contraction has coefficient one, as required by I06's
genuine half-ordered target pairing. The original reference connection and
Christoffel coefficients remain visible geometric inputs. This file does
not assert that an arbitrary schema connection came from ASDSetup.Raw.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeCovariantCoefficients
open NativeFiniteJets I07FirstOrderTransport

section FixedTensorMaps
universe v
variable {d : ℕ} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

local instance orderedFiniteDimensional (q : ℕ) :
    FiniteDimensional ℝ (NativeOrdered d q V) :=
  FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

local instance alternatingFiniteDimensional :
    FiniteDimensional ℝ (NativeAlternating d 2 V) :=
  FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).toLinearMap
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective

abbrev RawTarget (d : ℕ) (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V × NativeAlternating d 2 V

def scalarTensor : RawTarget d V →L[ℝ] NativeOrdered d 0 V :=
  ((continuousMultilinearCurryFin0 ℝ (NativeE d) V).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.fst ℝ V (NativeAlternating d 2 V))

def formTensor : RawTarget d V →L[ℝ] NativeOrdered d 2 V :=
  (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp
    (ContinuousLinearMap.snd ℝ V (NativeAlternating d 2 V))

omit [FiniteDimensional ℝ V] in
@[simp] theorem scalarTensor_apply (p : RawTarget d V) (w : Fin 0 → NativeE d) :
    scalarTensor p w = p.1 := rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem formTensor_apply (p : RawTarget d V) (w : Fin 2 → NativeE d) :
    formTensor p w = p.2 w := rfl

/-- Contract the derivative and first tensor slot in the given actual metric frame. -/
def contractFirstTwo (e : Fin d → NativeE d) :
    NativeOrdered d 3 V →L[ℝ] NativeOrdered d 1 V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => ∑ k, (T.curryLeft (e k)).curryLeft (e k)
      map_add' := by
        intro T U
        ext w
        simp [ContinuousMultilinearMap.curryLeft_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro r T
        ext w
        simp [ContinuousMultilinearMap.curryLeft_apply, Finset.smul_sum] }

@[simp] theorem contractFirstTwo_apply (e : Fin d → NativeE d)
    (T : NativeOrdered d 3 V) (w : Fin 1 → NativeE d) :
    contractFirstTwo e T w = ∑ k, T (Fin.cons (e k) (Fin.cons (e k) w)) := by
  simp [contractFirstTwo, ContinuousMultilinearMap.curryLeft_apply]

def jetToTensor (q : ℕ) :
    (NativeE d →L[ℝ] NativeOrdered d q V) →L[ℝ] NativeOrdered d (q+1) V :=
  (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (q+1) => NativeE d) V).symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
@[simp] theorem jetToTensor_apply (q : ℕ)
    (J : NativeE d →L[ℝ] NativeOrdered d q V) (w : Fin (q+1) → NativeE d) :
    jetToTensor q J w = J (w 0) (Fin.tail w) := rfl

/-- The principal native covariant contraction, with the genuine half-target factor. -/
def principalJet (e : Fin d → NativeE d) :
    (NativeE d →L[ℝ] RawTarget d V) →L[ℝ] NativeOrdered d 1 V :=
  - (jetToTensor 0).comp
      (ContinuousLinearMap.compL ℝ (NativeE d) (RawTarget d V)
        (NativeOrdered d 0 V) scalarTensor) -
    (contractFirstTwo e).comp ((jetToTensor 2).comp
      (ContinuousLinearMap.compL ℝ (NativeE d) (RawTarget d V)
        (NativeOrdered d 2 V) formTensor))

@[simp] theorem principalJet_apply (e : Fin d → NativeE d)
    (J : NativeE d →L[ℝ] RawTarget d V) (w : Fin 1 → NativeE d) :
    principalJet e J w = -(J (w 0)).1 -
      ∑ k, (J (e k)).2 (Fin.cons (e k) w) := by
  simp [principalJet]

def coordinateCovector (j : Fin d) : NativeE d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.coord j)

def injectDerivative (j : Fin d) : RawTarget d V →L[ℝ] (NativeE d →L[ℝ] RawTarget d V) :=
  ContinuousLinearMap.smulRightL ℝ (NativeE d) (RawTarget d V) (coordinateCovector j)

@[simp] theorem coordinateCovector_apply (j : Fin d) (x : NativeE d) :
    coordinateCovector j x = x j := by
  simp [coordinateCovector, EuclideanSpace.basisFun_repr]

omit [FiniteDimensional ℝ V] in
@[simp] theorem injectDerivative_apply (j : Fin d) (p : RawTarget d V) (x : NativeE d) :
    injectDerivative j p x = (x j) • p := by simp [injectDerivative]

omit [FiniteDimensional ℝ V] in
theorem jet_sum_coordinates (J : NativeE d →L[ℝ] RawTarget d V) :
    J = ∑ j, injectDerivative j (J (EuclideanSpace.single j 1)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [sum_apply, injectDerivative_apply]
  calc
    J x = J (∑ j, (x j) • EuclideanSpace.single j 1) := by
      congr 1
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
    _ = _ := by simp only [map_sum, map_smul]

end FixedTensorMaps

attribute [local instance] orderedFiniteDimensional alternatingFiniteDimensional

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A)

/-- Every colour and tangent connection term from I02, with its original sign. -/
def connectionCorrection (q : ℕ) (i : A.Chart) (x : A.Model) :
    NativeOrdered A.dimension q (V i) →L[ℝ] NativeOrdered A.dimension (q+1) (V i) := by
  letI := B.finiteDimensional i
  exact LinearMap.toContinuousLinearMap
    { toFun := fun T => colourConnectionTensor C i x T - tangentConnectionTensor C i x T
      map_add' := by
        intro T U
        ext w
        simp only [sub_apply, colourConnectionTensor_apply,
          tangentConnectionTensor_slotSum, add_apply,
          map_add, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro r T
        ext w
        simp only [sub_apply, colourConnectionTensor_apply, tangentConnectionTensor_slotSum,
          smul_apply, map_smul, Finset.smul_sum, smul_sub, RingHom.id_apply] }

def nativePrincipal (i : A.Chart) (x : A.Model) :
    (A.Model →L[ℝ] RawTarget A.dimension (V i)) →L[ℝ] NativeOrdered A.dimension 1 (V i) := by
  letI := B.finiteDimensional i
  exact principalJet (Geometry.GG37.nativeMetricFrame A g i x)

def leading (i : A.Chart) (j : Fin A.dimension) (x : A.Model) :
    RawTarget A.dimension (V i) →L[ℝ] NativeOrdered A.dimension 1 (V i) :=
  (nativePrincipal B g i x).comp (injectDerivative j)

def lower (i : A.Chart) (x : A.Model) :
    RawTarget A.dimension (V i) →L[ℝ] NativeOrdered A.dimension 1 (V i) := by
  letI := B.finiteDimensional i
  exact - (connectionCorrection B C 0 i x).comp scalarTensor -
    (contractFirstTwo (Geometry.GG37.nativeMetricFrame A g i x)).comp
      ((connectionCorrection B C 2 i x).comp formTensor)

/-- Native scalar gradient plus contracted covariant two-tensor derivative.
The coefficient one is fixed by the genuine exterior target norm. -/
def nativeContraction (i : A.Chart) (u : A.Model → RawTarget A.dimension (V i))
    (x : A.Model) : NativeOrdered A.dimension 1 (V i) := by
  letI := B.finiteDimensional i
  exact - orderedCovariantTensor C i (fun y => scalarTensor (u y)) x -
    contractFirstTwo (Geometry.GG37.nativeMetricFrame A g i x)
      (orderedCovariantTensor C i (fun y => formTensor (u y)) x)

theorem nativeContraction_eq_jet (i : A.Chart)
    (u : A.Model → RawTarget A.dimension (V i)) (x : A.Model)
    (hu : DifferentiableAt ℝ u x) :
    nativeContraction B C g i u x =
      nativePrincipal B g i x (fderiv ℝ u x) +
      lower B C g i x (u x) := by
  have := B.finiteDimensional i
  have hs := ((scalarTensor (d := A.dimension) (V := V i)).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have ht := ((formTensor (d := A.dimension) (V := V i)).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  simp only [nativeContraction, orderedCovariantTensor, orderedDerivativeTensor,
    Function.comp_def] at hs ht ⊢
  rw [hs, ht]
  change - ((scalarTensor.comp (fderiv ℝ u x)).uncurryLeft +
      colourConnectionTensor C i x (scalarTensor (u x)) -
      tangentConnectionTensor C i x (scalarTensor (u x))) -
    contractFirstTwo (Geometry.GG37.nativeMetricFrame A g i x)
      ((formTensor.comp (fderiv ℝ u x)).uncurryLeft +
        colourConnectionTensor C i x (formTensor (u x)) -
        tangentConnectionTensor C i x (formTensor (u x))) =
    - (scalarTensor.comp (fderiv ℝ u x)).uncurryLeft -
      contractFirstTwo (Geometry.GG37.nativeMetricFrame A g i x)
        ((formTensor.comp (fderiv ℝ u x)).uncurryLeft) +
      (-(colourConnectionTensor C i x (scalarTensor (u x)) -
          tangentConnectionTensor C i x (scalarTensor (u x))) -
        contractFirstTwo (Geometry.GG37.nativeMetricFrame A g i x)
          (colourConnectionTensor C i x (formTensor (u x)) -
            tangentConnectionTensor C i x (formTensor (u x))))
  simp only [map_add, map_sub]
  abel

theorem nativeContraction_eq_differential (i : A.Chart)
    (u : A.Model → RawTarget A.dimension (V i)) (x : A.Model)
    (hu : DifferentiableAt ℝ u x) :
    nativeContraction B C g i u x = differential (leading B g i) (lower B C g i) u x := by
  rw [nativeContraction_eq_jet B C g i u x hu]
  conv_lhs => rw [jet_sum_coordinates (fderiv ℝ u x)]
  simp only [map_sum, differential, leading, ContinuousLinearMap.comp_apply,
    coordinateDerivative]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07NativeCovariantCoefficients
