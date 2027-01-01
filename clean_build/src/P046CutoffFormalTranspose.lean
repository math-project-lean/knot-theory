import P046CompositionReal
import NegativeMatrixMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 P038.NegativeMatrixMultiplier

namespace P046.LocalTranspose

abbrev Test (d r : ℕ) := SchwartzMap (NativeE d) (NativeE r)

structure CompactCoefficient (d r : ℕ) where
  value : NativeE d → NativeE r →L[ℝ] NativeE r
  carrier : Set (NativeE d)
  compact : IsCompact carrier
  smooth : ContDiff ℝ ∞ value
  support : tsupport value ⊆ carrier

variable {d r : ℕ}

def transposeProduct (A : CompactCoefficient d r) : Test d r →L[ℝ] Test d r := by
  have hs : HasCompactSupport (adjointField A.value) :=
    A.compact.of_isClosed_subset (isClosed_tsupport _)
      (adjointField_support A.value A.carrier A.compact.isClosed A.support)
  exact SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ (NativeE r))
    (hs.hasTemperateGrowth (adjointField_smooth A.value A.smooth))

@[simp] theorem transposeProduct_apply (A : CompactCoefficient d r) (g : Test d r)
    (x : NativeE d) : transposeProduct A g x = (A.value x).adjoint (g x) := rfl

theorem transposeProduct_compact (A : CompactCoefficient d r) (g : Test d r) :
    HasCompactSupport (transposeProduct A g : NativeE d → NativeE r) :=
  smoothProduct_compact (adjointField A.value) A.carrier A.compact
    (adjointField_support A.value A.carrier A.compact.isClosed A.support) g

def testDerivative (v : NativeE d) : Test d r →L[ℝ] Test d r :=
  (SchwartzMap.evalCLM ℝ (NativeE d) (NativeE r) v).comp (SchwartzMap.fderivCLM ℝ _ _)

@[simp] theorem testDerivative_apply (v : NativeE d) (g : Test d r) (x : NativeE d) :
    testDerivative v g x = fderiv ℝ g x v := rfl

theorem derivative_transposeProduct_compact (A : CompactCoefficient d r) (g : Test d r)
    (v : NativeE d) : HasCompactSupport (testDerivative v (transposeProduct A g) : NativeE d → NativeE r) := by
  exact (transposeProduct_compact A g).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fderiv_apply_subset ℝ v)

/-- The actual Euclidean formal transpose on the unchanged original real
Schwartz tests. Derivatives of C_j are retained inside ∂j(C_j^T g). -/
def formalTranspose (C : Fin d → CompactCoefficient d r) (C₀ : CompactCoefficient d r) :
    Test d r →L[ℝ] Test d r :=
  transposeProduct C₀ - ∑ j, (testDerivative (EuclideanSpace.single j 1)).comp (transposeProduct (C j))

@[simp] theorem formalTranspose_apply (C : Fin d → CompactCoefficient d r)
    (C₀ : CompactCoefficient d r) (g : Test d r) (x : NativeE d) :
    formalTranspose C C₀ g x =
      (C₀.value x).adjoint (g x) -
        ∑ j, fderiv ℝ (fun y => ((C j).value y).adjoint (g y)) x (EuclideanSpace.single j 1) := by
  simp only [formalTranspose, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply,
    transposeProduct_apply, testDerivative_apply]
  rfl

def differential (C : Fin d → CompactCoefficient d r) (C₀ : CompactCoefficient d r)
    (u : NativeE d → NativeE r) (x : NativeE d) : NativeE r :=
  (∑ j, (C j).value x (fderiv ℝ u x (EuclideanSpace.single j 1))) + C₀.value x (u x)

theorem integrable_inner_compact_right (u v : NativeE d → NativeE r)
    (hu : Continuous u) (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun x => inner ℝ (u x) (v x)) := by
  apply (hu.inner hv).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hc
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]

/-- IBP for an actual C1 field, with compact coefficients on the test side.
No Schwartz or compact-support premise is placed on that field. -/
theorem integral_coefficient_derivative (A : CompactCoefficient d r)
    (u : NativeE d → NativeE r) (hu : Differentiable ℝ u)
    (hdu : Continuous (fderiv ℝ u)) (g : Test d r) (v : NativeE d) :
    (∫ x, inner ℝ (A.value x (fderiv ℝ u x v)) (g x)) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ (fun y => (A.value y).adjoint (g y)) x v)) := by
  let h := transposeProduct A g
  have hhc : HasCompactSupport (h : NativeE d → NativeE r) := transposeProduct_compact A g
  have hdc : HasCompactSupport (fun x => fderiv ℝ h x v) := derivative_transposeProduct_compact A g v
  have h1 := integrable_inner_compact_right (fun x => fderiv ℝ u x v) h
    (hdu.clm_apply continuous_const) h.continuous hhc
  have h2 := integrable_inner_compact_right u (fun x => fderiv ℝ h x v)
    hu.continuous (testDerivative v h).continuous hdc
  have h0 := integrable_inner_compact_right u h hu.continuous h.continuous hhc
  have hi := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ (E := NativeE r)) h1 h2 h0 (fun x _ => hu x)
    (fun x _ => h.differentiableAt)
  have he : (fun x => inner ℝ (A.value x (fderiv ℝ u x v)) (g x)) =
      (fun x => inner ℝ (fderiv ℝ u x v) (h x)) := by
    funext x
    exact (ContinuousLinearMap.adjoint_inner_right (A.value x) (fderiv ℝ u x v) (g x)).symm
  rw [he]
  change (∫ x, inner ℝ (fderiv ℝ u x v) (h x)) = -(∫ x, inner ℝ (u x) (fderiv ℝ h x v))
  change (∫ x, inner ℝ (u x) (fderiv ℝ h x v)) = -(∫ x, inner ℝ (fderiv ℝ u x v) (h x)) at hi
  linarith


/-- The actual compact-coefficient differential and its original real
Schwartz transpose satisfy the full integration-by-parts identity. -/
theorem integral_differential_formalTranspose
    (C : Fin d → CompactCoefficient d r) (C₀ : CompactCoefficient d r)
    (u : NativeE d → NativeE r) (hu : Differentiable ℝ u)
    (hdu : Continuous (fderiv ℝ u)) (g : Test d r) :
    (∫ x, inner ℝ (differential C C₀ u x) (g x)) =
      ∫ x, inner ℝ (u x) (formalTranspose C C₀ g x) := by
  have hj (j : Fin d) : Integrable
      (fun x => inner ℝ ((C j).value x (fderiv ℝ u x (EuclideanSpace.single j 1))) (g x)) := by
    have h := integrable_inner_compact_right
      (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) (transposeProduct (C j) g)
      (hdu.clm_apply continuous_const) (transposeProduct (C j) g).continuous
      (transposeProduct_compact (C j) g)
    simpa only [transposeProduct_apply, ContinuousLinearMap.adjoint_inner_right] using h
  have h0 : Integrable (fun x => inner ℝ (C₀.value x (u x)) (g x)) := by
    have h := integrable_inner_compact_right u (transposeProduct C₀ g) hu.continuous
      (transposeProduct C₀ g).continuous (transposeProduct_compact C₀ g)
    simpa only [transposeProduct_apply, ContinuousLinearMap.adjoint_inner_right] using h
  have hk (j : Fin d) : Integrable (fun x => inner ℝ (u x)
      (fderiv ℝ (fun y => ((C j).value y).adjoint (g y)) x (EuclideanSpace.single j 1))) :=
    integrable_inner_compact_right u
      (testDerivative (EuclideanSpace.single j 1) (transposeProduct (C j) g)) hu.continuous
      (testDerivative (EuclideanSpace.single j 1) (transposeProduct (C j) g)).continuous
      (derivative_transposeProduct_compact (C j) g (EuclideanSpace.single j 1))
  have hk0 : Integrable (fun x => inner ℝ (u x) ((C₀.value x).adjoint (g x))) :=
    integrable_inner_compact_right u (transposeProduct C₀ g) hu.continuous
      (transposeProduct C₀ g).continuous (transposeProduct_compact C₀ g)
  simp_rw [differential,inner_add_left,sum_inner,formalTranspose_apply,inner_sub_right,inner_sum]
  rw [integral_add (integrable_finsetSum _ (fun j _ => hj j)) h0,
    integral_sub hk0 (integrable_finsetSum _ (fun j _ => hk j)),
    integral_finsetSum _ (fun j _ => hj j),integral_finsetSum _ (fun j _ => hk j)]
  simp_rw [integral_coefficient_derivative _ u hu hdu g,
    ContinuousLinearMap.adjoint_inner_right]
  rw [Finset.sum_neg_distrib]
  ring


theorem integrable_differential_pairing
    (C : Fin d → CompactCoefficient d r) (C₀ : CompactCoefficient d r)
    (u : NativeE d → NativeE r) (hu : Differentiable ℝ u)
    (hdu : Continuous (fderiv ℝ u)) (g : Test d r) :
    Integrable (fun x => inner ℝ (differential C C₀ u x) (g x)) := by
  have hj (j : Fin d) : Integrable
      (fun x => inner ℝ ((C j).value x (fderiv ℝ u x (EuclideanSpace.single j 1))) (g x)) := by
    have h := integrable_inner_compact_right
      (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) (transposeProduct (C j) g)
      (hdu.clm_apply continuous_const) (transposeProduct (C j) g).continuous
      (transposeProduct_compact (C j) g)
    simpa only [transposeProduct_apply, ContinuousLinearMap.adjoint_inner_right] using h
  have h0 : Integrable (fun x => inner ℝ (C₀.value x (u x)) (g x)) := by
    have h := integrable_inner_compact_right u (transposeProduct C₀ g) hu.continuous
      (transposeProduct C₀ g).continuous (transposeProduct_compact C₀ g)
    simpa only [transposeProduct_apply, ContinuousLinearMap.adjoint_inner_right] using h
  simp only [differential,inner_add_left,sum_inner]
  exact (integrable_finsetSum _ (fun j _ => hj j)).add h0

end P046.LocalTranspose
