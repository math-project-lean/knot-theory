import P053QSchwartz
import P046FiniteTranspose

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxErrors 1
open MeasureTheory Set Function Filter FourierTransform
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs P038.SignedFourier
open P046 P046.LocalTranspose P046.SymbolOperator

namespace P053.TestComposition

local instance (d r : ℕ) : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) _ _ _ (realSpectrum d r)

variable {d r : ℕ}

def product (C : CompactCoefficient d r) : Test d r →L[ℝ] Test d r := by
  have hc : HasCompactSupport C.value :=
    C.compact.of_isClosed_subset (isClosed_tsupport _) C.support
  exact SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℝ (NativeE r))
    (hc.hasTemperateGrowth C.smooth)

@[simp] theorem product_apply (C : CompactCoefficient d r) (g : Test d r) (x : NativeE d) :
    product C g x = C.value x (g x) := rfl

def strong (C : Fin d → CompactCoefficient d r) (Z : CompactCoefficient d r) :
    Test d r →L[ℝ] Test d r :=
  (∑ j, (product (C j)).comp (testDerivative (EuclideanSpace.single j 1))) + product Z

@[simp] theorem strong_apply (C : Fin d → CompactCoefficient d r) (Z : CompactCoefficient d r)
    (g : Test d r) (x : NativeE d) : strong C Z g x = differential C Z g x := by
  simp only [strong,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,SchwartzMap.add_apply,SchwartzMap.sum_apply,
    product_apply,testDerivative_apply,differential]

theorem insertion_integral (s : ℤ) (f g : Test d r) :
    SignedTests.distribution d r s (SignedTests.insertion d r s f) g =
      ∫ x, inner ℝ (f x) (g x) := by
  rw [SignedTests.insertion_distribution_original,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume,g.coeFn_toLp 2 volume] with x hf hg
  rw [hf,hg]

theorem pair_insertion (s : ℤ) (u : Chart d r s) (g : Test d r) :
    Transpose.realPair d r s (-s) u (SignedTests.insertion d r (-s) g) =
      SignedTests.distribution d r s u g := by
  simp only [Transpose.realPair,SignedTests.insertion_coordinates,SignedTests.distribution_apply]
  exact real_inner_comm _ _

theorem opposite_insertion (s : ℤ) (a : FiniteSymbol d r r s) (f t : Test d r)
    (hc : Continuous (originalOp a.value f))
    (hs : HasCompactSupport (originalOp a.value f))
    (ht : ∀ x, coefficientRealPart r (originalOp a.value f x) = t x) :
    a.oppositeOperator (SignedTests.insertion d r (-s-1) f) =
      SignedTests.insertion d r (-s) t := by
  apply SignedTests.distribution_injective d r (-s)
  ext g
  rw [a.oppositeOperator_original,insertion_integral]
  change (∫ x, inner ℂ (originalOp a.value f x)
    (coefficientComplexify r (g x))).re = _
  rw [real_integral_pairing _ hc hs]
  simp only [ht]

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}
  (c : NestedCutoffs A i K)
  (C : Fin A.dimension → A.Model → Composition.RealMat r)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
  (hInv : ∀ x ∈ A.domain i, ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients C) x ξ).det)
  (Z : A.Model → Composition.RealMat r)
  (hZ : ContDiffOn ℝ ∞ Z (A.domain i))

theorem mainField_smooth (f : Test A.dimension r) :
    ContDiff ℝ ∞ (CutoffWeak.mainField c f) := by
  have hi : ContDiff ℝ ∞
      (I07FourierCore.Op (fun (_ : A.Model) ξ =>
        (CutoffGeometry.highFrequency A.dimension ξ : ℂ) • (1 : Composition.Mat r))
          (complexifySchwartz A.dimension r f)) := by
    apply QSmooth.original_Op_contDiff
    · exact ((Complex.ofRealCLM.contDiff.comp
        (CutoffGeometry.highFrequency_smooth A.dimension)).comp contDiff_snd).smul contDiff_const
    · intro N
      refine ⟨‖(1 : Composition.Mat r)‖,norm_nonneg _,?_⟩
      intro n hn x ξ
      by_cases hn0 : n = 0
      · subst n
        simp only [norm_iteratedFDeriv_zero,norm_smul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (CutoffGeometry.highFrequency_range A.dimension ξ).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (CutoffGeometry.highFrequency_range A.dimension ξ).2
      · simp only [iteratedFDeriv_const_of_ne hn0,Pi.zero_apply,norm_zero]
        exact norm_nonneg _
  exact (Complex.ofRealCLM.contDiff.comp c.middle.smooth).smul hi

def mainTest (f : Test A.dimension r) : Test A.dimension r :=
  ((CutoffWeak.mainField_compact c f).comp_left (map_zero (coefficientRealPart r))).toSchwartzMap
    ((coefficientRealPart r).contDiff.comp (mainField_smooth c f))

@[simp] theorem mainTest_apply (f : Test A.dimension r) (x : A.Model) :
    mainTest c f x = CutoffWeak.realMainField c f x := rfl

/-- The remainder test is the actual q-composition difference, so no extra
regularity premise is imposed on b. -/
def bTest (f : Test A.dimension r) : Test A.dimension r :=
  strong (CutoffWeak.outerLeading c C hC) (CutoffWeak.outerZero c Z hZ)
    (QSmooth.qTest c C hC hInv f) - mainTest c f

theorem bTest_apply (f : Test A.dimension r) (x : A.Model) :
    bTest c C hC hInv Z hZ f x = CutoffWeak.realBField c C Z f x := by
  change strong (CutoffWeak.outerLeading c C hC) (CutoffWeak.outerZero c Z hZ)
    (QSmooth.qTest c C hC hInv f) x - mainTest c f x = _
  rw [strong_apply,mainTest_apply]
  change differential (CutoffWeak.outerLeading c C hC) (CutoffWeak.outerZero c Z hZ)
    (CutoffWeak.realQField c C f) x - CutoffWeak.realMainField c f x = _
  rw [CutoffWeak.global_real_composition c C hC hInv Z hZ f]
  abel

theorem q_original (s : ℤ) (f : Test A.dimension r) :
    originalOp (CutoffWeak.qObject c C hC hInv s).value f = CutoffWeak.qField c C f := by
  funext x
  rw [show (CutoffWeak.qObject c C hC hInv s).value =
    (fun x ξ => Composition.action r
      (I07FourierCore.q (I07FourierCore.complexifyCoefficients C) c.middle.value
        (CutoffGeometry.highFrequency A.dimension) x ξ)) by rfl]
  rw [originalOp_matrix]
  rfl

theorem b_original (s : ℤ) (f : Test A.dimension r) :
    originalOp (CutoffWeak.bObject c C hC hInv Z hZ s).value f = CutoffWeak.bField c C Z f := by
  funext x
  rw [show (CutoffWeak.bObject c C hC hInv Z hZ s).value =
    (fun x ξ => Composition.action r
      (I07FourierCore.b (I07FourierCore.complexifyCoefficients C)
        (fun x => I07FourierCore.complexifyMatrix (Z x)) c.middle.value
        (CutoffGeometry.highFrequency A.dimension) x ξ)) by rfl]
  rw [originalOp_matrix]
  rfl

theorem opposite_q_test (s : ℤ) (f : Test A.dimension r) :
    (CutoffWeak.qObject c C hC hInv s).oppositeOperator
      (SignedTests.insertion A.dimension r (-s-1) f) =
        SignedTests.insertion A.dimension r (-s) (QSmooth.qTest c C hC hInv f) := by
  apply opposite_insertion
  · rw [q_original]
    exact (QSmooth.qField_smooth c C hC hInv f).continuous
  · rw [q_original]
    exact CutoffWeak.qField_compact c C f
  · intro x
    rw [q_original]
    rfl

theorem opposite_b_test (s : ℤ) (f : Test A.dimension r) :
    (CutoffWeak.bObject c C hC hInv Z hZ s).oppositeOperator
      (SignedTests.insertion A.dimension r (-s-1) f) =
        SignedTests.insertion A.dimension r (-s) (bTest c C hC hInv Z hZ f) := by
  apply opposite_insertion
  · rw [b_original]
    exact CutoffWeak.bField_continuous c C hC hInv Z hZ f
  · rw [b_original]
    exact CutoffWeak.bField_compact c C Z f
  · intro x
    rw [b_original,bTest_apply]
    rfl

end P053.TestComposition
