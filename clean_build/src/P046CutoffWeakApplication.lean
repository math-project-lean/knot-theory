import P046CutoffCoefficientData
import P046CutoffIntegralRegularity
import P046CutoffHighpass
import P046CompositionDistribution

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Function Filter FourierTransform
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs

namespace P046.CutoffWeak
open I07FourierCore LocalTranspose
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r : ℕ}
  (c : NestedCutoffs A i K)
  (C : Fin A.dimension → A.Model → Composition.RealMat r)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
  (hInv : ∀ x ∈ A.domain i, ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (p1dag (complexifyCoefficients C) x ξ).det)
local notation "CC" => complexifyCoefficients C
local notation "ρ" => CutoffGeometry.highFrequency A.dimension

include hC in
theorem complexLeading_smooth (j : Fin A.dimension) :
    ContDiffOn ℝ ∞ (CC j) (A.domain i) :=
  SymbolFourier.complexifyCLM.contDiff.comp_contDiffOn (hC j)

def qField (f : Test A.dimension r) : A.Model → ComplexCoefficient r :=
  OpQ CC c.middle.value ρ (complexifySchwartz A.dimension r f)

def realQField (f : Test A.dimension r) (x : A.Model) : NativeE r :=
  coefficientRealPart r (qField c C f x)

def outerLeading : Fin A.dimension → CompactCoefficient A.dimension r :=
  fun j => cutoffMatrixCoefficient c.outer (C j) (hC j)

include hC hInv in
theorem qField_differentiable (f : Test A.dimension r) : Differentiable ℝ (qField c C f) := by
  intro x
  exact (CompositionSymbolRegularity.original_OpQ_hasFDerivAt CC c.middle.value
    (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv
    (complexifySchwartz A.dimension r f) x).differentiableAt

include hC hInv in
theorem qField_continuous_fderiv (f : Test A.dimension r) :
    Continuous (fderiv ℝ (qField c C f)) := by
  obtain ⟨B,hB,hq,hdq⟩ := CompositionSymbolRegularity.q_uniform_first_jet_bound CC c.middle.value
    (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv
  have hs := CompositionSymbolRegularity.q_highpass_joint_smooth CC c.middle.value
    (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv
  have hds := SymbolRegularity.q_spatialFDeriv_joint_smooth CC c.middle.value ρ hs
  apply Composition.original_Op_fderiv_continuous (q CC c.middle.value ρ)
    (complexifySchwartz A.dimension r f) hs.continuous hds.continuous B B hq hdq
  intro ξ x
  exact ((hs.comp (f := fun z : A.Model => (z,ξ))
    (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt

include hC hInv in
theorem realQField_differentiable (f : Test A.dimension r) : Differentiable ℝ (realQField c C f) :=
  (coefficientRealPart r).differentiable.comp (qField_differentiable c C hC hInv f)

include hC hInv in
theorem realQField_continuous_fderiv (f : Test A.dimension r) :
    Continuous (fderiv ℝ (realQField c C f)) := by
  have he (x : A.Model) : fderiv ℝ (realQField c C f) x =
      (coefficientRealPart r).comp (fderiv ℝ (qField c C f) x) :=
    ((coefficientRealPart r).hasFDerivAt.comp x (qField_differentiable c C hC hInv f x).hasFDerivAt).fderiv
  change Continuous (fun x => fderiv ℝ (realQField c C f) x)
  simp_rw [he]
  exact continuous_const.clm_comp (qField_continuous_fderiv c C hC hInv f)

theorem qField_support (f : Test A.dimension r) : tsupport (qField c C f) ⊆ c.middle.carrier :=
  (CutoffGeometry.original_OpQ_support CC c.middle.value ρ _).trans c.middle.support_subset

theorem qField_compact (f : Test A.dimension r) : HasCompactSupport (qField c C f) :=
  c.middle.compact_carrier.of_isClosed_subset (isClosed_tsupport _) (qField_support c C f)

theorem realQField_support (f : Test A.dimension r) : tsupport (realQField c C f) ⊆ c.middle.carrier :=
  (tsupport_comp_subset (map_zero (coefficientRealPart r)) (qField c C f)).trans (qField_support c C f)

variable (C₀ : A.Model → Composition.RealMat r)
  (hC₀ : ContDiffOn ℝ ∞ C₀ (A.domain i))
local notation "ZZ" => (fun y => complexifyMatrix (C₀ y))

include hC₀ in
theorem complexZero_smooth : ContDiffOn ℝ ∞ ZZ (A.domain i) :=
  SymbolFourier.complexifyCLM.contDiff.comp_contDiffOn hC₀

def bField (f : Test A.dimension r) : A.Model → ComplexCoefficient r :=
  OpB CC ZZ c.middle.value ρ (complexifySchwartz A.dimension r f)

def realBField (f : Test A.dimension r) (x : A.Model) : NativeE r :=
  coefficientRealPart r (bField c C C₀ f x)

def outerZero : CompactCoefficient A.dimension r := cutoffMatrixCoefficient c.outer C₀ hC₀

def actualTestTranspose : Test A.dimension r →L[ℝ] Test A.dimension r :=
  formalTranspose (outerLeading c C hC) (outerZero c C₀ hC₀)

def mainField (f : Test A.dimension r) (x : A.Model) : ComplexCoefficient r :=
  (c.middle.value x : ℂ) •
    Op (fun _ ξ => (ρ ξ : ℂ) • (1 : Mat r)) (complexifySchwartz A.dimension r f) x

def realMainField (f : Test A.dimension r) (x : A.Model) : NativeE r :=
  coefficientRealPart r (mainField c f x)

theorem bField_support (f : Test A.dimension r) : tsupport (bField c C C₀ f) ⊆ c.middle.carrier :=
  (CutoffGeometry.original_OpB_support CC ZZ c.middle.value ρ _).trans c.middle.support_subset

theorem bField_compact (f : Test A.dimension r) : HasCompactSupport (bField c C C₀ f) :=
  c.middle.compact_carrier.of_isClosed_subset (isClosed_tsupport _) (bField_support c C C₀ f)

theorem realBField_support (f : Test A.dimension r) : tsupport (realBField c C C₀ f) ⊆ c.middle.carrier :=
  (tsupport_comp_subset (map_zero (coefficientRealPart r)) (bField c C C₀ f)).trans (bField_support c C C₀ f)

include hC hC₀ hInv in
theorem bField_continuous (f : Test A.dimension r) : Continuous (bField c C C₀ f) := by
  have hs := CompositionSymbolRegularity.q_highpass_joint_smooth CC c.middle.value
    (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv
  have hb := SymbolRegularity.b_joint_smooth CC ZZ c.middle.value ρ
    (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset c.middle.support_subset
    (complexLeading_smooth C hC) (complexZero_smooth C₀ hC₀) hs
  obtain ⟨B,hB,hjets⟩ := SymbolBounds.b_finite_global_jet_bound CC ZZ c.middle.value
    (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
    c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC)
    (complexZero_smooth C₀ hC₀) hInv 0
  apply Composition.original_Op_continuous (b CC ZZ c.middle.value ρ)
    (complexifySchwartz A.dimension r f) hb.continuous B
  intro x ξ
  have hj := hjets 0 le_rfl x ξ
  rw [norm_iteratedFDeriv_zero] at hj
  apply hj.trans
  apply mul_le_of_le_one_right hB
  rw [zpow_neg_one]
  simpa only [inv_one] using (inv_le_inv₀ (FourierWeights.bracket_pos ξ) zero_lt_one).mpr
    (FourierWeights.one_le_bracket ξ)

include hC hC₀ hInv in
theorem global_real_composition (f : Test A.dimension r) (x : A.Model) :
    differential (outerLeading c C hC) (outerZero c C₀ hC₀) (realQField c C f) x =
      realMainField c f x + realBField c C C₀ f x := by
  by_cases hx : x ∈ c.middle.carrier
  · have hcoef : differential (outerLeading c C hC) (outerZero c C₀ hC₀) (realQField c C f) x =
        Composition.realDifferential C C₀ (realQField c C f) x := by
      simp only [differential,outerLeading,outerZero,
        cutoffMatrixCoefficient_on_middle c _ _ x hx,realMatrixAction_apply,Composition.realDifferential]
    have hc := CompositionSymbolRegularity.original_q_composition CC c.middle.value
      (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
      c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv ZZ
      (complexifySchwartz A.dimension r f) x (c.middle.carrier_subset hx)
    have hr := Composition.differential_realPart C C₀ (qField c C f) x
      (qField_differentiable c C hC hInv f x)
    change coefficientRealPart r (Composition.differential CC ZZ (qField c C f) x) =
      Composition.realDifferential C C₀ (realQField c C f) x at hr
    rw [hcoef,← hr]
    change coefficientRealPart r (Composition.differential CC ZZ
      (OpQ CC c.middle.value ρ (complexifySchwartz A.dimension r f)) x) = _
    rw [hc,map_add]
    rfl
  · have hu0 : realQField c C f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (realQField_support c C f h))
    have hdu0 : fderiv ℝ (realQField c C f) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx ((tsupport_fderiv_subset ℝ).trans (realQField_support c C f) h))
    have hb0 : realBField c C C₀ f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (realBField_support c C C₀ f h))
    have hχ0 : c.middle.value x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (c.middle.support_subset h))
    simp [differential,hu0,hdu0,hb0,realMainField,mainField,hχ0]


theorem mainField_continuous (f : Test A.dimension r) : Continuous (mainField c f) := by
  have hs : Continuous (fun p : A.Model × A.Model => (ρ p.2 : ℂ) • (1 : Mat r)) :=
    ((Complex.ofRealCLM.continuous.comp (CutoffGeometry.highFrequency_smooth A.dimension).continuous).comp continuous_snd).smul continuous_const
  have hb (x ξ : A.Model) : ‖(ρ ξ : ℂ) • (1 : Mat r)‖ ≤ ‖(1 : Mat r)‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (CutoffGeometry.highFrequency_range A.dimension ξ).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (CutoffGeometry.highFrequency_range A.dimension ξ).2
  have hc := Composition.original_Op_continuous (fun (_ : A.Model) ξ => (ρ ξ : ℂ) • (1 : Mat r))
    (complexifySchwartz A.dimension r f) hs ‖(1 : Mat r)‖ hb
  exact (Complex.ofRealCLM.continuous.comp c.middle.smooth.continuous).smul hc

theorem mainField_compact (f : Test A.dimension r) : HasCompactSupport (mainField c f) := by
  apply HasCompactSupport.intro c.middle.compact_carrier
  intro x hx
  have hχ : c.middle.value x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (c.middle.support_subset h))
  simp only [mainField,hχ,Complex.ofReal_zero,zero_smul]

include hC hC₀ hInv in
/-- The original Fourier composition has been tested against the actual
compact-coefficient formal transpose, with every IBP hypothesis discharged. -/
theorem weak_original_integral (f g : Test A.dimension r) :
    (∫ x, inner ℂ (qField c C f x)
      (coefficientComplexify r (actualTestTranspose c C hC C₀ hC₀ g x))).re =
      (∫ x, inner ℂ (mainField c f x) (coefficientComplexify r (g x))).re +
      (∫ x, inner ℂ (bField c C C₀ f x) (coefficientComplexify r (g x))).re := by
  have hq := qField_differentiable c C hC hInv f
  have hqr := realQField_differentiable c C hC hInv f
  have hdqr := realQField_continuous_fderiv c C hC hInv f
  have hb := bField_continuous c C hC hInv C₀ hC₀ f
  rw [real_integral_pairing _ hq.continuous (qField_compact c C f),
    real_integral_pairing _ (mainField_continuous c f) (mainField_compact c f),
    real_integral_pairing _ hb (bField_compact c C C₀ f)]
  change (∫ x, inner ℝ (realQField c C f x) (actualTestTranspose c C hC C₀ hC₀ g x)) =
    (∫ x, inner ℝ (realMainField c f x) (g x)) +
      (∫ x, inner ℝ (realBField c C C₀ f x) (g x))
  unfold actualTestTranspose
  rw [← integral_differential_formalTranspose (outerLeading c C hC) (outerZero c C₀ hC₀)
    (realQField c C f) hqr hdqr g]
  simp_rw [global_real_composition c C hC hInv C₀ hC₀ f,inner_add_left]
  apply integral_add
  · have h := integrable_inner_compact_right g (realMainField c f) g.continuous
      ((coefficientRealPart r).continuous.comp (mainField_continuous c f))
      ((mainField_compact c f).comp_left (map_zero (coefficientRealPart r)))
    simpa only [real_inner_comm] using h
  · have h := integrable_inner_compact_right g (realBField c C C₀ f) g.continuous
      ((coefficientRealPart r).continuous.comp hb)
      ((bField_compact c C C₀ f).comp_left (map_zero (coefficientRealPart r)))
    simpa only [real_inner_comm] using h

def qObject (s : ℤ) : SymbolOperator.FiniteSymbol A.dimension r r s :=
  SymbolFinite.qFinite C c.middle.value (A.domain_open i) c.middle.compact_carrier
    c.middle.carrier_subset c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv s

def bObject (s : ℤ) : SymbolOperator.FiniteSymbol A.dimension r r s :=
  SymbolFinite.bFinite C c.middle.value (A.domain_open i) c.middle.compact_carrier
    c.middle.carrier_subset c.middle.smooth c.middle.support_subset (complexLeading_smooth C hC) hInv
    C₀ (complexZero_smooth C₀ hC₀) s

theorem signed_test_composition (s : ℤ) (f g : Test A.dimension r) :
    SignedTests.distribution A.dimension r (s+1)
      ((qObject c C hC hInv s).operator (SignedTests.insertion A.dimension r s f))
        (actualTestTranspose c C hC C₀ hC₀ g) =
    SignedTests.distribution A.dimension r s
      ((CutoffHighpass.ofNativeCutoff c.middle).operator r s (SignedTests.insertion A.dimension r s f)) g +
    SignedTests.distribution A.dimension r (s+1)
      ((bObject c C hC hInv C₀ hC₀ s).operator (SignedTests.insertion A.dimension r s f)) g := by
  rw [(qObject c C hC hInv s).operator_distribution_I07
    (q CC c.middle.value ρ) rfl f (actualTestTranspose c C hC C₀ hC₀ g),
    (bObject c C hC hInv C₀ hC₀ s).operator_distribution_I07
      (b CC ZZ c.middle.value ρ) rfl f g,
    (CutoffHighpass.ofNativeCutoff c.middle).operator_distribution_mul_highpass r s f g]
  simpa only [qField,bField,mainField,OpQ,OpB,SymbolOperator.complexTest,
    CutoffHighpass.ofNativeCutoff, CutoffHighpass.SpatialCutoff.complex_real_smul,
    Composition.original_real_test_complexification, Composition.complexify_original] using
    weak_original_integral c C hC hInv C₀ hC₀ f g

/-- Exact E23 on every original signed completed chart. No test composition,
formal transpose, integration-by-parts, or bounded-extension premise remains. -/
theorem weak_signed_composition (s : ℤ) (u : P038.SignedFourier.Chart A.dimension r s)
    (g : Test A.dimension r) :
    SignedTests.distribution A.dimension r (s+1) ((qObject c C hC hInv s).operator u)
      (actualTestTranspose c C hC C₀ hC₀ g) =
    SignedTests.distribution A.dimension r s ((CutoffHighpass.ofNativeCutoff c.middle).operator r s u) g +
    SignedTests.distribution A.dimension r (s+1) ((bObject c C hC hInv C₀ hC₀ s).operator u) g :=
  Composition.weak_composition_extension A.dimension r r r s
    (qObject c C hC hInv s).operator ((CutoffHighpass.ofNativeCutoff c.middle).operator r s)
    (bObject c C hC hInv C₀ hC₀ s).operator (actualTestTranspose c C hC C₀ hC₀).toLinearMap
    (signed_test_composition c C hC hInv C₀ hC₀ s) u g

end P046.CutoffWeak
