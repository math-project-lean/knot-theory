import P030W04NativeCoreNormalization
import I13OriginalNormalizedConjugation
import KnotHolonomy.P002I02.OriginalActualQuotients

/-! The exact inverse of the accepted GG37 normalization, on the SAME
full-native scalar and genuine SD core. This module supplies concrete laws
for the physical A07 assembly. It does not claim the physical jet bridge,
completion onto F_orig, or P036 completion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P036OriginalTargetNormalization
open NativeCompactCore NativeFiniteJets NativeTargetJets NativeExteriorJets
open NativeSobolevCompletion NativePositiveWeights NativeInvariantSmoothing
open KnotHolonomy.P007I13.GaugeTrace
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "T" => ActualNativeCores.Target A V B Ra H R0

/-- From the original half-ordered analytic norm to the raw ordered target.
Only the original core is changed; the raw cutoffJetMap is never rescaled. -/
def toOrdered : T ≃ₗ[ℝ] T := (Analytic.W04.coreU A V B R0 Ra H).symm

theorem toOrdered_formula (s : T) :
    toOrdered A V B R0 Ra H s = (-s.1, (Real.sqrt 2)⁻¹ • s.2) := rfl

@[simp] theorem normalize_toOrdered (s : T) :
    normalizeCore (toOrdered A V B R0 Ra H s) = s :=
  (Analytic.W04.coreU A V B R0 Ra H).apply_symm_apply s

@[simp] theorem toOrdered_normalize (s : T) :
    toOrdered A V B R0 Ra H (normalizeCore s) = s :=
  (Analytic.W04.coreU A V B R0 Ra H).symm_apply_apply s

/-- Actual scalar and alternating tensor readback on every chart point. -/
theorem toOrdered_native_values (s : T) (i : A.Chart) (x : A.Model) :
    (toOrdered A V B R0 Ra H s).1.val i x = -s.1.val i x ∧
    (toOrdered A V B R0 Ra H s).2.val.val i x =
      (Real.sqrt 2)⁻¹ • s.2.val.val i x := ⟨rfl, rfl⟩

/-- The exact original Hodge operator still fixes the same alternating slot,
including axis points; no orientation assumption is used in this law. -/
theorem toOrdered_selfDual (s : T) (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) :
    H.star i x ((toOrdered A V B R0 Ra H s).2.val.val i x) =
      (toOrdered A V B R0 Ra H s).2.val.val i x :=
  (toOrdered A V B R0 Ra H s).2.property i x hx

theorem toOrdered_same_support (s : T) (K : Set M)
    (hK : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K →
      s.1.val i x = 0 ∧ s.2.val.val i x = 0) :
    ∀ i x, x ∈ A.domain i → A.projection i x ∉ K →
      (toOrdered A V B R0 Ra H s).1.val i x = 0 ∧
      (toOrdered A V B R0 Ra H s).2.val.val i x = 0 := by
  intro i x hx hp
  obtain ⟨h0,h2⟩ := hK i x hx hp
  change -s.1.val i x = 0 ∧ (Real.sqrt 2)⁻¹ • s.2.val.val i x = 0
  rw [h0,h2,neg_zero,smul_zero]
  exact ⟨rfl,rfl⟩

theorem toOrdered_deck (s : T) (i : A.Chart) (d : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    (toOrdered A V B R0 Ra H s).1.val i (A.deck i d x) =
      R0.toNativeLinearTransport.deck i d x ((toOrdered A V B R0 Ra H s).1.val i x) ∧
    (toOrdered A V B R0 Ra H s).2.val.val i (A.deck i d x) =
      Ra.toNativeLinearTransport.deck i d x ((toOrdered A V B R0 Ra H s).2.val.val i x) :=
  ⟨(toOrdered A V B R0 Ra H s).1.property.2.1.1 i d x hx,
    (toOrdered A V B R0 Ra H s).2.val.property.2.1.1 i d x hx⟩

theorem toOrdered_overlap (s : T) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    (toOrdered A V B R0 Ra H s).1.val (A.targetChart a) (A.arrow a x) =
      R0.toNativeLinearTransport.overlap a x
        ((toOrdered A V B R0 Ra H s).1.val (A.sourceChart a) x) ∧
    (toOrdered A V B R0 Ra H s).2.val.val (A.targetChart a) (A.arrow a x) =
      Ra.toNativeLinearTransport.overlap a x
        ((toOrdered A V B R0 Ra H s).2.val.val (A.sourceChart a) x) :=
  ⟨(toOrdered A V B R0 Ra H s).1.property.2.1.2 a x hx,
    (toOrdered A V B R0 Ra H s).2.val.property.2.1.2 a x hx⟩

/-- Weight transport commutes with this exact inverse normalization. -/
theorem toOrdered_weight (w : BaseWeight A) (s : T) :
    toOrdered A V B R0 Ra H (targetEquiv R0 Ra H w s) =
      targetEquiv R0 Ra H w (toOrdered A V B R0 Ra H s) := by
  apply Prod.ext
  · change -(coreEquiv R0.toNativeLinearTransport w s.1) =
      coreEquiv R0.toNativeLinearTransport w (-s.1)
    rw [map_neg]
  · change (Real.sqrt 2)⁻¹ • sdEquiv Ra H w s.2 =
      sdEquiv Ra H w ((Real.sqrt 2)⁻¹ • s.2)
    exact ((sdEquiv Ra H w).map_smul (Real.sqrt 2)⁻¹ s.2).symm

variable (R2 : NativeOrderedTensorData A V B 2)
  (C : LocalConnectionCoefficients A V)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

theorem scalar_every_jet (s : T) (k : ℕ) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) :
    nativeJetAtLinear (Rq := R0) C hA hΓ k i x hx
      (toOrdered A V B R0 Ra H s).1 =
      -nativeJetAtLinear (Rq := R0) C hA hΓ k i x hx s.1 :=
  (nativeJetAtLinear (Rq := R0) C hA hΓ k i x hx).map_neg s.1

/-- Every actual covariant derivative slot has the inverse square-root
factor, including the reference and Levi-Civita corrections inside C. -/
theorem two_every_jet (s : T) (k : ℕ) (i : A.Chart)
    (x : A.Model) (hx : x ∈ A.domain i) :
    nativeJetAtLinear (Rq := R2) C hA hΓ k i x hx
        (Analytic.W04.twoCoreInclusion A V B Ra R2 H
          (toOrdered A V B R0 Ra H s).2) =
      (Real.sqrt 2)⁻¹ • nativeJetAtLinear (Rq := R2) C hA hΓ k i x hx
        (Analytic.W04.twoCoreInclusion A V B Ra R2 H s.2) :=
  ((nativeJetAtLinear (Rq := R2) C hA hΓ k i x hx).comp
    (Analytic.W04.twoCoreInclusion A V B Ra R2 H)).map_smul (Real.sqrt 2)⁻¹ s.2

section FinitePhysicalIntegrals
variable (g : NativeMetricData A) (m : ℕ) {ι : Type*} [Fintype ι]
  (chart : ι → A.Chart) (cutoff density : ι → A.Model → ℝ)
  (μ : ι → MeasureTheory.Measure A.Model)
  [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
  (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a x, 0 ≤ cutoff a x)
  (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
local notation "FO" => finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
  hA hΓ hc hcompact hsub hd hcut hden
local notation "FE" => finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
  hA hΓ hc hcompact hsub hd hcut hden

/-- Equality of the literal original finite-jet integral forms in the
exterior-to-ordered direction required by the physical target map. -/
theorem finite_jet_energy (s : T) :
    (FO).inner (toOrdered A V B R0 Ra H s) (toOrdered A V B R0 Ra H s) =
      (FE).inner s s := by
  have h := Analytic.W04.finite_jet_integral_energy A V B R0 Ra R2 H g C hA hΓ m
    chart cutoff density μ hc hcompact hsub hd hcut hden
    (toOrdered A V B R0 Ra H s)
  change (FE).inner (normalizeCore (toOrdered A V B R0 Ra H s))
    (normalizeCore (toOrdered A V B R0 Ra H s)) = _ at h
  rw [normalize_toOrdered] at h
  exact h.symm

theorem finite_jet_completion_norm_sq (s : T) :
    ‖coreInsertion FO (toOrdered A V B R0 Ra H s)‖^2 =
      ‖coreInsertion FE s‖^2 := by
  rw [coreInsertion_norm_sq,coreInsertion_norm_sq]
  exact finite_jet_energy A V B R0 Ra H R2 C hA hΓ g m chart cutoff density μ
    hc hcompact hsub hd hcut hden s
end FinitePhysicalIntegrals

section ActualI13Readback
variable (L : NativeAtlasLaws A) (BL : NativeAdjointLaws A L V B)
  (g : NativeMetricData A) (hCov : ActualFirstCovariantArrowLaw B C)
  (R1 : NativeOrderedTensorData A V B 1) (HL : NativeHodgeTwoLaws A V B Ra H)
local notation "N" => I13OriginalNormalizedConjugation.normalizedCore L BL C g hA hΓ
  hCov R0 R1 R2 Ra H HL
local notation "P" => I13OriginalNormalizedConjugation.ordinaryCore L BL C g hA hΓ
  hCov R0 R1 R2 Ra H HL
local notation "Nw" => I13OriginalNormalizedConjugation.conjugatedNormalizedCore L BL C g hA hΓ
  hCov R0 R1 R2 Ra H HL
local notation "Pw" => I13OriginalNormalizedConjugation.conjugatedOrdinaryCore L BL C g hA hΓ
  hCov R0 R1 R2 Ra H HL

theorem actual_I13_inverse (s : ActualNativeCores.Source A V B R1) :
    toOrdered A V B R0 Ra H (N s) = P s :=
  toOrdered_normalize A V B R0 Ra H (P s)

theorem actual_I13_conjugated_inverse (w : BaseWeight A)
    (s : ActualNativeCores.Source A V B R1) :
    toOrdered A V B R0 Ra H (Nw w s) = Pw w s :=
  toOrdered_normalize A V B R0 Ra H (Pw w s)

/-- The two original physical conventions, with exact scalar sign and
unaveraged alternation, after the accepted normalized operator is consumed. -/
theorem actual_I13_inverse_readback (s : ActualNativeCores.Source A V B R1)
    (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    (toOrdered A V B R0 Ra H (N s)).1.val i x Fin.elim0 =
      metricTrace g i x (orderedCovariantTensor C i (s.val i) x) ∧
    (toOrdered A V B R0 Ra H (N s)).2.val.val i x =
      nativeSelfDualProjection A V H i x
        (realAlternationLinear A.dimension 2 (V i) (orderedCovariantTensor C i (s.val i) x)) := by
  rw [actual_I13_inverse]
  exact ⟨I13OriginalNormalizedConjugation.ordinaryCore_scalar L BL C g hA hΓ hCov
      R0 R1 R2 Ra H HL s i x hx,
    I13OriginalNormalizedConjugation.ordinaryCore_sd L BL C g hA hΓ hCov
      R0 R1 R2 Ra H HL s i x hx⟩
end ActualI13Readback

#print axioms toOrdered
#print axioms toOrdered_selfDual
#print axioms scalar_every_jet
#print axioms two_every_jet
#print axioms finite_jet_energy
#print axioms finite_jet_completion_norm_sq
#print axioms actual_I13_inverse
#print axioms actual_I13_inverse_readback
#print axioms actual_I13_conjugated_inverse
end P036OriginalTargetNormalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306
