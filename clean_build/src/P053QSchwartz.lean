import P053OscillatorySmooth
import P046CutoffWeakApplication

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
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs

namespace P053.QSmooth
open P046 P046.Composition

/-- Smoothness of the actual I07 integral, proved from separate finite
spatial jet bounds, rather than assumed as an operator regularity port. -/
theorem original_Op_contDiff {d r : ℕ}
    (q : Point d → Point d → Mat r)
    (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ N, ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y => q y ξ) x‖ ≤ B)
    (u : SchwartzMap (Point d) (Fibre r)) :
    ContDiff ℝ ∞ (I07FourierCore.Op q u) := by
  let restrict : (Fibre r →L[ℂ] Fibre r) →L[ℝ] (Fibre r →L[ℝ] Fibre r) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Fibre r) (Fibre r) ℝ ℝ).toContinuousLinearMap
  let act : Mat r →L[ℝ] (Fibre r →L[ℝ] Fibre r) :=
    restrict.comp ((action r).restrictScalars ℝ)
  have hp : ContDiff ℝ ∞ (Function.uncurry (phase (d := d))) := by
    change ContDiff ℝ ∞ (fun p : Point d × Point d => phase p.1 p.2)
    simp_rw [phase_readback]
    have hi : ContDiff ℝ ∞ (fun p : Point d × Point d => inner ℝ p.1 p.2) :=
      contDiff_fst.inner ℝ contDiff_snd
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)).mul contDiff_const).cexp
  have hpj (n : ℕ) (x ξ : Point d) :
      ‖iteratedFDeriv ℝ n (fun y => phase y ξ) x‖ ≤ ((2*Real.pi)*‖ξ‖)^n := by
    apply (OscillatorySmooth.phase_jet_bound (frequencyFunctional ξ)
      (fun y => phase_norm y ξ) n x).trans
    gcongr
    exact frequencyFunctional_norm_le ξ
  have haj : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ N, ∀ x ξ,
      ‖iteratedFDeriv ℝ n (fun y => act (q y ξ)) x‖ ≤ B := by
    intro N
    obtain ⟨B,hB,hbound⟩ := hj N
    refine ⟨‖act‖*B,mul_nonneg act.opNorm_nonneg hB,?_⟩
    intro n hn x ξ
    apply (act.norm_iteratedFDeriv_comp_left
      (hq.comp (contDiff_id.prodMk contDiff_const)).contDiffAt (by simp)).trans
    exact mul_le_mul_of_nonneg_left (hbound n hn x ξ) act.opNorm_nonneg
  have hs := OscillatorySmooth.integral_contDiff phase hp (2*Real.pi) (by positivity)
    hpj (fun x ξ => act (q x ξ)) (act.contDiff.comp hq) haj (𝓕 u)
  have he : I07FourierCore.Op q u = Composition.Op q (𝓕 u : SchwartzMap (Point d) (Fibre r)) := by
    funext x
    rw [← Composition.Op_original,Composition.original_fourierInput_eq]
  rw [he]
  exact hs

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r : ℕ}
  (c : NestedCutoffs A i K)
  (C : Fin A.dimension → A.Model → RealMat r)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
  (hInv : ∀ x ∈ A.domain i, ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients C) x ξ).det)

local notation "CC" => I07FourierCore.complexifyCoefficients C
local notation "ρ" => P046.CutoffGeometry.highFrequency A.dimension

include hC hInv in
theorem qField_smooth (f : P046.LocalTranspose.Test A.dimension r) :
    ContDiff ℝ ∞ (P046.CutoffWeak.qField c C f) := by
  apply original_Op_contDiff
  · exact P046.CompositionSymbolRegularity.q_highpass_joint_smooth CC c.middle.value
      (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
      c.middle.smooth c.middle.support_subset (P046.CutoffWeak.complexLeading_smooth C hC) hInv
  · intro N
    obtain ⟨B,hB,hjets⟩ := P046.SymbolBounds.q_finite_global_jet_bound CC c.middle.value
      (A.domain_open i) c.middle.compact_carrier c.middle.carrier_subset
      c.middle.smooth c.middle.support_subset (P046.CutoffWeak.complexLeading_smooth C hC) hInv N
    refine ⟨B,hB,?_⟩
    intro n hn x ξ
    apply (hjets n hn x ξ).trans
    apply mul_le_of_le_one_right hB
    rw [zpow_neg_one]
    simpa only [inv_one] using
      (inv_le_inv₀ (FourierWeights.bracket_pos ξ) zero_lt_one).mpr
        (FourierWeights.one_le_bracket ξ)

include hC hInv in
theorem realQField_smooth (f : P046.LocalTranspose.Test A.dimension r) :
    ContDiff ℝ ∞ (P046.CutoffWeak.realQField c C f) :=
  (coefficientRealPart r).contDiff.comp (qField_smooth c C hC hInv f)

/-- The genuine q integral is now a legal original Schwartz test. -/
def qTest (f : P046.LocalTranspose.Test A.dimension r) :
    P046.SignedTests.Test A.dimension r :=
  ((P046.CutoffWeak.qField_compact c C f).comp_left (map_zero (coefficientRealPart r))).toSchwartzMap
    (realQField_smooth c C hC hInv f)

@[simp] theorem qTest_apply (f : P046.LocalTranspose.Test A.dimension r) (x : A.Model) :
    qTest c C hC hInv f x = P046.CutoffWeak.realQField c C f x := rfl

theorem qTest_support (f : P046.LocalTranspose.Test A.dimension r) :
    tsupport (qTest c C hC hInv f) ⊆ c.middle.carrier :=
  P046.CutoffWeak.realQField_support c C f

end P053.QSmooth
