import FamilyCovariantBase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Quotient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function MeasureTheory
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P038.FamilyJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {q : ℕ} {R : NativeLinearTransport A (fun i => NativeOrdered A.dimension q (V i))}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)

theorem familyJetPairing_smooth
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R)
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (m : ℕ) (i : A.Chart) :
    ContDiffOn ℝ ∞ (familyJetPairing C g s t m i) (A.domain i) := by
  classical
  unfold familyJetPairing
  apply ContDiffOn.sum
  intro k hk
  exact nativeOrderedPairing_smooth g i _ _
    (familyJet_smooth C s hC hΓ k i) (familyJet_smooth C t hC hΓ k i)

def familyLocalPairing (m : ℕ) (i : A.Chart) (χ ρ : A.Model → ℝ)
    (μ : Measure A.Model)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R) : ℝ :=
  (A.order i : ℝ)⁻¹ * ∫ x, localizedChartEnergy (A.domain i) χ ρ
    (familyJetPairing C g s t m i) x ∂μ

theorem familyLocalPairing_integrand_integrable (m : ℕ) (i : A.Chart) (χ ρ : A.Model → ℝ)
    (μ : Measure A.Model) [IsFiniteMeasureOnCompacts μ]
    (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hχ : Continuous χ) (hcompact : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ A.domain i) (hρ : ContinuousOn ρ (A.domain i))
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R) :
    Integrable (localizedChartEnergy (A.domain i) χ ρ (familyJetPairing C g s t m i)) μ :=
  localizedChartEnergy_integrable (A.domain i) (A.domain_open i) χ ρ
    (familyJetPairing C g s t m i) hχ hcompact hρ
    (familyJetPairing_smooth C g s t hC hΓ m i).continuousOn hχU μ

end P038.FamilyJets
