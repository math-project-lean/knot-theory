import P053NativeCutoffEnergy
import P053NativeLocalizedStage
import P053NativeChartMeasure

/-! The actual compactly supported scalar localization has a global
finite-jet bound on the original native form. The coefficient budget is
proved from the same finite jets and compact chart; it is not an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxErrors 10
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

namespace P053.NativeBandBounds
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (q : ℕ) (Rq : NativeOrderedTensorData A V B q)
  (Lift : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hGamma : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : NativeFiniteJets.ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (mu : Measure M) [IsFiniteMeasureOnCompacts mu]
  (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (rank : ℕ) (coords : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE rank)
  (rho : M → ℝ)
  (hrho : ∀ j, ContDiffOn ℝ ∞ (fun z => rho (A.projection j z)) (A.domain j))
  (hcoord : ∀ z ∈ A.domain i, z ∉ K → rho (A.projection i z) = 0)
  (hsupp : tsupport rho ⊆ A.projection i '' K)

local notation "Core" => NativeCompactCore.Core A
  (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport
local notation "F" => RawAtlasScalarDescent.globalFiniteJetPreInner
  (R := Rq) Lift C g hC hGamma hCov m mu
local notation "energy" => RawAtlasScalarDescent.globalJetPairingField
  (R := Rq) Lift C g hC hGamma hCov m mu
local notation "loc" => NativeLocalizedStage.localize Rq i K rho hrho hcoord hsupp

include Lift C g hC hGamma hCov m mu rho hrho hcoord hsupp hK hKU coords in
theorem localization_global_energy_bound : ∃ c : ℝ, 0 < c ∧ ∀ a : Core,
    (F).inner (loc a).val (loc a).val ≤ c * (F).inner a a := by
  obtain ⟨c,hc,hbound⟩ := E28NativeCutoffEnergy.native_scalar_product_energy
    B C hC hGamma g i q m rank Rq K hK hKU coords
    (fun z => rho (A.projection i z)) (hrho i)
  refine ⟨c,hc,?_⟩
  intro a
  have hread : EqOn (coords ∘ (loc a).val.val i)
      (fun z => rho (A.projection i z) • coords (a.val i z)) (A.domain i) := by
    intro z hz
    simp only [Function.comp_apply,NativeLocalizedStage.localize_readback,map_smul]
  have hsupport := NativeChartMeasure.stage_global_energy_support Rq Lift C g hC hGamma hCov
    m mu i K hK hKU (loc a)
  have hpoint (p : M) : energy (loc a).val (loc a).val p ≤ c * energy a a p := by
    by_cases hp : p ∈ A.projection i '' K
    · obtain ⟨z,hz,rfl⟩ := hp
      rw [RawAtlasScalarDescent.globalJetPairingField_read Lift C g hC hGamma hCov m mu
        (loc a).val (loc a).val i z (hKU hz),
        RawAtlasScalarDescent.globalJetPairingField_read Lift C g hC hGamma hCov m mu a a i z (hKU hz)]
      exact hbound a (loc a).val hread z hz
    · have hz : energy (loc a).val (loc a).val p = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hp (hsupport h))
      rw [hz]
      exact mul_nonneg hc.le (RawAtlasScalarDescent.globalJetPairingField_nonneg
        Lift C g hC hGamma hCov m mu a p)
  have ha := (RawAtlasScalarDescent.globalJetPairingField_spec Lift C g hC hGamma hCov m mu a a).2.2.1
  have ht := (RawAtlasScalarDescent.globalJetPairingField_spec Lift C g hC hGamma hCov m mu
    (loc a).val (loc a).val).2.2.1
  change (∫ p, energy (loc a).val (loc a).val p ∂mu) ≤ c * ∫ p, energy a a p ∂mu
  exact (integral_mono ht (ha.const_mul c) hpoint).trans_eq (integral_const_mul c _)

#print axioms localization_global_energy_bound
end P053.NativeBandBounds
end
