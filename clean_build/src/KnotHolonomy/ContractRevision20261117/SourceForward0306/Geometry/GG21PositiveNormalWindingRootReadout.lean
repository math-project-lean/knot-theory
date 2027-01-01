import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConsumerGG21
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open GG16 GG17 GG21LocalRootMonodromy GG21WithinGlobalReturn GG21PositiveAxisPoint

def operatorLowerCoefficient (T : AdjointModel → AdjointModel) : ℂ :=
  modelMatrix (T (originalNativeLowerRoot 1)) 1 0

theorem lower_action_pow (T : AdjointModel ≃ₗ[ℝ] AdjointModel) (a : ℂ)
    (hT : ∀ c, T (originalNativeLowerRoot c)=originalNativeLowerRoot (a*c))
    (n : ℕ) (c : ℂ) : (T^n) (originalNativeLowerRoot c)=originalNativeLowerRoot (a^n*c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change T ((T^n) (originalNativeLowerRoot c))=_
    rw [ih,hT,pow_succ']
    congr 1
    ring

theorem lower_action_inverse (T : AdjointModel ≃ₗ[ℝ] AdjointModel) (a : ℂ) (ha : a≠0)
    (hT : ∀ c, T (originalNativeLowerRoot c)=originalNativeLowerRoot (a*c)) (c : ℂ) :
    T⁻¹ (originalNativeLowerRoot c)=originalNativeLowerRoot (a⁻¹*c) := by
  apply T.injective
  change T (T.symm (originalNativeLowerRoot c))=_
  rw [T.apply_symm_apply,hT]
  congr 1
  field_simp

theorem lower_action_zpow (T : AdjointModel ≃ₗ[ℝ] AdjointModel) (a : ℂ) (ha : a≠0)
    (hT : ∀ c, T (originalNativeLowerRoot c)=originalNativeLowerRoot (a*c))
    (n : ℤ) (c : ℂ) : (T^n) (originalNativeLowerRoot c)=originalNativeLowerRoot (a^n*c) := by
  cases n with
  | ofNat n => simpa using lower_action_pow T a hT n c
  | negSucc n =>
    have h := lower_action_pow T⁻¹ a⁻¹ (lower_action_inverse T a ha hT) (n+1) c
    simpa only [zpow_negSucc,inv_pow] using h

theorem actual_coefficient_zpow (T : AdjointModel ≃ₗ[ℝ] AdjointModel) (a : ℂ) (ha : a≠0)
    (hT : ∀ c, T (originalNativeLowerRoot c)=originalNativeLowerRoot (a*c)) (n : ℤ) :
    operatorLowerCoefficient (fun v => (T^n) v)=a^n := by
  have h := congrArg (fun v : AdjointModel => modelMatrix v 1 0) (lower_action_zpow T a ha hT n 1)
  simpa only [operatorLowerCoefficient,originalNativeLowerRoot_lower_entry,mul_one] using h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

def actualPositiveLowerCoefficient : ℂ :=
  operatorLowerCoefficient (normalizedGlobalPositiveReturn S hS hAb anchor ε hε)

theorem actualPositiveLowerCoefficient_eq :
    actualPositiveLowerCoefficient S hS hAb anchor ε hε=(lowerGeneratorCharacter omega)⁻¹ := by
  unfold actualPositiveLowerCoefficient operatorLowerCoefficient
  rw [normalizedGlobalPositiveReturn_eq_inverse,
    actual_inverse_generator_originalLowerRoot S.bundle (S.atlas.charts (positiveAxisSurface (d:=d) anchor)),
    originalNativeLowerRoot_lower_entry,mul_one]

def actualPositiveLowerCircle : Circle :=
  ⟨actualPositiveLowerCoefficient S hS hAb anchor ε hε,mem_sphere_zero_iff_norm.mpr (by
    rw [actualPositiveLowerCoefficient_eq,norm_inv,lowerGeneratorCharacter_norm,inv_one])⟩

theorem actualPositiveLowerCircle_phase :
    (actualPositiveLowerCircle S hS hAb anchor ε hε : ℂ)=scalarRotation (-(4*Real.pi*omega)) := by
  change actualPositiveLowerCoefficient S hS hAb anchor ε hε=_
  rw [actualPositiveLowerCoefficient_eq]
  exact scalarRotation_inv _
#print axioms lower_action_zpow
#print axioms actual_coefficient_zpow
#print axioms actualPositiveLowerCircle
#print axioms actualPositiveLowerCircle_phase
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualRootReadout
