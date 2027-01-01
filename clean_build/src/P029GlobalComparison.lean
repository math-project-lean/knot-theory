import P029FiniteCechComparison
import P029AugmentationSquare

universe uRaw36

/-! Global original de Rham comparison from the two actual augmentations
and the finite original Čech integration comparison. No global comparison
hypothesis is an input. The representative and primitive witnesses remain
on the original SC01 forms and AD06 admissible cochains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Global
open SC01 DR01 SC20Actual P029FiniteFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

private theorem comparison_congr
    {A B : ℕ → Type*} [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
    {dA : ∀ q, A q →+ A (q+1)} {dB : ∀ q, B q →+ B (q+1)}
    {f g : ∀ q, A q →+ B q} (h : f = g)
    (w : ComparisonWitness A B dA dB f) : ComparisonWitness A B dA dB g :=
  h ▸ w

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q, AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q, Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q, AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q, Module ℂ (Erel x d n hn q) := relativeMods x d n hn

local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

local instance : ∀q, AddCommGroup (P029Absolute.Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q, Module ℂ (P029Absolute.Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q, AddCommGroup (P029RelativeCoordinates.Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q, Module ℂ (P029RelativeCoordinates.Total x d n hn raw q) := fun _ => inferInstance

include raw

/-- Actual SC22 integration is a comparison on global absolute cochains.
Both positive cocycle lifts and kernel primitives come from the concrete
finite Čech comparison and the original proved AD05 augmentation. -/
theorem absolute_comparison : ComparisonWitness
    (fun q => OmegaF x d n hn q)
    (fun q => (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (absoluteDifferential x d n hn q).toAddMonoidHom)
    (fun q => (absoluteIntegralLinear x d n hn q).toAddMonoidHom) := by
  have hTotal := comparison_comp
    (fun q => OmegaF x d n hn q)
    (fun q => P029Absolute.Total x d n hn raw q)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (P029Absolute.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029Absolute.inclusion x d n hn raw q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.absoluteIntegral x d n hn raw q).toAddMonoidHom)
    (P029Absolute.inclusion_chain x d n hn raw)
    (P029FiniteCech.absolute_native_chain x d n hn raw)
    (P029Absolute.augmentation_comparison x d n hn raw)
    (P029FiniteCech.absolute_native_comparison x d n hn raw)
  have hSquare :
      (fun q => (P029TotalIntegration.absoluteIntegral x d n hn raw q).toAddMonoidHom.comp
        (P029Absolute.inclusion x d n hn raw q).toAddMonoidHom) =
      (fun q => (P029Augmentation.pullback (P029AD05Dual.absoluteAugmentation x d n hn raw) q).toAddMonoidHom.comp
        (absoluteIntegralLinear x d n hn q).toAddMonoidHom) := by
    funext q
    apply AddMonoidHom.ext
    intro a
    exact P029AugmentationSquare.absolute x d n hn raw q a
  have hTarget := comparison_congr hSquare hTotal
  exact comparison_cancel_target
    (fun q => OmegaF x d n hn q)
    (fun q => (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (absoluteDifferential x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (absoluteIntegralLinear x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.pullback (P029AD05Dual.absoluteAugmentation x d n hn raw) q).toAddMonoidHom)
    (fun q a => LinearMap.congr_fun (absolute_chain x d n hn q) a)
    (P029Augmentation.pullback_chain (P029AD05Dual.absoluteAugmentation x d n hn raw))
    hTarget (P029Augmentation.absolute_comparison x d n hn raw)

/-- The same global comparison on the unchanged original SC01 trace kernel,
using the original relative quotient augmentation and relative local map. -/
theorem relative_comparison : ComparisonWitness
    (fun q => Erel x d n hn q)
    (fun q => (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (relativeDifferential x d n hn q).toAddMonoidHom)
    (fun q => (relativeIntegralLinear x d n hn q).toAddMonoidHom) := by
  have hTotal := comparison_comp
    (fun q => Erel x d n hn q)
    (fun q => P029RelativeCoordinates.Total x d n hn raw q)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (P029RelativeCoordinates.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029RelativeCoordinates.inclusion x d n hn raw q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.relativeIntegral x d n hn raw q).toAddMonoidHom)
    (P029RelativeCoordinates.inclusion_chain x d n hn raw)
    (P029FiniteCech.relative_native_chain x d n hn raw)
    (P029RelativeCoordinates.augmentation_comparison x d n hn raw)
    (P029FiniteCech.relative_native_comparison x d n hn raw)
  have hSquare :
      (fun q => (P029TotalIntegration.relativeIntegral x d n hn raw q).toAddMonoidHom.comp
        (P029RelativeCoordinates.inclusion x d n hn raw q).toAddMonoidHom) =
      (fun q => (P029Augmentation.pullback (P029AD05Dual.relativeAugmentation x d n hn raw) q).toAddMonoidHom.comp
        (relativeIntegralLinear x d n hn q).toAddMonoidHom) := by
    funext q
    apply AddMonoidHom.ext
    intro a
    exact P029AugmentationSquare.relative x d n hn raw q a
  have hTarget := comparison_congr hSquare hTotal
  exact comparison_cancel_target
    (fun q => Erel x d n hn q)
    (fun q => (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (relativeDifferential x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (relativeIntegralLinear x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.pullback (P029AD05Dual.relativeAugmentation x d n hn raw) q).toAddMonoidHom)
    (fun q a => LinearMap.congr_fun (relative_chain x d n hn q) a)
    (P029Augmentation.pullback_chain (P029AD05Dual.relativeAugmentation x d n hn raw))
    hTarget (P029Augmentation.relative_comparison x d n hn raw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Global
