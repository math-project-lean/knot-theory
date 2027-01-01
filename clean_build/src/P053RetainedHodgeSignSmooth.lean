import P053RetainedHodgeReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set
open scoped ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeNormalFullCoverOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
namespace P053.RetainedHodge
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

theorem sign_smooth (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (sign S i) (originalNativeDomain S i) := by
  cases i with
  | inl p => exact actualNormalFullCoverOrientationSign_contDiffOn S.completion n (S.atlas.charts p).chart
  | inr a => exact regularSign_smooth S a

#print axioms sign_smooth
end P053.RetainedHodge
