import P040FourPositiveFactorSupport
import P040OriginalPointExt

universe uRaw36

/-! Independent original PD05 support classes on the actual GP02 closed
X and its actual product. All geometry uses the same retained Raw. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GC02 DG01 DG01.RationalCap DG07 P040DG03 PD04 PD05 PD06 P040FourOrientation P040OriginalXSupport
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "Y" => originalXTop x d n raw
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : SecondCountableTopology XX := (actualGP02 x d n raw).secondCountable
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

def originalXPositiveProductChart (p : Y × Y) : OpenPartialHomeomorph (Y × Y) (V 8) :=
  fourProductChart (originalXPhysicalTopForm x d n raw) p

theorem originalXPositiveProductChart_mem (p : Y × Y) :
    p ∈ (originalXPositiveProductChart x d n raw p).source :=
  fourProductChart_mem (originalXPhysicalTopForm x d n raw) p

def originalXProductOrientation : ∀ p : Y × Y, supportH 8 ({p} : Set (Y × Y)) :=
  primitivePointOrientation 8 literalEightClass
    (originalXPositiveProductChart x d n raw) (originalXPositiveProductChart_mem x d n raw)

theorem originalX_positive_product_support
    (K W : Set (Y × Y)) (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ L : Set (Y × Y), K ⊆ interior L ∧ IsCompact L ∧ L ⊆ W ∧
      Subsingleton (supportH 9 L) ∧ allPointRestrictionInjective 8 L ∧
      ∃ z : supportH 8 L, positiveReadback (X:=Y × Y) 8 (originalXProductOrientation x d n raw) z :=
  positive_four_product_support (originalXPhysicalTopForm x d n raw)
    (originalXMetric x d n raw).metric (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm (originalXMetric x d n raw).metric_pos K W hK hW hKW

theorem originalX_whole_product_support :
    Subsingleton (supportH 9 (univ : Set (Y × Y))) ∧
      allPointRestrictionInjective 8 (univ : Set (Y × Y)) ∧
      ∃! z : supportH 8 (univ : Set (Y × Y)),
        positiveReadback (X:=Y × Y) 8 (originalXProductOrientation x d n raw) z := by
  obtain ⟨L,cov,_,_,h9,h8,z,hz⟩ := originalX_positive_product_support x d n raw
    univ univ isCompact_univ isOpen_univ Subset.rfl
  have eq : L = univ := subset_antisymm (subset_univ _) (cov.trans interior_subset)
  subst L
  refine ⟨h9,h8,z,hz,?_⟩
  intro w hw
  exact h8 _ _ (fun p => (hw p).trans (hz p).symm)

theorem originalX_allPointRestrictionInjective4 : allPointRestrictionInjective 4 (univ : Set Y) :=
  (positive_four_whole (originalXPhysicalTopForm x d n raw)
    (originalXMetric x d n raw).metric (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm (originalXMetric x d n raw).metric_pos).2.1

theorem originalX_homology4_ext (a b : AbsoluteH Y 4)
    (same : ∀ p : Y, (absoluteRestriction Y 4 {p}).hom a = (absoluteRestriction Y 4 {p}).hom b) : a=b := by
  apply (absoluteToUnivSupport Y 4).toLinearEquiv.injective
  apply originalX_allPointRestrictionInjective4 x d n raw
  intro p
  exact same p.val

theorem originalX_product_homology8_ext (a b : AbsoluteH (Y × Y) 8)
    (same : ∀ p : Y × Y, (absoluteRestriction (Y × Y) 8 {p}).hom a =
      (absoluteRestriction (Y × Y) 8 {p}).hom b) : a=b := by
  apply (absoluteToUnivSupport (Y × Y) 8).toLinearEquiv.injective
  apply (originalX_whole_product_support x d n raw).2.1
  intro p
  exact same p.val

#print axioms originalX_positive_product_support
#print axioms originalX_allPointRestrictionInjective4
#print axioms originalX_product_homology8_ext
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
