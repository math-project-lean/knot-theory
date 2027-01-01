import P040SigmaPositiveProductSupport
import P040SigmaOriginalProductCycle

universe uRaw36

/-! The actual Sigma product's independent positive TE06 class is also
constructible from original PD05 finite supports. Any specified TE06 class
with the same positive normalization is equal to this one. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
open Set Function Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07 PD05 PD06
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local instance : ChartedSpace (PD04.V 2) (OriginalSigma x d raw.completion) :=
  originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,PD04.V 2) ∞ (OriginalSigma x d raw.completion) :=
  originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (OriginalSigma x d raw.completion) :=
  originalSigma_compact x d raw.completion
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

def originalSigmaProductOrientation : ∀ q : Y × Y, supportH 4 ({q} : Set (Y × Y)) :=
  primitivePointOrientation 4 PD04.literalFourClass
    (originalSigmaPositiveProductChart x d n raw)
    (originalSigmaPositiveProductChart_mem x d n raw)

theorem originalSigma_positive_product_support
    (K W : Set (Y × Y)) (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ L : Set (Y × Y), K ⊆ interior L ∧ IsCompact L ∧ L ⊆ W ∧
      Subsingleton (supportH 5 L) ∧ allPointRestrictionInjective 4 L ∧
      ∃ z : supportH 4 L,
        positiveReadback (X:=Y × Y) 4 (originalSigmaProductOrientation x d n raw) z :=
  P040SigmaSupport.positive_surface_product_support (originalSigmaOrientation x d n raw)
    (originalSigmaMetric x d n raw).metric (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm (originalSigmaMetric x d n raw).metric_pos K W hK hW hKW

theorem originalSigma_whole_product_support :
    Subsingleton (supportH 5 (univ : Set (Y × Y))) ∧
      allPointRestrictionInjective 4 (univ : Set (Y × Y)) ∧
      ∃! z : supportH 4 (univ : Set (Y × Y)),
        positiveReadback (X:=Y × Y) 4 (originalSigmaProductOrientation x d n raw) z := by
  obtain ⟨L,cov,_,_,h5,h4,z,hz⟩ := originalSigma_positive_product_support x d n raw
    univ univ isCompact_univ isOpen_univ Subset.rfl
  have eq : L = univ := subset_antisymm (subset_univ _) (cov.trans interior_subset)
  subst L
  refine ⟨h5,h4,z,hz,?_⟩
  intro w hw
  exact h4 _ _ (fun p => (hw p).trans (hz p).symm)

theorem originalTE06PositiveProduct_exists : Nonempty (TE06OriginalPositiveProduct x d n raw) := by
  have h := absolutePositiveUnique (Y × Y) 4 (originalSigmaProductOrientation x d n raw)
    (originalSigma_whole_product_support x d n raw).2.2
  obtain ⟨w,hw,_⟩ := h
  exact ⟨⟨w,hw⟩⟩

def originalTE06PositiveProduct : TE06OriginalPositiveProduct x d n raw :=
  Classical.choice (originalTE06PositiveProduct_exists x d n raw)

theorem originalSigmaProductClass_ext (a b : AbsoluteH (Y × Y) 4)
    (same : ∀ q : Y × Y, (absoluteRestriction (Y × Y) 4 {q}).hom a =
      (absoluteRestriction (Y × Y) 4 {q}).hom b) : a=b := by
  apply (absoluteToUnivSupport (Y × Y) 4).toLinearEquiv.injective
  apply (originalSigma_whole_product_support x d n raw).2.1
  intro q
  exact same q.val

theorem TE06OriginalPositiveProduct.same_original_class
    (F : TE06OriginalPositiveProduct x d n raw) :
    F.productClass = (originalTE06PositiveProduct x d n raw).productClass := by
  apply originalSigmaProductClass_ext x d n raw
  intro q
  exact (F.positive q).trans ((originalTE06PositiveProduct x d n raw).positive q).symm

#print axioms originalSigma_positive_product_support
#print axioms originalSigma_whole_product_support
#print axioms originalTE06PositiveProduct
#print axioms TE06OriginalPositiveProduct.same_original_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
