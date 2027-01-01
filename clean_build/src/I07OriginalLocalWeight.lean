import I07OriginalLocalAtlas
import I07OriginalCoverWeight
import I07InvariantWeightDescent

/-! The original S.weight descended through the literal original local atlas.
Its lift, projection value, positivity and derivatives are proved from the
original Regular condition and actual deck-fibre law. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open I07OriginalLocalAtlas I07InvariantWeightDescent

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
  (s : Completion.Surface disk)

def originalWeight : Base S s → ℝ :=
  descend (atlas S s) () (projection_surjective S s)
    (I07OriginalCoverWeight.weight S hphi s)

theorem coverWeight_invariant (a : ZMod nu) (x : Model 4) (hx : x ∈ domain S s) :
    I07OriginalCoverWeight.weight S hphi s ((atlas S s).deck () a x) =
      I07OriginalCoverWeight.weight S hphi s x :=
  I07OriginalCoverWeight.weight_deck S hphi s (a.val : ℤ) x hx

theorem weight_projection (i : (atlas S s).Chart) (x : Model 4)
    (hx : x ∈ (atlas S s).domain i) :
    originalWeight S hphi s ((atlas S s).projection i x) =
      I07OriginalCoverWeight.weight S hphi s x :=
  descend_projection (atlas S s) () (projection_surjective S s)
    (I07OriginalCoverWeight.weight S hphi s) (coverWeight_invariant S hphi s) x hx

theorem weight_positive (q : Base S s) : 0 < originalWeight S hphi s q :=
  descend_positive (atlas S s) () (projection_surjective S s)
    (I07OriginalCoverWeight.weight S hphi s) (I07OriginalCoverWeight.weight_pos S hphi s) q

theorem weight_physical_readback
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    originalWeight S hphi s (projection S s z) =
      S.weight (coverPoint nu (S.atlas.charts s).chart z) := by
  exact (weight_projection S hphi s () z z.property.1).trans
    (I07OriginalCoverWeight.weight_readback S hphi s z)

theorem weightOnChart_differentiableAt (i : (atlas S s).Chart)
    (x : Model 4) (hx : x ∈ (atlas S s).domain i) :
    DifferentiableAt ℝ
      (I07NativeI06Coefficients.weightOnChart (originalWeight S hphi s) i) x :=
  descend_pullback_differentiableAt (atlas S s) () (projection_surjective S s)
    (I07OriginalCoverWeight.weight S hphi s) (coverWeight_invariant S hphi s) x hx
    (I07OriginalCoverWeight.weight_differentiableAt S hphi s x hx)

theorem weightOnChart_ne_zero (i : (atlas S s).Chart) (x : Model 4) :
    I07NativeI06Coefficients.weightOnChart (originalWeight S hphi s) i x ≠ 0 :=
  ne_of_gt (weight_positive S hphi s ((atlas S s).projection i x))

theorem weightOnChart_fderiv (i : (atlas S s).Chart)
    (x : Model 4) (hx : x ∈ (atlas S s).domain i) :
    fderiv ℝ (I07NativeI06Coefficients.weightOnChart (originalWeight S hphi s) i) x =
      fderiv ℝ (I07OriginalCoverWeight.weight S hphi s) x :=
  descend_pullback_fderiv (atlas S s) () (projection_surjective S s)
    (I07OriginalCoverWeight.weight S hphi s) (coverWeight_invariant S hphi s) x hx

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalWeight
