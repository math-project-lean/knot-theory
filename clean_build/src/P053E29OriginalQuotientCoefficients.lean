import P053E29OriginalQuotientAtlas
import P053E29OriginalFlatSignedFoundation
/-! The original rank-three metric-Lie coefficient system on the physical
finite quotient. Its nontrivial Cartan/LOWER action is the existing GG26
action, now explicitly present in the native deck and arrow fields. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry Geometry.GG26CanonicalFibre GG28Construction GG29Construction
open P037OriginalFlat P043RotationQuotientAtlas NativeFiniteJets

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type} [TopologicalSpace M] {m : ℕ} (D : LinearCover M m n)

local notation "A" => atlas D
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "T" => signedTransport x d S hS hAb anchor D26

def adjoint : NativeAdjointData A V where
  finiteDimensional _ := inferInstance
  dimension _ := cap_rank_three S hS hAb anchor
  bracket _ := capBracket S hS hAb anchor
  bracket_skew _ := capBracket_skew S hS hAb anchor
  bracket_jacobi _ := capBracket_jacobi S hS hAb anchor
  deck _ := T
  deck_zero _ := signedTransport_zero x d S hS hAb anchor D26
  deck_add _ := signedTransport_add x d S hS hAb anchor D26
  deck_inner _ := signedTransport_metric x d S hS hAb anchor D26
  deck_bracket _ := signedTransport_bracket x d S hS hAb anchor D26
  orientationForm _ := capOrientation S hS hAb anchor
  orientation_nonzero _ := capOrientation_nonzero S hS hAb anchor
  deck_orientation _ k v := by
    rw [capOrientation_original,capOrientation_original]
    exact signedTransport_orientation x d S hS hAb anchor D26 k _ _ _
  transition k _ := T k
  transition_smooth _ := contDiffOn_const
  transition_inner k _ _ := signedTransport_metric x d S hS hAb anchor D26 k
  transition_bracket k _ _ := signedTransport_bracket x d S hS hAb anchor D26 k

def adjointLaws : NativeAdjointLaws A (laws D) V (adjoint x d S hS hAb anchor D26 D) where
  identity i z hz v := by
    simp only [nativeFibres_cast]
    exact signedTransport_zero x d S hS hAb anchor D26 v
  inverse k z hz v := by
    simp only [nativeFibres_cast]
    exact signedTransport_inverse x d S hS hAb anchor D26 k v
  compose k l h z hz hw v := by
    simp only [nativeFibres_cast]
    exact signedTransport_add x d S hS hAb anchor D26 l k v
  deck i k z hz v := by
    simp only [nativeFibres_cast]
    rfl
  orientation k z hz v := by
    change capOrientation S hS hAb anchor (fun j => T k (v j))=
      capOrientation S hS hAb anchor v
    rw [capOrientation_original,capOrientation_original]
    exact signedTransport_orientation x d S hS hAb anchor D26 k _ _ _

def ordered (q : ℕ) : NativeOrderedTensorData A V
    (adjoint x d S hS hAb anchor D26 D) q :=
  orderedData A V (adjoint x d S hS hAb anchor D26 D) q

def alternating (q : ℕ) : NativeAlternatingTensorData A V
    (adjoint x d S hS hAb anchor D26 D) q :=
  alternatingData A V (adjoint x d S hS hAb anchor D26 D) q

theorem coefficient_parallel (a : (A).Arrow) (z : (A).Model) :
    fderiv ℝ (fun y => ((adjoint x d S hS hAb anchor D26 D).transition a y).toContinuousLinearMap) z=0 := by
  simp [adjoint]

theorem flatCoefficients_arrow (a : (A).Arrow) (z : (A).Model)
    (w : (A).Model) (v : InitialFibre x d S hS hAb anchor) :
    (adjoint x d S hS hAb anchor D26 D).transition a z
        (flatCoefficients x d S hS hAb anchor A ((A).sourceChart a) z w v)=
      fderiv ℝ (fun y => ((adjoint x d S hS hAb anchor D26 D).transition a y).toContinuousLinearMap) z w v +
        flatCoefficients x d S hS hAb anchor A ((A).targetChart a) ((A).arrow a z)
          ((A).derivative a z w) ((adjoint x d S hS hAb anchor D26 D).transition a z v) := by
  simp [P037OriginalFlat.flatCoefficients,adjoint]

variable [T2Space M]

/-- The original zero flat coefficients and actual metric Levi-Civita slots. -/
def connection (g : NativeMetricData A) : LocalConnectionCoefficients A V where
  coefficient := flatCoefficients x d S hS hAb anchor A
  christoffel := P026LC.nativeLC A g


#check connection
#print axioms connection

theorem first_arrow (g : NativeMetricData A) : ActualFirstCovariantArrowLaw
    (adjoint x d S hS hAb anchor D26 D) (connection x d S hS hAb anchor D g) := by
  intro q f hf hF a z hz v
  let B := adjoint x d S hS hAb anchor D26 D
  let R := ordered x d S hS hAb anchor D26 D
  have hr : ∀ y∈(A).arrowDomain a,
      f ((A).targetChart a) ((A).arrow a y)=(R q).overlap a y (f ((A).sourceChart a) y) := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro w
    rw [(R q).overlap_apply a y hy]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      hF a y hy (fun j => ((A).derivative a y).symm (w j))
  have ho := P026NativeTensorOperator.operator_preserves_arrow A g V B
    (flatCoefficients x d S hS hAb anchor A) (R q) (R (q+1)) a z hz
    (f ((A).sourceChart a)) (f ((A).targetChart a)) (hf _) (hf _) hr
    (flatCoefficients_arrow x d S hS hAb anchor D26 D a z)
  change orderedFlatDerivative x d S hS hAb anchor A g ((A).targetChart a)
      (f ((A).targetChart a)) ((A).arrow a z)=
    (R (q+1)).overlap a z (orderedFlatDerivative x d S hS hAb anchor A g
      ((A).sourceChart a) (f ((A).sourceChart a)) z) at ho
  rw [P039FlatSignedSource.derivative_eq_I02,P039FlatSignedSource.derivative_eq_I02] at ho
  change (NativeFiniteJets.orderedCovariantTensor (connection x d S hS hAb anchor D g)
      ((A).targetChart a) (f ((A).targetChart a)) ((A).arrow a z))
        (fun j => (A).derivative a z (v j))=
    B.transition a z ((NativeFiniteJets.orderedCovariantTensor
      (connection x d S hS hAb anchor D g) ((A).sourceChart a) (f ((A).sourceChart a)) z) v)
  have hc : connection x d S hS hAb anchor D g =
      P039FlatSignedSource.coefficients x d S hS hAb anchor A g := rfl
  rw [hc,ho,(R (q+1)).overlap_apply a z hz]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl

#print axioms adjoint
#print axioms adjointLaws
#print axioms first_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043QuotientCoefficients
