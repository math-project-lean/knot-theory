import P053E29OriginalLocalQuotientAtlas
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
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry Geometry.GG26CanonicalFibre GG28Construction GG29Construction
open P037OriginalFlat P043LocalQuotientAtlas NativeFiniteJets

universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  {X : Type v} [TopologicalSpace X] (D : CoverData I C base X)

local notation "A" => atlas I C base D
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "T" => signedTransport x d S hS hAb anchor D26

def adjoint : NativeAdjointData A V where
  finiteDimensional _ := inferInstance
  dimension _ := cap_rank_three S hS hAb anchor
  bracket _ := capBracket S hS hAb anchor
  bracket_skew _ := capBracket_skew S hS hAb anchor
  bracket_jacobi _ := capBracket_jacobi S hS hAb anchor
  deck i k := T (D.localIndex i k)
  deck_zero i v := by
    change T (D.localIndex i 0) v=v
    rw [map_zero]
    exact signedTransport_zero x d S hS hAb anchor D26 v
  deck_add i k l v := by
    change T (D.localIndex i (k+l)) v=T (D.localIndex i k) (T (D.localIndex i l) v)
    rw [map_add]
    exact signedTransport_add x d S hS hAb anchor D26 _ _ v
  deck_inner i k := signedTransport_metric x d S hS hAb anchor D26 (D.localIndex i k)
  deck_bracket i k := signedTransport_bracket x d S hS hAb anchor D26 (D.localIndex i k)
  orientationForm _ := capOrientation S hS hAb anchor
  orientation_nonzero _ := capOrientation_nonzero S hS hAb anchor
  deck_orientation i k v := by
    rw [capOrientation_original,capOrientation_original]
    exact signedTransport_orientation x d S hS hAb anchor D26 (D.localIndex i k) _ _ _
  transition k _ := T k.shift
  transition_smooth _ := contDiffOn_const
  transition_inner k _ _ := signedTransport_metric x d S hS hAb anchor D26 k.shift
  transition_bracket k _ _ := signedTransport_bracket x d S hS hAb anchor D26 k.shift

def adjointLaws : NativeAdjointLaws A (laws I C base D) V (adjoint x d S hS hAb anchor D26 I C base D) where
  identity i z hz v := by
    simp only [nativeFibres_cast]
    exact signedTransport_zero x d S hS hAb anchor D26 v
  inverse k z hz v := by
    simp only [nativeFibres_cast]
    exact signedTransport_inverse x d S hS hAb anchor D26 k.shift v
  compose k l h z hz hw v := by
    simp only [nativeFibres_cast]
    exact signedTransport_add x d S hS hAb anchor D26 l.shift k.shift v
  deck i k z hz v := by
    simp only [nativeFibres_cast]
    rfl
  orientation k z hz v := by
    change capOrientation S hS hAb anchor (fun j => T k.shift (v j))=
      capOrientation S hS hAb anchor v
    rw [capOrientation_original,capOrientation_original]
    exact signedTransport_orientation x d S hS hAb anchor D26 k.shift _ _ _

def ordered (q : ℕ) : NativeOrderedTensorData A V
    (adjoint x d S hS hAb anchor D26 I C base D) q :=
  orderedData A V (adjoint x d S hS hAb anchor D26 I C base D) q

def alternating (q : ℕ) : NativeAlternatingTensorData A V
    (adjoint x d S hS hAb anchor D26 I C base D) q :=
  alternatingData A V (adjoint x d S hS hAb anchor D26 I C base D) q

theorem coefficient_parallel (a : (A).Arrow) (z : (A).Model) :
    fderiv ℝ (fun y => ((adjoint x d S hS hAb anchor D26 I C base D).transition a y).toContinuousLinearMap) z=0 := by
  simp [adjoint]

theorem flatCoefficients_arrow (a : (A).Arrow) (z : (A).Model)
    (w : (A).Model) (v : InitialFibre x d S hS hAb anchor) :
    (adjoint x d S hS hAb anchor D26 I C base D).transition a z
        (flatCoefficients x d S hS hAb anchor A ((A).sourceChart a) z w v)=
      fderiv ℝ (fun y => ((adjoint x d S hS hAb anchor D26 I C base D).transition a y).toContinuousLinearMap) z w v +
        flatCoefficients x d S hS hAb anchor A ((A).targetChart a) ((A).arrow a z)
          ((A).derivative a z w) ((adjoint x d S hS hAb anchor D26 I C base D).transition a z v) := by
  simp [P037OriginalFlat.flatCoefficients,adjoint]

variable [T2Space X]

/-- The original zero flat coefficients and actual metric Levi-Civita slots. -/
def connection (g : NativeMetricData A) : LocalConnectionCoefficients A V where
  coefficient := flatCoefficients x d S hS hAb anchor A
  christoffel := P026LC.nativeLC A g


/-- The exact original flat derivative and the current fixed I02 slots agree.
This preserves the genuine quotient signed adjoint; only the transparent
zero-flat connection presentation is identified. -/
theorem derivative_eq_covariant (g : NativeMetricData A) {q : ℕ} (i : (A).Chart)
    (f : (A).Model → NativeOrdered (A).dimension q (InitialFibre x d S hS hAb anchor))
    (z : (A).Model) :
    orderedFlatDerivative x d S hS hAb anchor A g i f z =
      orderedCovariantTensor (connection x d S hS hAb anchor I C base D g) i f z := by
  exact P039FlatSignedSource.derivative_eq_I02 x d S hS hAb anchor A g i f z

#check connection
#print axioms connection

theorem first_arrow (g : NativeMetricData A) : ActualFirstCovariantArrowLaw
    (adjoint x d S hS hAb anchor D26 I C base D) (connection x d S hS hAb anchor I C base D g) := by
  intro q f hf hF a z hz v
  let B := adjoint x d S hS hAb anchor D26 I C base D
  let R := ordered x d S hS hAb anchor D26 I C base D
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
    (flatCoefficients_arrow x d S hS hAb anchor D26 I C base D a z)
  change orderedFlatDerivative x d S hS hAb anchor A g ((A).targetChart a)
      (f ((A).targetChart a)) ((A).arrow a z)=
    (R (q+1)).overlap a z (orderedFlatDerivative x d S hS hAb anchor A g
      ((A).sourceChart a) (f ((A).sourceChart a)) z) at ho
  rw [derivative_eq_covariant,derivative_eq_covariant] at ho
  change (NativeFiniteJets.orderedCovariantTensor (connection x d S hS hAb anchor I C base D g)
      ((A).targetChart a) (f ((A).targetChart a)) ((A).arrow a z))
        (fun j => (A).derivative a z (v j))=
    B.transition a z ((NativeFiniteJets.orderedCovariantTensor
      (connection x d S hS hAb anchor I C base D g) ((A).sourceChart a) (f ((A).sourceChart a)) z) v)
  rw [ho,(R (q+1)).overlap_apply a z hz]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl

#print axioms adjoint
#print axioms adjointLaws
#print axioms first_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LocalQuotientCoefficients
