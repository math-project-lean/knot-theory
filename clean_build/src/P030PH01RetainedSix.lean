import P030GG38ActualQuarter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 20000
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function MeasureTheory Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P026Connection P026Hodge
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 Geometry.GG13Physical
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7


open KnotHolonomy.ContractRevision20261029 NativeCurvatureTraceFourForm
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds

/-- Quarter of the actual adjoint wedge, in the ORIGINAL complementary six
order (01,02,03,23,31,12). No normalization by physical volume yet. -/
def quarterCurvatureSix (i : Q.D7.native.Chart) (z : E4) (w : Fin 4 → E4) : ℝ :=
  ∑ j : Fin 6,
    quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction i
      ((P).D32.curvature i z ![w (pairFirst j), w (pairSecond j)])
      ((P).D32.curvature i z ![w (pairFirst (complementaryPair j)),
        w (pairSecond (complementaryPair j))])

/-- The literal same D32 lower matrices in the identical six-slot order. -/
def signedLowerCurvatureSix (i : Q.D7.native.Chart) (z : E4) (w : Fin 4 → E4) : ℝ :=
  ∑ j : Fin 6,
    let v := GG32Data.signed056 (P).D32 i z (w (pairFirst j)) (w (pairSecond j))
    let u := GG32Data.signed056 (P).D32 i z
      (w (pairFirst (complementaryPair j))) (w (pairSecond (complementaryPair j)))
    (Matrix.trace (toMatrixLower v * toMatrixLower u)).re

/-- Exact CP005 applied at each of the six true curvature pair terms. -/
theorem quarterCurvatureSix_eq_signedLower (i : Q.D7.native.Chart) (z : E4) (w : Fin 4 → E4) :
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w =
      signedLowerCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w := by
  unfold quarterCurvatureSix signedLowerCurvatureSix
  refine Finset.sum_congr rfl ?_
  intro j _
  exact actual_GG38_quarterAdjoint_pair x d n S hS hAb pos anchor hn Q hReduction i z _ _ _ _

/-- The two retained tangent slots and the same original fibre are already
identified by real, literal native curvature recovery. This statement only
quantifies a representative of the unchanged original S.reference. -/
theorem signedLowerCurvatureSix_retained_physical
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i)
    (w : Fin 4 → E4) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    signedLowerCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i (L z.val) w =
      physicalCurvatureTraceFourForm S.bundle Fref (coverPoint n (S.atlas.charts p).chart z)
        (fun j => coverTangent n (S.atlas.charts p).chart z (L.symm (w j))) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  let q := coverPoint n (S.atlas.charts p).chart z
  let v := fun j => coverTangent n (S.atlas.charts p).chart z (L.symm (w j))
  change signedLowerCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i (L z.val) w =
    physicalCurvatureTraceFourForm S.bundle Fref q v
  have hc (u t : E4) :
      E i ((P).D32.curvature i (L z.val) ![u,t]) =
        (S.atlas.charts p).fiberIsometry z
          (Fref q ![coverTangent n (S.atlas.charts p).chart z (L.symm u),
            coverTangent n (S.atlas.charts p).chart z (L.symm t)]) := by
    have hh := GG32Data.retained_true_slots (P).D32 i p a hi (L z.val) hz u t
    change E i ((P).D32.curvature i (L z.val) ![u,t]) =
      P026Curvature.retainedCurvature x d S hS p (L.symm (L z.val)) ![L.symm u,L.symm t] at hh
    rw [L.symm_apply_apply z.val] at hh
    exact hh.trans (P026Curvature.retainedCurvature_original_readback
      x d S hS Fref hFref p z (L.symm u) (L.symm t))
  rw [physicalCurvatureTraceFourForm, traceTwoTwoFourForm_eq_original_six]
  unfold signedLowerCurvatureSix
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [GG32Data.actual_GG38_matrix (P).D32, hc, modelMatrix_traceProduct,
    realTraceProduct_isometry, v, q] <;> rfl

/-- The actual CP005 invariant quarter result, not a replacement model, equals
the original represented reference 4-form on the true retained tangent map. -/
theorem quarterCurvatureSix_retained_physical
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i)
    (w : Fin 4 → E4) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i (L z.val) w =
      physicalCurvatureTraceFourForm S.bundle Fref (coverPoint n (S.atlas.charts p).chart z)
        (fun j => coverTangent n (S.atlas.charts p).chart z (L.symm (w j))) :=
  (quarterCurvatureSix_eq_signedLower x d n S hS hAb pos anchor hn Q hReduction i _ w).trans
    (signedLowerCurvatureSix_retained_physical x d n S hS hAb pos anchor hn Q hReduction
      Fref hFref i p a hi z hz w)

#print axioms quarterCurvatureSix
#print axioms signedLowerCurvatureSix
#print axioms quarterCurvatureSix_eq_signedLower
#print axioms signedLowerCurvatureSix_retained_physical
#print axioms quarterCurvatureSix_retained_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030Original
