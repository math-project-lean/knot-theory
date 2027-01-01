import P053RefinedLinearCore
import P053PositiveFlatHodge
import P037RefinedHodgeReadout

/-! Full alternating-degree-two self-duality descends along the original
orientation-sign refinement. The proof uses the actual calibrated metric
Hodge covariance and the exact inverse-chart field readback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 160000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedHodgeDescent
open Geometry Geometry.GG26CanonicalFibre P037OriginalFlat P037NativeAtlas
open P037OrientedCharts P037OrientedMetric P037OrientedGeometry P053RefinedCore
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

section Pullback
universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Alt" => NativeAlternating 4 2 V

/-- Equality of complete two-form pullbacks cancels on all tangent slots. -/
theorem cancel_pullback (E : NativeE 4 ≃L[ℝ] NativeE 4) (a b : Alt)
    (h : a.compContinuousLinearMap E.symm.toContinuousLinearMap =
      b.compContinuousLinearMap E.symm.toContinuousLinearMap) : a = b := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun f : Alt => f (fun k => E (v k))) h
  change a (fun k => E.symm (E (v k))) = b (fun k => E.symm (E (v k))) at hv
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hv

/-- Covariant Hodge pullback carries genuine self-duality backwards. -/
theorem selfDual_of_pullback (E : NativeE 4 ≃L[ℝ] NativeE 4)
    (Hraw Hplus : Alt → Alt) (t r : Alt)
    (hcov : (Hraw t).compContinuousLinearMap E.symm.toContinuousLinearMap =
      Hplus (t.compContinuousLinearMap E.symm.toContinuousLinearMap))
    (hread : t.compContinuousLinearMap E.symm.toContinuousLinearMap = r)
    (hdual : Hplus r = r) : Hraw t = t :=
  cancel_pullback E (Hraw t) t
    (hcov.trans ((congrArg Hplus hread).trans (hdual.trans hread.symm)))
end Pullback

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source) (cal : CalibrationData I C)
  (ε : ι → NativeE 4 → ℝ)
  (hread : ∀ i (p : (C i).source), cal.sign i p = ε i (C i p.val))
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "plusG" => P037OrientedGeometry.metric I C cal cover g
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

include hread in
/-- The same original raw metric and orientation act on the unrefined core. -/
theorem unrefine_selfDual
    (s : AtlasCore x d S hS hAb anchor I
      (P037OrientedGeometry.charts I C cal)
      (P037OrientedGeometry.charts_cover I C cal cover) 2)
    (hs : ∀ a z, z ∈ (P037OrientedGeometry.charts I C cal a).target →
      (P053PositiveFlatHodge.hodge x d S hS hAb anchor I plusC plusCover plusG).star a z
        (s.val a z) = s.val a z)
    (i : ι) (z : NativeE 4) (hz : z ∈ (C i).target) :
    P037Hodge.calibratedHodge std (g.tensor i z) (ε i z)
      ((unrefineLinear x d S hS hAb anchor I C cover cal 2 s).val i z) =
      (unrefineLinear x d S hS hAb anchor I C cover cal 2 s).val i z := by
  obtain ⟨b,hb⟩ := raw_sign_cover I C cal i z hz
  let E := signEquiv (m:=4) b
  let t := (unrefineLinear x d S hS hAb anchor I C cover cal 2 s).val i z
  have ht : t = (s.val (i,b) (E z)).compContinuousLinearMap E.toContinuousLinearMap :=
    unrefineField_on x d S hS hAb anchor I C cover cal 2 s i b z hb
  have hr : t.compContinuousLinearMap E.symm.toContinuousLinearMap = s.val (i,b) (E z) := by
    rw [ht]
    apply ContinuousAlternatingMap.ext
    intro v
    change s.val (i,b) (E z) (fun k => E (E.symm (v k))) = s.val (i,b) (E z) v
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hp := (P053PositiveFlatHodge.readback x d S hS hAb anchor I plusC plusCover
    plusG (i,b) (E z) (s.val (i,b) (E z))).symm.trans (hs (i,b) (E z) hb)
  have hc := P037RefinedHodge.actual_hodge_readback I C cal.sign cal.locally_constant
    ε hread cover g (i,b) (E z) hb t
  have hc' : (P037Hodge.calibratedHodge std (g.tensor i z) (ε i z) t).compContinuousLinearMap
      E.symm.toContinuousLinearMap =
      P037Hodge.calibratedHodge std (refinedTensor I C cover g (i,b) (E z)) 1
        (t.compContinuousLinearMap E.symm.toContinuousLinearMap) := by
    simpa only [E, ContinuousLinearEquiv.symm_apply_apply] using hc
  exact selfDual_of_pullback E _ _ t _ hc' hr hp

#print axioms cancel_pullback
#print axioms selfDual_of_pullback
#print axioms unrefine_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedHodgeDescent
end
