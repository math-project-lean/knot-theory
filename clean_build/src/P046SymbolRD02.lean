import P046SymbolExterior
import P037OriginalSignedFlat
import GeometryNativeHodge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open P038Geometry P037OriginalFlat P046.ExteriorSymbol

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

/-- Full graded original physical initial-fibre-valued exterior tensors on
the actual dimension-three boundary native atlas. -/
abbrev ActualGraded := Graded (E := (A).Model) (V := F0)

def metricDual (i : (A).Chart) (z : (A).Model) (ξ : (A).Model →L[ℝ] ℝ) : (A).Model :=
  frameDual (actualTangentBasis g i z) ξ

def covectorSquare (i : (A).Chart) (z : (A).Model) (ξ : (A).Model →L[ℝ] ℝ) : ℝ :=
  frameCovectorSquare (actualTangentBasis g i z) ξ

/-- The literal de Rham wedge-minus-metric-contraction, on all degrees. -/
def actualSymbol (i : (A).Chart) (z : (A).Model) (ξ : (A).Model →L[ℝ] ℝ)
    (form : ActualGraded x d S hS hAb anchor side) : ActualGraded x d S hS hAb anchor side :=
  clifford ξ (metricDual x d S hS side i z ξ) form

def actualInverse (i : (A).Chart) (z : (A).Model) (ξ : (A).Model →L[ℝ] ℝ)
    (form : ActualGraded x d S hS hAb anchor side) : ActualGraded x d S hS hAb anchor side :=
  cliffordInverse (actualTangentBasis g i z) ξ form

theorem metricDual_pairing (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (ξ : (A).Model →L[ℝ] ℝ) (v : (A).Model) :
    (g).tensor i z (metricDual x d S hS side i z ξ) v = ξ v := by
  let b := actualTangentBasis g i z
  have hgram (j k : Fin 3) : (g).tensor i z (b j) (b k) = if j = k then 1 else 0 := by
    have h := congrFun (congrFun (actualTangentBasis_metricGram g i z hz) j) k
    exact h
  have hb (k : Fin 3) : (g).tensor i z (metricDual x d S hS side i z ξ) (b k) = ξ (b k) := by
    change (g).tensor i z (∑ j : Fin 3, ξ (b j) • b j) (b k) = _
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hgram]
    simp
  have he : ((g).tensor i z (metricDual x d S hS side i z ξ)).toLinearMap = ξ.toLinearMap := by
    apply b.ext
    exact hb
  exact congrArg (fun L : (A).Model →ₗ[ℝ] ℝ => L v) he

theorem actual_square (i : (A).Chart) (z : (A).Model) (ξ : (A).Model →L[ℝ] ℝ)
    (form : ActualGraded x d S hS hAb anchor side) :
    actualSymbol x d S hS hAb anchor side i z ξ
      (actualSymbol x d S hS hAb anchor side i z ξ form) =
      -covectorSquare x d S hS side i z ξ • form :=
  clifford_frame_square (actualTangentBasis g i z) ξ form

theorem actual_covectorSquare_positive (i : (A).Chart) (z : (A).Model)
    (ξ : (A).Model →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    0 < covectorSquare x d S hS side i z ξ :=
  frameCovectorSquare_pos (actualTangentBasis g i z) ξ hξ

theorem actual_inverse_left (i : (A).Chart) (z : (A).Model)
    (ξ : (A).Model →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (form : ActualGraded x d S hS hAb anchor side) :
    actualInverse x d S hS hAb anchor side i z ξ
      (actualSymbol x d S hS hAb anchor side i z ξ form) = form :=
  clifford_inverse_left (actualTangentBasis g i z) ξ hξ form

theorem actual_inverse_right (i : (A).Chart) (z : (A).Model)
    (ξ : (A).Model →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (form : ActualGraded x d S hS hAb anchor side) :
    actualSymbol x d S hS hAb anchor side i z ξ
      (actualInverse x d S hS hAb anchor side i z ξ form) = form :=
  clifford_inverse_right (actualTangentBasis g i z) ξ hξ form

/-- Actual flat local exterior differential, original coefficient fibre,
and the derivative-first alternating operation agree literally. -/
theorem original_localExterior_symbol (q : ℕ) (z : (A).Model)
    (η : (A).Model → NativeAlternating 3 q F0)
    (ξ : (A).Model →L[ℝ] ℝ) (a : NativeAlternating 3 q F0)
    (hjet : fderiv ℝ η z = ξ.smulRight a) :
    localExterior x d S hS hAb anchor 3 q η z = wedge ξ a := by
  unfold localExterior extDeriv wedge
  rw [hjet]

/-- Frozen RD02 input is invoked on the actual 3D boundary and all exterior
degrees. Its later graph/domain conclusion is not part of this symbol port. -/
theorem E17_to_RD02_actual_call (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (ξ : (A).Model →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (form : ActualGraded x d S hS hAb anchor side) :
    (∀ v, (g).tensor i z (metricDual x d S hS side i z ξ) v = ξ v) ∧
    0 < covectorSquare x d S hS side i z ξ ∧
    actualSymbol x d S hS hAb anchor side i z ξ
      (actualSymbol x d S hS hAb anchor side i z ξ form) =
        -covectorSquare x d S hS side i z ξ • form ∧
    actualInverse x d S hS hAb anchor side i z ξ
      (actualSymbol x d S hS hAb anchor side i z ξ form) = form ∧
    actualSymbol x d S hS hAb anchor side i z ξ
      (actualInverse x d S hS hAb anchor side i z ξ form) = form :=
  ⟨metricDual_pairing x d S hS side i z hz ξ,
   actual_covectorSquare_positive x d S hS side i z ξ hξ,
   actual_square x d S hS hAb anchor side i z ξ form,
   actual_inverse_left x d S hS hAb anchor side i z ξ hξ form,
   actual_inverse_right x d S hS hAb anchor side i z ξ hξ form⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
