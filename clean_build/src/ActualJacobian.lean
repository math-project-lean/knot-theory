import FastBound
import FrameVolume
import GeometryNativeHodge

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9500
set_option synthInstance.maxHeartbeats 260000

open Set
open Topology
open MeasureTheory
open scoped Matrix

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109
open SourcePositiveMetricGram
open SourceEndpointContracts
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapGluing001
open SourceActualTwoCapCompact001
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : P026OriginalContext.C0 x d n S hn anchor)

theorem actual_jacobian (i : Q.D7.native.Chart) (z : Plane) (hz : z ∈ Q.D7.native.domain i) :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let R := P038Geometry.actualTangentFrameCLE Q.D8.metric i z
    let G := Q.D8.metric.tensor i z
    (0 < LinearMap.det R.toLinearEquiv.toLinearMap) ∧
      (∀ j, R (e j) = P038Geometry.actualTangentFrame Q.D8.metric i z j) ∧
      volumeFactor R = Real.sqrt (metricGram e.toBasis G).det ∧
      (↑(Q.D7.native.order i) : ℝ)⁻¹ * volumeFactor R =
        Analytic.W04.originalDensity x d n S anchor hn Q i z := by
  dsimp only
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let g := Q.D8.metric
  let R : Frame4 := P038Geometry.actualTangentFrameCLE g i z
  let G := g.tensor i z
  have hFrame (j : Fin 4) : R (e j) = P038Geometry.actualTangentFrame g i z j := by
    k036_done P038Geometry.coframeField_inverse_basis (Q.D7.native.domain i) (g.tensor i)
      (g.symmetric i) (g.positive i) e.toBasis z hz j
  have hColumns : (fun j : Fin 4 => R (e j)) = ⇑(P038Geometry.actualTangentBasis g i z) := by
    funext j
    change R (e j) = (e.toBasis.map R.toLinearEquiv) j
    rw [Module.Basis.map_apply] <;> rfl
  have hPos : 0 < LinearMap.det R.toLinearEquiv.toLinearMap := by
    have hBasisPos : 0 < (e.toBasis.toMatrix (fun j : Fin 4 => R (e j))).det := by
      rw [hColumns]
      exact P038Geometry.actualTangentFrameCLE_det_pos g i z hz
    exact (frame_det_read R) ▸ hBasisPos
  have hPair (v w : Plane) : inner ℝ (R.symm v) (R.symm w) = G v w := by
    k036_done P038Geometry.coframeField_pairing (Q.D7.native.domain i) (g.tensor i)
      (g.symmetric i) (g.positive i) e.toBasis z hz v w
  have hVolume : volumeFactor R = Real.sqrt (metricGram e.toBasis G).det :=
    volume_frame G R hPair
  let m : ℝ := Q.D7.native.order i
  have hm : m ≠ 0 := by
    change (↑(Q.D7.native.order i) : ℝ) ≠ 0
    exact_mod_cast (Q.D7.native.order_pos i).ne'
  have hOrder : m * Analytic.W04.originalDensity x d n S anchor hn Q i z =
      Real.sqrt (metricGram e.toBasis G).det :=
    P038Geometry.originalDensity_exact_order x d n S anchor hn Q i z
  have hDensity : m⁻¹ * volumeFactor R = Analytic.W04.originalDensity x d n S anchor hn Q i z := by
    rw [hVolume, ← hOrder, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  exact ⟨hPos, hFrame, hVolume, hDensity⟩

#print axioms actual_jacobian

end Knot036.Chart
end
