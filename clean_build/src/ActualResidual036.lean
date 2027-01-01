import P053KernelApplication
import SpinResidual
import ReadResidual036
import PhysicalTensor036
import ChartConnection
import ActualFrames036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11000

open Set Filter Topology MeasureTheory
open scoped ContDiff Topology BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness NativeFiniteJets

private theorem readDifference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] RGB) (Y Z : NativeOrdered 4 2 E) (a : ℝ) (j k : Fin 4) (r : Plane)
    (v w : Fibre) (p q : RGB)
    (h : readCol k v = a • tensorRead e (takeSlot (Y - Z) j) r)
    (hY : tensorRead e (takeSlot Y j) r = p)
    (hZ : tensorRead e (takeSlot Z j) r = q)
    (hread : a • (p - q) = readCol k w) : readCol k v = readCol k w := by
  rw [h,takeSlot_sub,map_sub]
  change a • (tensorRead e (takeSlot Y j) r - tensorRead e (takeSlot Z j) r) = _
  rw [hY,hZ]
  exact hread

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "Q" => w.Q
local notation "A" => w.Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR

open Gaussian
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (N).D28.native


local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q

local notation "SpinF" => spinResidual x d n S hS hAb pos anchor hn w hR

theorem physical_residual (i : w.Q.D7.native.Chart) (z : Plane) (hz : z ∈ (A).domain i)
    (v : Fibre) (j : Fin 4) :
    (SpinF) i z v j = spinLift (frameConn ((ΓFr) i) ((RFr) i) z (unit j)) v +
      logHalf ((HH) i) z (unit j) • v := by
  let T : Plane → NativeOrdered 4 1 ((F) i) := fun y => (SI) i y v
  let e := (clr) i
  let R : Plane → Frame4 := (RFr) i
  let Γ : TangentConn := (ΓFr) i
  let f := fun y => tensorRead e (T y)
  let h := (HH) i
  have hd := actual_frames x d n S anchor hn w i
  have hnz := hd.domain.mem_nhds hz
  have hTS : ContDiffOn ℝ ∞ T ((A).domain i) :=
    (P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i).clm_apply
      contDiffOn_const
  have ht := (hTS.contDiffAt hnz).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ f z :=
    ((tensorRead e).contDiff.comp_contDiffOn hTS).contDiffAt hnz |>.differentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝 z, ∀ k, h y • f y (R y (unit k)) = readCol k v :=
    (hd.domain.eventually_mem hz).mono (fun y hy =>
      physical_const_read x d n S hS hAb pos anchor hn w hR i y hy v)
  let Y : NativeOrdered 4 2 ((F) i) := orderedDerivativeTensor T z
  let Z : NativeOrdered 4 2 ((F) i) := tangentConnectionTensor (Conn) i z (T z)
  apply readCol_ext
  intro k
  have hj := read_residual f h R Γ v z hf ((hd.half.contDiffAt hnz).differentiableAt (by simp))
    (hd.pos z hz) ((hd.fr.contDiffAt hnz).differentiableAt (by simp)) (hd.skew z hz)
    he (unit j) k
  have hY : tensorRead e (takeSlot Y j) (R z (unit k)) = fderiv ℝ f z (unit j) (R z (unit k)) :=
    tensorRead_derivative e T z ht j _
  have hZ : tensorRead e (takeSlot Z j) (R z (unit k)) = f z (Γ z (unit j) (R z (unit k))) :=
    physical_tangent_read x d n S hS hAb pos anchor hn w hR i z (T z) _ j
  let hread := physical_tensor_read x d n S hS hAb pos anchor hn w hR i z hz
    (takeSlot (Y - Z) j) k
  p053_kernel_application (readDifference e Y Z (h z) j k (R z (unit k))
    ((SpinF) i z v j) (spinLift (frameConn Γ R z (unit j)) v + logHalf h z (unit j) • v)
    (fderiv ℝ f z (unit j) (R z (unit k))) (f z (Γ z (unit j) (R z (unit k)))))
    [hread,hY,hZ,hj]
#print axioms physical_residual
end Knot036.Chart
end
