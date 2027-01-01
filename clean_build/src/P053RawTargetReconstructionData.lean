import P053RawProductTransport
import P053RawPacketTensorLaws
import P053RawPacketAlternating
import GeometryTargetChartCore

/-! Ordered scalar plus alternating two-form reconstruction data, with
all transport and curry operations formed before any concrete colour
representation is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P053.RawTargetReconstructionData
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

def transport := P038.NativeProductTransport.transport A
  (fun i => NativeOrdered A.dimension 0 (V i))
  (fun i => NativeAlternating A.dimension 2 (V i))
  (GG29Construction.orderedData A V B 0).toNativeLinearTransport
  (GG29Construction.alternatingData A V B 2).toNativeLinearTransport

def transportLaws (AL : P053RawPacket.AtlasLaws A)
    (BL : P053RawPacket.AdjointLaws A AL V B) :=
  RawProductTransport.laws A AL
    (fun i => NativeOrdered A.dimension 0 (V i))
    (fun i => NativeAlternating A.dimension 2 (V i))
    (GG29Construction.orderedData A V B 0).toNativeLinearTransport
    (GG29Construction.alternatingData A V B 2).toNativeLinearTransport
    (P053RawPacket.orderedLaws A AL V B BL 0)
    (P053RawPacket.alternatingLaws A AL V B BL 2)

theorem transport_smooth (a : A.Arrow) :
    ContDiffOn ℝ ∞ ((transport A V B).overlap a) (A.arrowDomain a) :=
  P038.NativeProductTransport.overlap_smooth A
    (fun i => NativeOrdered A.dimension 0 (V i))
    (fun i => NativeAlternating A.dimension 2 (V i))
    (GG29Construction.orderedData A V B 0).toNativeLinearTransport
    (GG29Construction.alternatingData A V B 2).toNativeLinearTransport
    (P053RawPacket.ordered_overlap_smooth A V B 0)
    (P053RawPacket.alternating_two_overlap_smooth A V B) a

section Curry
variable {d r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
def scalarLift : (W × NativeAlternating d 2 W) →L[ℝ]
    (NativeOrdered d 0 W × NativeAlternating d 2 W) :=
  (((continuousMultilinearCurryFin0 ℝ (NativeE d) W).toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ (NativeAlternating d 2 W))).symm.toContinuousLinearMap

def inverse (G : NativeE d → NativeE r →L[ℝ] (W × NativeAlternating d 2 W))
    (z : NativeE d) : NativeE r →L[ℝ] (NativeOrdered d 0 W × NativeAlternating d 2 W) :=
  scalarLift.comp (G z)

theorem inverse_smooth {U : Set (NativeE d)}
    (G : NativeE d → NativeE r →L[ℝ] (W × NativeAlternating d 2 W))
    (hG : ContDiffOn ℝ ∞ G U) : ContDiffOn ℝ ∞ (inverse G) U :=
  contDiffOn_const.clm_comp hG

theorem inverse_snd (G : NativeE d → NativeE r →L[ℝ] (W × NativeAlternating d 2 W))
    (z : NativeE d) (w : NativeE r) : (inverse G z w).2 = (G z w).2 := rfl
end Curry
#print axioms transportLaws
#print axioms transport_smooth
#print axioms inverse_smooth
end P053.RawTargetReconstructionData
