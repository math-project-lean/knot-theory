import TwoSupport036
import CapRetract036
import SectorLift036
import ScaleForms036
import TamePrimitive036
import ExtendClosed036
import SigmaCap036
import ExitAct036
import RetainedLift
import RetainedClosedIntegral
import OriginalSamples
import RightCapTarget
import CapSamples
import RankTurn
import IncomingSlots
import ChannelLaws036
import SmoothEnds036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

def conjugate (a : NForm M k) : NForm M k := by
  refine ⟨fun p => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap
    (a.val p),form_chart_test _ (fun c => ?_)⟩
  let L : PE k →L[ℝ] PE k :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Plane ℂ ℂ (Fin k)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  exact (L.contDiff.comp_contDiffOn (coord_smooth a c)).congr
    (fun z _ => ContinuousAlternatingMap.ext fun u => rfl)

theorem conj_at (a : NForm M k) (p : M) (v : Fin k → TangentSpace (eu) p) :
    (conjugate a).val p v = star (a.val p v) := rfl
theorem conj_face (a : NForm M k) (g : Plane → M) (x : Plane) (v : Fin k → Plane) :
    face g (conjugate a).val x v = star (face g a.val x v) := rfl

theorem pair_forward {A B D : Type*} (g : A → B) (h : B → D) (u v : A) :
    (fun i => h (g (![u,v] i))) = ![h (g u),h (g v)] := by
  funext i
  fin_cases i <;> rfl

def wedge22 (a b : NForm M 2) : NForm M 4 := by
  refine ⟨fun p => SC03.complexWedge₂₂ (a.val p) (b.val p),form_chart_test _ (fun c => ?_)⟩
  apply (SC03.complexWedge₂₂_smooth (coord_smooth a c) (coord_smooth b c)).congr
  intro z _
  apply ContinuousAlternatingMap.ext
  intro v
  change face c.symm (fun p => SC03.complexWedge₂₂ (a.val p) (b.val p)) z v =
    SC03.complexWedge₂₂ (coord c a.val z) (coord c b.val z) v
  rw [face_at, SC03.complexWedge₂₂_apply, SC03.complexWedge₂₂_apply]
  simp only [coord,face_at, pair_forward,Function.comp_apply]

theorem wedge22_coord (a b : NForm M 2) (c : Patch M) (z : Plane) :
    coord c (wedge22 a b).val z = SC03.complexWedge₂₂ (coord c a.val z) (coord c b.val z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change face c.symm (fun p => SC03.complexWedge₂₂ (a.val p) (b.val p)) z v = _
  rw [face_at,SC03.complexWedge₂₂_apply,SC03.complexWedge₂₂_apply]
  simp only [coord,face_at, pair_forward,Function.comp_apply]

def raw_wedge1 (a : NForm M 1) (b : NForm M k) : NRaw M (k+1) := by
  intro p
  letI : NormedAddCommGroup (TangentSpace (eu) p) := inferInstanceAs (NormedAddCommGroup Plane)
  letI : NormedSpace ℝ (TangentSpace (eu) p) := inferInstanceAs (NormedSpace ℝ Plane)
  exact SC03.complexWedge₁ k (a.val p) (b.val p)

theorem raw_wedge1_face (a : NForm M 1) (b : NForm M k) (g : Plane → M) (z : Plane) :
    face g (raw_wedge1 a b) z = SC03.complexWedge₁ k (face g a.val z) (face g b.val z) := by
  letI : NormedAddCommGroup (TangentSpace (eu) (g z)) := inferInstanceAs (NormedAddCommGroup Plane)
  letI : NormedSpace ℝ (TangentSpace (eu) (g z)) := inferInstanceAs (NormedSpace ℝ Plane)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [face_at]
  unfold raw_wedge1
  rw [SC03.complexWedge₁_apply,SC03.complexWedge₁_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

def wedge1 (a : NForm M 1) (b : NForm M k) : NForm M (k+1) :=
  ⟨raw_wedge1 a b,form_chart_test _ fun c =>
    (SC03.complexWedge₁_smooth (coord_smooth a c) (coord_smooth b c)).congr
      (fun z _ => raw_wedge1_face a b _ z)⟩

#print axioms conjugate
#print axioms conj_at
#print axioms conj_face
#print axioms wedge22
#print axioms wedge22_coord
#print axioms raw_wedge1
#print axioms raw_wedge1_face
#print axioms wedge1
end Knot036.Tail
end
