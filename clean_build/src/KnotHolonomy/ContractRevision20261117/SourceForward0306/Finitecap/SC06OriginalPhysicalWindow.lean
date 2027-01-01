import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualBoundarySliceEquiv
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07InteriorFactorizationV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC07 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "Jb" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "Jw" => (Jb).prod 𝓘(ℝ,ℝ)
local notation "JF" => 𝓡∂ 4
local notation "JM" => 𝓘(ℝ,E4)
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time)
def windowF (z : Bc × positiveWindow r) : F := A.flow (z.1.val,z.2.val)
include hr in
theorem windowF_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff (Jw) JF ∞ (windowF x d n hn A (r:=r)) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  let g : Bc × positiveWindow r → F × ℝ := fun z => (z.1.val,z.2.val)
  have hg : ContMDiff (Jw) ((JF).prod 𝓘(ℝ,ℝ)) ∞ g :=
    ((actualBoundary_inclusion_smooth x d n hn).comp contMDiff_fst).prodMk
      ((contMDiff_subtype_val (U:=positiveWindow r)).comp contMDiff_snd)
  exact A.forward_smooth.comp_contMDiff hg (fun z => ⟨z.1.property,z.2.property.1.le,z.2.property.2.trans_le hr⟩)
include hr in
theorem windowF_inside (z : Bc × positiveWindow r) :
    windowF x d n hn A z ∈ capInteriorOpen x d n hn := by
  let q : CollarDomain Bc A.time := ⟨(z.1.val,z.2.val),z.1.property,z.2.property.1.le,z.2.property.2.trans_le hr⟩
  have hzero (b : Bc) : (A.homeomorph ⟨(b.val,0),b.property,le_rfl,A.time_pos⟩).val = b.val :=
    (A.readback _).trans (A.initial b.val b.property)
  have hp := (collarPos_iff Bc A.time A.homeomorph A.time_pos hzero q).mpr z.2.property.1
  have hv : (A.homeomorph q).val = windowF x d n hn A z := A.readback _
  rw [hv] at hp
  simpa [actualBoundary] using hp
def windowM (z : Bc × positiveWindow r) : Mc :=
  ⟨windowF x d n hn A z,windowF_inside x d n hn A hr z⟩
theorem windowM_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff (Jw) JM ∞ (windowM x d n hn A hr) := by
  letI := actualBoundaryChartedSpace x d n hn
  exact smooth_into_actualInterior x d n hn (Jw) _ (windowF_smooth x d n hn A hr)
    (windowF_inside x d n hn A hr)
#print axioms windowF_inside
#print axioms windowM_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
