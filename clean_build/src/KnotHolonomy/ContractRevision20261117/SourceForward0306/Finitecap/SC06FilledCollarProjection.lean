import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualBoundaryRecognition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06CofinalPhysicalWindows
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
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Jb" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "JF" => 𝓡∂ 4
variable (A : ActualNativeCollarData x d n hn) {r : ℝ}
def filledWindowOpen (r : ℝ) : TopologicalSpace.Opens Fc :=
  ⟨physicalWindowSet x d n hn A r,physicalWindowSet_open x d n hn A r⟩
local notation "Uwin" => filledWindowOpen x d n hn A r
local notation "Inv" => collarInverseMap Bc A.time A.flow A.homeomorph
local notation "Ima" => range (fun q : CollarDomain Bc A.time => A.flow q.val)
theorem filledWindow_image (y : Uwin) : y.val ∈ Ima := by
  obtain ⟨z,hz,hval⟩ := y.property
  exact hval ▸ z.property
def filledProjection (y : Uwin) : Bc :=
  ⟨(Inv y.val).1, (collarInverseMap_mem_and_right_inverse Bc A.time A.flow A.homeomorph A.readback
      _ (filledWindow_image x d n hn A y)).1.1⟩
theorem filledProjection_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff JF Jb ∞ (filledProjection x d n hn A (r:=r)) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  have h : ContMDiff JF ((JF).prod 𝓘(ℝ,ℝ)) ∞ (fun y : Uwin => Inv y.val) :=
    A.inverse_smooth.comp_contMDiff (contMDiff_subtype_val (U:=Uwin)) (fun y => filledWindow_image x d n hn A y)
  exact smooth_into_originalBoundary x d n hn JF _ (contMDiff_fst.comp h)
theorem filledProjection_at_section (hp : 0 < r) (b : Bc) :
    filledProjection x d n hn A (⟨b.val,physicalWindowSet_containsBoundary x d n hn A hp b.property⟩ : Uwin) = b := by
  apply Subtype.ext
  change (Inv b.val).1 = b.val
  have hz : (b.val,(0 : ℝ)) ∈ Bc ×ˢ Ico 0 A.time := ⟨b.property,le_rfl,A.time_pos⟩
  have h := collarInverseMap_apply_image Bc A.time A.flow A.homeomorph A.readback _ hz
  rw [A.initial b.val b.property] at h
  exact congrArg Prod.fst h
#print axioms filledProjection_smooth
#print axioms filledProjection_at_section
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
