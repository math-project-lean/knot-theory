import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualBoundaryRecognition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06CofinalPhysicalWindows
noncomputable section
set_option autoImplicit false
set_option linter.unnecessarySimpa false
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
local notation "Mi" => ↥(capInteriorOpen x d n hn)
local notation "Jb" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "Jw" => (Jb).prod 𝓘(ℝ,ℝ)
local notation "JF" => 𝓡∂ 4
local notation "JM" => 𝓘(ℝ,E4)
variable (A : ActualNativeCollarData x d n hn) {r : ℝ}
def innerWindowOpen (r : ℝ) : TopologicalSpace.Opens Mi :=
  ⟨Subtype.val ⁻¹' physicalWindowSet x d n hn A r, (physicalWindowSet_open x d n hn A r).preimage continuous_subtype_val⟩
local notation "Uwin" => innerWindowOpen x d n hn A r
local notation "Inv" => collarInverseMap Bc A.time A.flow A.homeomorph
local notation "ImageA" => range (fun q : CollarDomain Bc A.time => A.flow q.val)
theorem innerWindow_image (y : Uwin) : y.val.val ∈ ImageA := by
  obtain ⟨p,hp,hval⟩ := y.property
  exact hval ▸ p.property
theorem innerWindow_inverse_mem (y : Uwin) :
    (Inv y.val.val).1 ∈ Bc ∧ (Inv y.val.val).2 ∈ Ioo 0 r := by
  obtain ⟨p,⟨q,hq,rfl⟩,hv⟩ := y.property
  have hqread : A.flow q.val = y.val.val := (A.readback q).symm.trans hv
  have hraw : Inv y.val.val = q.val := (congrArg _ hqread.symm).trans
    (collarInverseMap_apply_image Bc A.time A.flow A.homeomorph A.readback q.val q.property)
  have hzero (b : Bc) : (A.homeomorph ⟨(b.val,0),b.property,le_rfl,A.time_pos⟩).val = b.val :=
    (A.readback _).trans (A.initial b.val b.property)
  have hnot : (A.homeomorph q).val ∉ Bc := by rw [hv]; simpa [actualBoundary] using y.val.property
  rw [hraw]
  exact ⟨q.property.1,(collarPos_iff Bc A.time A.homeomorph A.time_pos hzero q).mp hnot,hq⟩
def innerWindowInverse (y : Uwin) : Bc × positiveWindow r :=
  (⟨(Inv y.val.val).1,(innerWindow_inverse_mem x d n hn A y).1⟩,
   ⟨(Inv y.val.val).2,(innerWindow_inverse_mem x d n hn A y).2⟩)
theorem innerWindowInverse_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff JM (Jw) ∞ (innerWindowInverse x d n hn A (r:=r)) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  have hf : ContMDiff JM JF ∞ (fun y : Uwin => y.val.val) :=
    (capInterior_inclusion_smooth x d n hn).comp (contMDiff_subtype_val (U:=Uwin))
  have hraw : ContMDiff JM ((JF).prod 𝓘(ℝ,ℝ)) ∞ (fun y : Uwin => Inv y.val.val) :=
    A.inverse_smooth.comp_contMDiff hf (fun y => innerWindow_image x d n hn A y)
  apply ContMDiff.prodMk
  · exact smooth_into_originalBoundary x d n hn JM _ (contMDiff_fst.comp hraw)
  · exact (ContMDiff.subtypeVal_comp_iff (positiveWindow r) _).mp (contMDiff_snd.comp hraw)
#print axioms innerWindow_inverse_mem
#print axioms innerWindowInverse_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
