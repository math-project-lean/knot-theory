import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-! Smoothness of literal original end coefficients on the actual open end.
The totalizations below are differentiated only at off-surface points. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryEndSectionCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The original complement bundle inherits its smooth structure by the actual
open inclusion. This is a construction, not a new bundle assumption. -/
theorem originalSmoothBundle (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

def endTrivialization (E : FramedSU2Bundle.{u} d G) (side : Bool) :
    Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.Fiber → ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  exact if side then E.outer.pullback (FramedLine.complementInclusion G)
    else E.inner.pullback (FramedLine.complementInclusion G)

instance endTrivialization_mem (E : FramedSU2Bundle.{u} d G) (side : Bool) :
    MemTrivializationAtlas (endTrivialization E side) := by
  letI := G.ambientCharts
  cases side with
  | false => exact ⟨⟨E.inner, inferInstance, rfl⟩⟩
  | true => exact ⟨⟨E.outer, inferInstance, rfl⟩⟩

theorem endTrivialization_apply (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    (endTrivialization E side ⟨q,v⟩).2 = ASDReference.endCoefficient E side q v := by
  cases side <;> rfl

theorem endTrivialization_endPoint_mem (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    ASDGeometry.endPoint G side p hp ∈ (endTrivialization E side).baseSet := by
  letI := G.ambientCharts
  cases side with
  | false => exact E.inner_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  | true => exact E.outer_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩

theorem endCoefficient_contMDiffAt (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (s : OriginalSection E) (hs : SmoothOriginalSection E s)
    (q : ASDGeometry.Complement G) (hq : q ∈ (endTrivialization E side).baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
      (fun r => ASDReference.endCoefficient E side r (s r)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalSmoothBundle E
  have h := ((endTrivialization E side).contMDiffAt_section_iff hq).mp (hs q)
  simpa only [endTrivialization_apply] using h

theorem openEndMap_contMDiff (side : Bool) :
    letI := G.ambientCharts
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (ASDGeometry.openEndMap (d := d) side) := by
  letI := G.ambientCharts
  cases side with
  | false => exact G.innerOpenEnd_immersion.contMDiff
  | true => exact G.outerOpenEnd_immersion.contMDiff

def endDomain (G : Completion.Geometry d) (side : Bool) : Set (UnitS3 × Completion.PositiveTime) :=
  {p | ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)}

theorem endDomain_open (G : Completion.Geometry d) (side : Bool) :
    IsOpen (endDomain G side) := by
  letI := G.ambientCharts
  exact G.surfaceClosed.isOpen_compl.preimage (openEndMap_contMDiff (G := G) side).continuous

def endPointLocal (G : Completion.Geometry d) (side : Bool)
    (q₀ : ASDGeometry.Complement G) (p : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.Complement G := by
  classical
  exact if hp : p ∈ endDomain G side then ASDGeometry.endPoint G side p hp else q₀

theorem endPointLocal_eq (G : Completion.Geometry d) (side : Bool)
    (q₀ : ASDGeometry.Complement G) (p : UnitS3 × Completion.PositiveTime)
    (hp : p ∈ endDomain G side) :
    endPointLocal G side q₀ p = ASDGeometry.endPoint G side p hp := by
  simp only [endPointLocal, dif_pos hp]

theorem endPointLocal_contMDiffAt (G : Completion.Geometry d) (side : Bool)
    (q₀ : ASDGeometry.Complement G) (p : UnitS3 × Completion.PositiveTime)
    (hp : p ∈ endDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ (endPointLocal G side q₀) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiffAt.subtypeVal_comp_iff (I := Completion.ambientEndModel) (I' := (𝓡 4))
    G.complementOpen (endPointLocal G side q₀) p).mp
  apply (openEndMap_contMDiff (G := G) side p).congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem ((endDomain_open G side).mem_nhds hp) (fun r hr => by
    change (endPointLocal G side q₀ r).val = ASDGeometry.openEndMap (d := d) side r
    rw [endPointLocal_eq G side q₀ r hr]
    rfl)

theorem endSection_contMDiffAt (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (s : OriginalSection E) (hs : SmoothOriginalSection E s)
    (p : UnitS3 × Completion.PositiveTime) (hp : p ∈ endDomain G side) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞
      (ASDReference.endSection E side s) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q₀ := ASDGeometry.endPoint G side p hp
  have hq : endPointLocal G side q₀ p ∈ (endTrivialization E side).baseSet := by
    rw [endPointLocal_eq G side q₀ p hp]
    exact endTrivialization_endPoint_mem E side p hp
  have h := (endCoefficient_contMDiffAt E side s hs _ hq).comp p
    (endPointLocal_contMDiffAt G side q₀ p hp)
  apply h.congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem ((endDomain_open G side).mem_nhds hp) (fun r hr => by
    change ASDReference.endSection E side s r =
      ASDReference.endCoefficient E side (endPointLocal G side q₀ r) (s (endPointLocal G side q₀ r))
    rw [endPointLocal_eq G side q₀ r hr]
    simp only [ASDReference.endSection, show ASDGeometry.openEndMap (d := d) side r ∉
      range (Completion.surfaceMap d) from hr, dite_true]
    rfl)

end KnotHolonomy.ContractRevision20261125.P003.BoundaryEndSectionCoordinates
