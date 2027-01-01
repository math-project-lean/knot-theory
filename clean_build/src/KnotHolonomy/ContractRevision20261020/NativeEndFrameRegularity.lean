import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.PositiveWeightEndLogMetricBound

/-! The exact retained outer and inner rank-two trivializations restricted
to the actual physical complement. Their smoothness is inherited from
the original bundle atlas. No independent end frame is selected. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity
open KnotHolonomy.FullContracts20261013 ASDSectors
open NativeCurvatureUniqueness PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def endTrivialization (side : Bool) :
    Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.Fiber → ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  exact (if side then E.outer else E.inner).pullback (FramedLine.complementInclusion G)

theorem endTrivialization_memAtlas (side : Bool) :
    MemTrivializationAtlas (endTrivialization E side) := by
  letI := G.ambientCharts
  letI := E.bundle.normedFiber; letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  constructor
  change ∃ (e : Trivialization SU2Model
      (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d))
      (_ : MemTrivializationAtlas e),
    endTrivialization E side = e.pullback (FramedLine.complementInclusion G)
  cases side with
  | false => exact ⟨E.inner, inferInstance, rfl⟩
  | true => exact ⟨E.outer, inferInstance, rfl⟩

theorem endTrivialization_apply (side : Bool) (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    (endTrivialization E side ⟨q,v⟩).2 = ASDReference.endCoefficient E side q v := by
  cases side <;> rfl

theorem endPoint_mem_endTrivialization (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    ASDGeometry.endPoint G side p hp ∈ (endTrivialization E side).baseSet := by
  letI := G.ambientCharts
  cases side with
  | false => exact E.inner_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  | true => exact E.outer_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩

theorem endOpen_mem_endTrivialization (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : q ∈ (endTrivialization E side).baseSet := by
  obtain ⟨p,hp⟩ := hq
  have hoff : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
    rw [hp]
    exact q.property
  have he : ASDGeometry.endPoint G side p hoff = q := Subtype.ext hp
  rw [← he]
  exact endPoint_mem_endTrivialization E side p hoff

/-- The same actual end coefficient is a continuous linear map on each
actual fiber in the end. It is used to preserve all Cartan subtractions. -/
def endCoefficientLinear (side : Bool) (q : ASDGeometry.Complement G) : E.Fiber q →L[ℝ] SU2Model := by
  letI := endTrivialization_memAtlas E side
  exact (endTrivialization E side).continuousLinearMapAt ℝ q

theorem endCoefficientLinear_apply (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (v : E.Fiber q) :
    endCoefficientLinear E side q v = ASDReference.endCoefficient E side q v := by
  letI := endTrivialization_memAtlas E side
  rw [endCoefficientLinear, Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (endTrivialization E side) (endOpen_mem_endTrivialization E side q hq) v]
  exact endTrivialization_apply E side q v

theorem endCoefficient_injective (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    Injective (ASDReference.endCoefficient E side q) := by
  intro v w h
  have hv := (endTrivialization E side).symm_apply_apply_mk
    (endOpen_mem_endTrivialization E side q hq) v
  have hw := (endTrivialization E side).symm_apply_apply_mk
    (endOpen_mem_endTrivialization E side q hq) w
  rw [endTrivialization_apply E side q v] at hv
  rw [endTrivialization_apply E side q w] at hw
  exact hv.symm.trans ((congrArg ((endTrivialization E side).symm q) h).trans hw)

/-- Smooth original sections have smooth literal end-frame coefficients
at every physical point of that original end. -/
theorem endCoefficient_contMDiffAt (side : Bool)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
      (fun p => ASDReference.endCoefficient E side p (s p)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := originalSmoothBundle E
  letI := endTrivialization_memAtlas E side
  have hb : (⟨q,s q⟩ : TotalSpace SU2Model E.Fiber) ∈ (endTrivialization E side).source :=
    (endTrivialization E side).mem_source.mpr (endOpen_mem_endTrivialization E side q hq)
  have h := ((endTrivialization E side).contMDiffAt_iff
    (f := ASDConfiguration.sectionTotal E s) (x₀ := q) hb).mp (hs q)
  apply h.2.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun p => (endTrivialization_apply E side p (s p)).symm)

#print axioms endCoefficient_contMDiffAt
#print axioms endCoefficient_injective

end KnotHolonomy.ContractRevision20261020.NativeEndFrameRegularity
