import P043OriginalEndReferenceTransport

/-! The actual inverse of a full native original end lift reads the
literal boundary point and the literal positive clock. In particular it
maps every regular original point to the regular native boundary locus;
this is proved by the original surface incidence, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261125.P003 BoundaryConnectionRestriction
universe u v w w'
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  {S : ASDSetup.Raw.{u} d n omega}
  {Y : Type v} [TopologicalSpace Y]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w'} [TopologicalSpace H] [ChartedSpace H Y]
  {I : ModelWithCorners ℝ E H} {pi : Y→UnitS3} {side : Bool}
  {s : Completion.Surface d} (L : ReferenceLift S I pi side s)

theorem inverse_physical (z : Model 4) (hz : z∈L.chart.target) :
    uniformizingMap S.completion n (S.atlas.charts s).chart z =
      openEndMap (d:=d) side (pi (L.chart.symm z).1,
        ⟨(L.chart.symm z).2,L.positive _ (L.chart.map_target hz)⟩) := by
  have h := L.physical (L.chart.symm z) (L.chart.map_target hz)
  have hi : L.chart (L.chart.symm z)=z := L.chart.right_inv hz
  rw [hi] at h
  exact h

theorem inverse_regular (z : Model 4) (hz : z∈L.chart.target)
    (hoff : z∈OffAxisSource n (S.atlas.charts s).chart) :
    pi (L.chart.symm z).1 ∉ range (endKnot (K:=K) side) := by
  rintro ⟨c,hc⟩
  apply hoff.2
  refine ⟨endSurfacePoint (d:=d) side
    ⟨(L.chart.symm z).2,L.positive _ (L.chart.map_target hz)⟩ c,?_⟩
  rw [surfaceMap_endSurfacePoint,inverse_physical L z hz]
  exact congrArg (openEndMap (d:=d) side) (Prod.ext hc rfl)

#print axioms inverse_physical
#print axioms inverse_regular
end KnotHolonomy.P043OriginalEndReferenceTransport
