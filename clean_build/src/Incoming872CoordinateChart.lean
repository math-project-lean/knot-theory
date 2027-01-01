import Chart872UnitCostsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GC06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

def incoming872CoordinateChart (center : incomingCapBall) (e : Coord 4 ≃L[ℝ] E4) :
    OpenPartialHomeomorph (Coord 4) incomingCapBall :=
  e.toHomeomorph.toOpenPartialHomeomorph.trans (incoming863InverseChart center)

theorem incoming872_coordinate_smooth (center : incomingCapBall) (e : Coord 4 ≃L[ℝ] E4) :
    let j := incoming872CoordinateChart center e
    ContMDiffOn 𝓘(ℝ,Coord 4) 𝓘(ℝ,E4) 1 j j.source ∧
    ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Coord 4) 1 j.symm j.target := by
  intro j
  obtain ⟨fw,bw⟩ := incoming863_inverse_chart_smooth center
  constructor
  · intro y hy
    have mem : e y ∈ (incoming863InverseChart center).source := hy.2
    have sm := (fw.contMDiffAt ((incoming863InverseChart center).open_source.mem_nhds mem)).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)
    exact (sm.comp y (contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt)).contMDiffWithinAt
  · intro y hy
    have mem : y ∈ (incoming863InverseChart center).target := hy.1
    have sm := (bw.contMDiffAt ((incoming863InverseChart center).open_target.mem_nhds mem)).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)
    exact ((contMDiffAt_iff_contDiffAt.mpr e.symm.contDiff.contDiffAt).comp y sm).contMDiffWithinAt
#print axioms incoming872_coordinate_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
