import P029SC28DoubleDeck

/-! An actual fixed interior branch-axis point and connectedness of the
literal filled cap and its original double. No geometric witness is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceCapInteriorMembrane SourceCapPuncturedDensity SourceCapFullDiskTransition
open GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem filled_preconnected : PreconnectedSpace (CapFilledCarrier x d n) := by
  letI := capCyclicComplementCover_pathConnected x d n
  exact (show DenseRange (capCoverInclusion x d n) from capCoverInclusion_dense x d n).preconnectedSpace
    (capCoverInclusion_continuous x d n)

theorem double_preconnected : PreconnectedSpace (ActualAuxiliaryDouble x d n hn) := by
  letI := filled_preconnected x d n
  let B := actualBoundary x d n hn
  have ht : IsPreconnected (range (inclusion B true)) :=
    isPreconnected_range (inclusion_continuous B true)
  have hf : IsPreconnected (range (inclusion B false)) :=
    isPreconnected_range (inclusion_continuous B false)
  let p := GC11.originalBoundaryAxisPoint x d n hn
  have hmeet : (range (inclusion B true) ∩ range (inclusion B false)).Nonempty := by
    refine ⟨inclusion B true p.val, ⟨p.val, rfl⟩, p.val, ?_⟩
    exact ((seam_eq_iff B p.val p.val).mpr ⟨rfl, p.property⟩).symm
  have hu : range (inclusion B true) ∪ range (inclusion B false) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨s, p, rfl⟩ := every_point_on_original_copy B z
    cases s
    · exact Or.inr ⟨p, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
  obtain ⟨z, hzt, hzf⟩ := hmeet
  have h := IsPreconnected.union z hzt hzf ht hf
  rw [hu] at h
  exact ⟨h⟩

def fixedSurfacePoint : CapSurface x :=
  capInteriorClamp x d ((sourceCapSurface x).boundary.map (1 : Circle))

theorem fixedSurfacePoint_mem : fixedSurfacePoint x d ∈ DG08.ActualInteriorMouthSource x d := by
  apply ((sourceCap x d).norm_lt_one_iff _).mpr
  exact capClampCore_interior x d _ (capInteriorClamp_mem_core x d _)

def fixedCapPoint : CapFilledCarrier x d n := capBranchInclusion x d n (fixedSurfacePoint x d)

theorem fixedCapPoint_interior : fixedCapPoint x d n ∉ actualBoundary x d n hn :=
  DG08.actualBranchMouth_mem_interior x d n hn ⟨fixedSurfacePoint x d, fixedSurfacePoint_mem x d⟩

theorem fixedCapPoint_fixed : capFilledPositiveDeck x d n (fixedCapPoint x d n) = fixedCapPoint x d n :=
  capFilledPositiveDeck_axis x d n (fixedSurfacePoint x d)

def fixedDoublePoint : ActualAuxiliaryDouble x d n hn :=
  inclusion (actualBoundary x d n hn) true (fixedCapPoint x d n)

theorem fixedDoublePoint_fixed : topMap x d n hn (fixedDoublePoint x d n hn) = fixedDoublePoint x d n hn := by
  exact congrArg (inclusion (actualBoundary x d n hn) true) (fixedCapPoint_fixed x d n)

def fixedInteriorChart : OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) GC02.DoubleCoordinates :=
  actualDoubleInteriorChart x d n hn true (fixedCapPoint x d n)

theorem fixedInteriorChart_source : fixedDoublePoint x d n hn ∈ (fixedInteriorChart x d n hn).source :=
  actualDoubleInteriorChart_center x d n hn true (fixedCapPoint x d n) (fixedCapPoint_interior x d n hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
