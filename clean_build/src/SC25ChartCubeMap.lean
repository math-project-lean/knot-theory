import SC25OrdinaryCubeReadback

/-! A continuous map of the literal original PD04 cube into a filled
chart. Coordinate clamping only extends the map outside that cube; all
original cube simplices are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
open Set Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DifferentialGeometry.Topology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC22R1 SC20Actual

theorem affineSimplexPoint_barycentricTail (k : ℕ)
    (w : StdSimplex ℝ (Fin (k+1))) :
    affineSimplexPoint k (barycentricTail k w) (barycentricTail_mem k w) = w := by
  have ht := w.total
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ] at ht
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1 - ∑ j : Fin k, w.weights j.succ = w.weights 0
    linarith
  · rfl

def unitClamp (k : ℕ) (y : IF01.Coordinates k) : IF01.Coordinates k :=
  fun i => min 1 (max 0 (y i))

theorem unitClamp_continuous (k : ℕ) : Continuous (unitClamp k) := by
  unfold unitClamp
  fun_prop

theorem unitClamp_mem (k : ℕ) (y : IF01.Coordinates k) : unitClamp k y ∈ Icc 0 1 := by
  constructor
  · intro i
    exact le_min (by norm_num) (le_max_left _ _)
  · intro i
    exact min_le_left _ _

theorem unitClamp_eq (k : ℕ) (y : IF01.Coordinates k) (hy : y ∈ Icc 0 1) :
    unitClamp k y = y := by
  ext i
  exact (congrArg (min 1) (max_eq_right (hy.1 i))).trans (min_eq_right (hy.2 i))

def centeredUnitClamp (z : E4) : IF01.Coordinates 4 :=
  unitClamp 4 (fun i => (z.ofLp i + 1) / 2)

theorem centeredUnitClamp_continuous : Continuous centeredUnitClamp := by
  apply (unitClamp_continuous 4).comp
  fun_prop

theorem centeredUnitClamp_cube (π : Equiv.Perm (Fin 4))
    (w : StdSimplex ℝ (Fin 5)) :
    centeredUnitClamp (ExceptionalPairing.cubeSimplexValue 4 π w) =
      originalChamberLinear π (barycentricTail 4 w) := by
  have h := originalCubeValue_affine π (barycentricTail 4 w) (barycentricTail_mem 4 w)
  rw [affineSimplexPoint_barycentricTail] at h
  rw [h]
  unfold centeredUnitClamp
  have he : (fun i => ((originalCubeOrigin +
      originalCubeDerivative π (barycentricTail 4 w)).ofLp i + 1) / 2) =
      originalChamberLinear π (barycentricTail 4 w) := by
    ext i
    change (-1 + 2 * (originalChamberLinear π (barycentricTail 4 w)) i + 1) / 2 = _
    ring
  rw [he]
  exact unitClamp_eq 4 _ (originalChamber_mem_cube π _ (barycentricTail_mem 4 w))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def chartCubeMap (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    C(E4, SC01.Filled x d n) := by
  letI := capFilledChartedSpace x d n hn
  exact ⟨fun z => (extChartAt (𝓡∂4) p).symm (b + L (centeredUnitClamp z)),
    (continuousOn_extChartAt_symm (I := 𝓡∂4) p).comp_continuous
      (continuous_const.add (L.continuous.comp centeredUnitClamp_continuous))
      (fun z => hm (unitClamp_mem 4 _))⟩

theorem chartCubeSimplex_readback (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (π : Equiv.Perm (Fin 4)) :
    integralSingularSimplexEquiv 4 (SC01.Filled x d n)
      (chartCubeSimplex x d n hn p b L hm π).val =
        (chartCubeMap x d n hn p b L hm).comp (PD04.fourOriginal π) := by
  letI := capFilledChartedSpace x d n hn
  ext w
  change (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋4⦌)
    (chartSimplex x d n hn 4 p
      (fun y => b + (L.comp (originalChamberDerivative π)) y)
      (continuous_const.add (L.comp (originalChamberDerivative π)).continuous)
      (fun y hy => hm (originalChamber_mem_cube π y hy)))) w = _
  rw [chartSimplex_apply]
  change (extChartAt (𝓡∂4) p).symm
    (b + L (originalChamberLinear π (barycentricTail 4 w))) =
      (extChartAt (𝓡∂4) p).symm
        (b + L (centeredUnitClamp (PD04.fourOriginal π w)))
  change _ = (extChartAt (𝓡∂4) p).symm
    (b + L (centeredUnitClamp (PD04.vertexMap (ExceptionalPairing.cubeVertex 4 π) w)))
  rw [PD04.signed_cube_realization, centeredUnitClamp_cube]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
