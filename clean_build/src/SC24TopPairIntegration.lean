import SC24NativeTopWedge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
open Set Filter Manifold CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def topPairCoefficient (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s t : (actualSmoothSingular x d n hn) _⦋m⦌) :
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin 4]→L[ℝ] ℂ :=
  fun z => topWedge p
    (pullbackCoefficient x d n hn m p.val s a z)
    (pullbackCoefficient x d n hn m (4-p.val) t b z)

def topPairIntegral (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s t : (actualSmoothSingular x d n hn) _⦋4⦌) : ℂ :=
  coefficientIntegral 4 (topPairCoefficient x d n hn 4 p a b s t)

theorem topPairCoefficient_smooth (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s t : (actualSmoothSingular x d n hn) _⦋m⦌) :
    ContDiffOn ℝ ∞ (topPairCoefficient x d n hn m p a b s t) (IF01.coordinateSimplex m) :=
  topWedge_smooth p _ _
    (simplexCoefficient_smooth x d n hn m p.val s.val s.property a)
    (simplexCoefficient_smooth x d n hn m (4-p.val) t.val t.property b)

theorem topPairCoefficient_face (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s t : (actualSmoothSingular x d n hn) _⦋5⦌) (i : Fin 6) :
    EqOn (topPairCoefficient x d n hn 4 p a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t))
      (coordinateFacePullback 4 4 i (topPairCoefficient x d n hn 5 p a b s t))
      (IF01.coordinateSimplex 4) := by
  let sf := (actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s
  let tf := (actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t
  have ha := actualAffineReadback_face x d n hn 4 p.val i s.val s.property a _ _
    (simplexCoefficient_readback x d n hn 5 p.val s.val s.property a)
    (simplexCoefficient_readback x d n hn 4 p.val sf.val sf.property a)
  have hb := actualAffineReadback_face x d n hn 4 (4-p.val) i t.val t.property b _ _
    (simplexCoefficient_readback x d n hn 5 (4-p.val) t.val t.property b)
    (simplexCoefficient_readback x d n hn 4 (4-p.val) tf.val tf.property b)
  intro z hz
  exact (congrArg₂ (topWedge p) (ha hz) (hb hz)).trans (topWedge_comp p _ _ _).symm

theorem topPairIntegral_stokes (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) p.val a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) (4-p.val) b = 0)
    (s t : (actualSmoothSingular x d n hn) _⦋5⦌) :
    (∑ i : Fin 6, IF03.faceSign i.val • topPairIntegral x d n hn p a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t)) = 0 := by
  have hD (z : IF01.Coordinates 5) (hz : z ∈ interior (IF01.coordinateSimplex 5)) :
      extDerivWithin (topPairCoefficient x d n hn 5 p a b s t)
        (interior (IF01.coordinateSimplex 5)) z = 0 :=
    topWedge_closed p _ _ _ z
      ((simplexCoefficient_smooth x d n hn 5 p.val s.val s.property a).mono interior_subset)
      ((simplexCoefficient_smooth x d n hn 5 (4-p.val) t.val t.property b).mono interior_subset)
      hz (isOpen_interior.uniqueDiffOn z hz)
      (pullbackCoefficient_closed x d n hn 5 p.val s a ha z hz)
      (pullbackCoefficient_closed x d n hn 5 (4-p.val) t b hb z hz)
  have hs := closed_simplex_stokes 4 (topPairCoefficient x d n hn 5 p a b s t)
    (topPairCoefficient_smooth x d n hn 5 p a b s t) hD
  rw [original_boundaryIntegral_eq] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact coefficientIntegral_congr 4 _ _ (topPairCoefficient_face x d n hn p a b s t i)

theorem topPairIntegral_diagonal (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topPairIntegral x d n hn p a b s s =
      simplexIntegral x d n hn 4 s.val s.property (filledTopWedge x d n hn p a b) := by
  exact (simplexIntegral_readback x d n hn 4 s.val s.property _ _
    (actualAffineReadback_topWedge x d n hn 4 p s a b _ _
      (simplexCoefficient_readback x d n hn 4 p.val s.val s.property a)
      (simplexCoefficient_readback x d n hn 4 (4-p.val) s.val s.property b))).symm

theorem topPairIntegral_middle (a b : SC01.OmegaF x d n hn 2)
    (s t : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topPairIntegral x d n hn (2:Fin 5) a b s t = pairIntegral x d n hn a b s t := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
