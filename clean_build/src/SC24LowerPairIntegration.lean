import SC24NativeLowerWedge
import SC24LowerWedgeClosed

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

def lowerPairCoefficient (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s t : (actualSmoothSingular x d n hn) _⦋m⦌) :
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin l.degree]→L[ℝ] ℂ :=
  fun z => lowerWedge l
    (pullbackCoefficient x d n hn m l.left s a z)
    (pullbackCoefficient x d n hn m l.right t b z)

def lowerPairIntegral (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s t : (actualSmoothSingular x d n hn) _⦋l.degree⦌) : ℂ :=
  coefficientIntegral l.degree (lowerPairCoefficient x d n hn l.degree l a b s t)

theorem lowerPairCoefficient_smooth (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s t : (actualSmoothSingular x d n hn) _⦋m⦌) :
    ContDiffOn ℝ ∞ (lowerPairCoefficient x d n hn m l a b s t) (IF01.coordinateSimplex m) :=
  lowerWedge_smooth l _ _
    (simplexCoefficient_smooth x d n hn m l.left s.val s.property a)
    (simplexCoefficient_smooth x d n hn m l.right t.val t.property b)

theorem lowerPairCoefficient_face (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s t : (actualSmoothSingular x d n hn) _⦋(l.degree+1)⦌) (i : Fin (l.degree+2)) :
    EqOn (lowerPairCoefficient x d n hn l.degree l a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t))
      (coordinateFacePullback l.degree l.degree i (lowerPairCoefficient x d n hn (l.degree+1) l a b s t))
      (IF01.coordinateSimplex l.degree) := by
  let sf := (actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s
  let tf := (actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t
  have ha := actualAffineReadback_face x d n hn l.degree l.left i s.val s.property a _ _
    (simplexCoefficient_readback x d n hn (l.degree+1) l.left s.val s.property a)
    (simplexCoefficient_readback x d n hn l.degree l.left sf.val sf.property a)
  have hb := actualAffineReadback_face x d n hn l.degree l.right i t.val t.property b _ _
    (simplexCoefficient_readback x d n hn (l.degree+1) l.right t.val t.property b)
    (simplexCoefficient_readback x d n hn l.degree l.right tf.val tf.property b)
  intro z hz
  exact (congrArg₂ (lowerWedge l) (ha hz) (hb hz)).trans (lowerWedge_comp l _ _ _).symm

theorem lowerPairIntegral_stokes (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.left a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.right b = 0)
    (s t : (actualSmoothSingular x d n hn) _⦋(l.degree+1)⦌) :
    (∑ i : Fin (l.degree+2), IF03.faceSign i.val • lowerPairIntegral x d n hn l a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t)) = 0 := by
  have hD (z : IF01.Coordinates (l.degree+1)) (hz : z ∈ interior (IF01.coordinateSimplex (l.degree+1))) :
      extDerivWithin (lowerPairCoefficient x d n hn (l.degree+1) l a b s t)
        (interior (IF01.coordinateSimplex (l.degree+1))) z = 0 :=
    lowerWedge_closed l _ _ _ z
      ((simplexCoefficient_smooth x d n hn (l.degree+1) l.left s.val s.property a).mono interior_subset)
      ((simplexCoefficient_smooth x d n hn (l.degree+1) l.right t.val t.property b).mono interior_subset)
      hz (isOpen_interior.uniqueDiffOn z hz)
      (pullbackCoefficient_closed x d n hn (l.degree+1) l.left s a ha z hz)
      (pullbackCoefficient_closed x d n hn (l.degree+1) l.right t b hb z hz)
  have hs := closed_simplex_stokes l.degree (lowerPairCoefficient x d n hn (l.degree+1) l a b s t)
    (lowerPairCoefficient_smooth x d n hn (l.degree+1) l a b s t) hD
  rw [original_boundaryIntegral_eq] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact coefficientIntegral_congr l.degree _ _ (lowerPairCoefficient_face x d n hn l a b s t i)

theorem lowerPairIntegral_diagonal (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌) :
    lowerPairIntegral x d n hn l a b s s =
      simplexIntegral x d n hn l.degree s.val s.property (filledLowerWedge x d n hn l a b) := by
  exact (simplexIntegral_readback x d n hn l.degree s.val s.property _ _
    (actualAffineReadback_lowerWedge x d n hn l.degree l s a b _ _
      (simplexCoefficient_readback x d n hn l.degree l.left s.val s.property a)
      (simplexCoefficient_readback x d n hn l.degree l.right s.val s.property b))).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
