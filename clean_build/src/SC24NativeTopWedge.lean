import SC24TopWedge
import SC24PairIntegration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
open Set Manifold CategoryTheory
open scoped ContDiff Manifold Simplicial Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC22 SC22R1 SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The entire original complementary-degree filled wedge API, literally
SC10.filledWedgeFour on its original native smooth sections. -/
def filledTopWedge (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) : SC01.OmegaF x d n hn 4 := by
  letI := capFilledChartedSpace x d n hn
  exact SC10.filledWedgeFour (𝓡∂4) p a b

theorem nativeCoordinate_topWedge (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) (y : SC01.Filled x d n)
    (z : E4) :
    letI := capFilledChartedSpace x d n hn
    SC01.nativeCoordinate (𝓡∂4) 4 (filledTopWedge x d n hn p a b).val y z =
      topWedge p (SC01.nativeCoordinate (𝓡∂4) p.val a.val y z)
        (SC01.nativeCoordinate (𝓡∂4) (4-p.val) b.val y z) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  fin_cases p
  · exact congrFun (SC10.filled_scalar_coordinate (𝓡∂4) 4 a b y) z
  · exact congrFun (SC10.filled_one_coordinate (𝓡∂4) 3 a b y) z
  · exact congrFun (SC10.filled_middle_coordinate (𝓡∂4) a b y) z
  · have h := congrFun (SC10.filled_one_coordinate (𝓡∂4) 3 b a y) z
    calc
      _ = -SC01.nativeCoordinate (𝓡∂4) 4 (SC10.smoothOneWedge (𝓡∂4) 3 b a).val y z := by
        ext v
        rfl
      _ = _ := congrArg Neg.neg h
  · exact congrFun (SC10.filled_scalar_coordinate (𝓡∂4) 4 b a y) z

theorem actualAffineReadback_topWedge (m : ℕ) (p : Fin 5)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin p.val]→L[ℝ] ℂ)
    (beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m p.val s.val a alpha)
    (hb : ActualAffineReadback x d n hn m (4-p.val) s.val b beta) :
    ActualAffineReadback x d n hn m 4 s.val (filledTopWedge x d n hn p a b)
      (fun z => topWedge p (alpha z) (beta z)) := by
  letI := capFilledChartedSpace x d n hn
  intro y U hU f hf hsrc hread z hz hzU
  exact (congrArg₂ (topWedge p)
    (ha y U hU f hf hsrc hread z hz hzU)
    (hb y U hU f hf hsrc hread z hz hzU)).trans
      ((topWedge_comp p _ _ _).symm.trans
        (congrArg (fun A => A.compContinuousLinearMap (fderiv ℝ f z))
          (nativeCoordinate_topWedge x d n hn p a b y (f z)).symm))

theorem originalFilledFirstProduct_readback (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val)) :
    SC10.originalFilledFirstProduct x d n hn p a b =
      filledTopWedge x d n hn p (conjugateFilled x d n hn p.val a) b := by
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
