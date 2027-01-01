import KnotHolonomy.ContractRevision20261031.ActualBoundaryPathQuotient
import KnotHolonomy.ContractRevision20261031.FixedRootPathConcatenation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
Finite concatenation and the genuine based-loop action for SAME actual
eta. Both finite subdivisions come from original paths and the original
phase atlas before eta. The combined subdivision is internally supplied
by the half-interval calculation; subdivision independence then compares
it to the canonical choice for the concatenated path.

The genuine FundamentalGroup multiplication is q.trans p, so the
chronological endpoint law yields the usual composition order of the
resulting based-loop action. No model presentation, rho or meridian
holonomy value is an input. The affine cocycle and physical A-transport
identification are separate consumers. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryPathConcatenation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance NativeLocalConeCoordinateReadout
open ActualBoundaryEndpointHomotopyGrid ActualBoundaryPathSubdivision ActualBoundaryPathQuotient
open FixedRootEndpointTransport FixedRootPathSubdivision FixedRootPathConcatenation

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Exact chronological composition on original complement paths. The
combined cover and all overlap equalities are internally supplied. -/
theorem actualBoundaryPathEndpointTransport_trans
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path x y) (q : Path y z) :
    actualBoundaryPathEndpointTransport S hS z0 side hAb eta (p.trans q) =
      actualBoundaryPathEndpointTransport S hS z0 side hAb eta q ∘
        actualBoundaryPathEndpointTransport S hS z0 side hAb eta p := by
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
  let F := actualBoundaryPotentialFunction S hS z0 side hAb eta
  have hC : Continuous C :=
    (nativeConeModelCoordinates_isOpenEmbedding (ASDGeometry.endKnot (K := K) side) z0).continuous
  let pg : Path (C x) (C y) := p.map hC
  let qg : Path (C y) (C z) := q.map hC
  let dp := actualBoundaryPathCoverData S hS z0 side hAb p
  let dq := actualBoundaryPathCoverData S hS z0 side hAb q
  let t := concatTime dp.t dq.t dp.N
  let chart := concatChart dp.chart dq.chart dp.N
  have hpath : (fun r : I => C ((p.trans q) r)) = (fun r : I => (pg.trans qg) r) := by
    change (((p.trans q).map hC) : I → Model 3) = _
    rw [Path.map_trans]
  have hd := concatSubdivision_cover pg qg (fun a => (A a).domain)
    dp.t dp.zero dp.monotone dp.N dp.one dp.chart dp.cover
    dq.t dq.zero dq.monotone dq.N dq.one dq.chart dq.cover
  have hcover : ∀ i < dp.N+dq.N, MapsTo (fun r => C ((p.trans q) r))
      (Icc (t i) (t (i+1))) (A (chart i)).domain := by
    intro i hi
    rw [hpath]
    exact hd.2.2.2 i hi
  have he := actualBoundaryPathEndpointTransport_eq_subdivision S hS z0 side hAb eta
    (p.trans q) t hd.1 hd.2.1 (dp.N+dq.N) hd.2.2.1 chart hcover
  rw [he]
  change rootSubdivisionTransport (fun r => C ((p.trans q) r)) t chart
      (fun a => (A a).phase) F (dp.N+dq.N) = _
  rw [hpath]
  exact concatSubdivision_transport pg qg dp.t dq.t dp.N dq.N dp.one dq.zero
    dp.chart dq.chart (fun a => (A a).phase) F

/-- The constant genuine path gives identity even though its internally
selected cover subdivision need not be the trivial subdivision. -/
theorem actualBoundaryPathEndpointTransport_refl
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryPathEndpointTransport S hS z0 side hAb eta (Path.refl x) = id := by
  let d := actualBoundaryPathCoverData S hS z0 side hAb (Path.refl x)
  exact actualBoundaryPathSubdivision_local_loop S hS z0 side hAb eta x x (Path.refl x)
    (fun _ => (actualBoundaryLocalPhaseData S hS z0 side hAb x).center_mem)
    d.t d.zero d.monotone d.N d.one d.chart d.cover

/-- Composition descends to the genuine endpoint-relative quotient. -/
theorem actualBoundaryPathClassEndpointTransport_trans
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x z (p.trans q) =
      actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta y z q ∘
        actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x y p := by
  refine Quotient.inductionOn₂ p q ?_
  intro a b
  exact actualBoundaryPathEndpointTransport_trans S hS z0 side hAb eta a b

theorem actualBoundaryPathClassEndpointTransport_refl
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x x
      (Path.Homotopic.Quotient.refl x) = id :=
  actualBoundaryPathEndpointTransport_refl S hS z0 side hAb eta x

/-- Internally constructed action of the ORIGINAL based fundamental
group. Function.End multiplication is composition and the original
FundamentalGroup convention is g*h=h.trans g. -/
def actualBoundaryLoopEndpointAction
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x →*
      Function.End (Fin 3 → ℝ) where
  toFun := actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x x
  map_one' := actualBoundaryPathClassEndpointTransport_refl S hS z0 side hAb eta x
  map_mul' g h := actualBoundaryPathClassEndpointTransport_trans S hS z0 side hAb eta h g

#print axioms actualBoundaryPathEndpointTransport_trans
#print axioms actualBoundaryPathEndpointTransport_refl
#print axioms actualBoundaryPathClassEndpointTransport_trans
#print axioms actualBoundaryPathClassEndpointTransport_refl
#print axioms actualBoundaryLoopEndpointAction
end KnotHolonomy.ContractRevision20261031.ActualBoundaryPathConcatenation
end
