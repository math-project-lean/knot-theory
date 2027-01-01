import SC24SimplexCoordinates
import SC24PairIntegration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory Convexity
open scoped Simplicial BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC22R1 SC20Actual SC22
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

theorem affineSimplexPoint_map {m r : ℕ} (f : ⦋r⦌ ⟶ ⦋m⦌)
    (z : IF01.Coordinates r) (hz : z ∈ IF01.coordinateSimplex r) :
    StdSimplex.map f (affineSimplexPoint r z hz) =
      affineSimplexPoint m (simplexCoordinateMap f z) (simplexCoordinateMap_mem f z hz) := by
  apply StdSimplex.ext
  ext i
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype _ _ (by intro j; simp)]
  change (∑ j, (Finsupp.single (f.toOrderHom j) (IF03.toBarycentric r z j)) i) =
    IF03.toBarycentric m (simplexCoordinateMap f z) i
  rw [simplexCoordinateMap_barycentric]
  simp only [Finsupp.single_apply, baryMap, LinearMap.coe_mk, AddHom.coe_mk]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem pullbackCoefficient_natural (m r k : ℕ) (f : ⦋r⦌ ⟶ ⦋m⦌)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (a : SC01.OmegaF x d n hn k) :
    EqOn (pullbackCoefficient x d n hn r k
      ((actualSmoothSingular x d n hn).map f.op s) a)
      (fun z => (pullbackCoefficient x d n hn m k s a (simplexCoordinateMap f z)).compContinuousLinearMap
        (simplexCoordinateDerivative f)) (IF01.coordinateSimplex r) := by
  let t := (actualSmoothSingular x d n hn).map f.op s
  apply simplexCoefficient_natural x d n hn m r k s.val s.property t.val t.property
    (simplexCoordinateMap f) (simplexCoordinateMap_smooth f)
    (fun z hz => simplexCoordinateMap_mem f z hz)
    (fun _ => simplexCoordinateDerivative f)
    (simplexCoordinateMap_hasFDerivAt f)
  intro z hz
  change (TopCat.toSSetObjEquiv _ _
    ((TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).map f.op s.val))
    (affineSimplexPoint r z hz) = _
  rw [TopCat.toSSetObjEquiv_naturality_apply, affineSimplexPoint_map]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
