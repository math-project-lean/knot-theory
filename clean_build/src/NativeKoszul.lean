import KnotHolonomy.P002I02.MetricLeviCivita
import P026NativeLCOperator

noncomputable section

open Filter
open Set
open Topology
open scoped BigOperators ContDiff Matrix

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {M : Type*} [TopologicalSpace M] (A : NativeAtlasData M)
  (g : NativeMetricData A) (i : A.Chart)

local notation "b" => nativeCoordinateBasis (A := A)
local notation "co" => P026LC.coordinates A
local notation "G" => nativeCoordinateGram g i
local notation "G₀" => P026LC.coordinateMetric A g i

private theorem basis_coordinates (j : Fin A.dimension) :
    (co) ((b) j) = GC03.axisVector j := by
  funext k
  change ((EuclideanSpace.basisFun (Fin A.dimension) ℝ) j) k = (Pi.single j 1 : Fin A.dimension → ℝ) k
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]

private theorem axis_coordinates (j : Fin A.dimension) :
    (co).symm (GC03.axisVector j) = (b) j := by
  apply (co).injective
  exact ((co).apply_symm_apply (GC03.axisVector j)).trans (basis_coordinates A j).symm

private theorem coordinate_gram (z : A.Model) : (G₀) ((co) z) = (G) z := by
  apply Matrix.ext
  intro j k
  change g.tensor i ((co).symm ((co) z))
      ((co).symm (GC03.axisVector j)) ((co).symm (GC03.axisVector k)) =
    g.tensor i z ((b) j) ((b) k)
  rw [ContinuousLinearEquiv.symm_apply_apply, axis_coordinates A j, axis_coordinates A k]

private theorem coordinate_partial (z : A.Model) (hz : z ∈ A.domain i)
    (a j k : Fin A.dimension) :
    GC03.metricPartial (G₀) ((co) z) a j k =
      fderiv ℝ (fun y => (G) y j k) z ((b) a) := by
  let f : A.Model → ℝ := fun y => (G) y j k
  have hSmooth := (g.smooth i).contDiffAt ((A.domain_open i).mem_nhds hz)
  have hf : DifferentiableAt ℝ f z := by
    change DifferentiableAt ℝ (fun y => g.tensor i y ((b) j) ((b) k)) z
    exact ((hSmooth.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hRead : (fun q => (G₀) q j k) = f ∘ (co).symm := by
    funext q
    have h := congrFun (congrFun (coordinate_gram A g i ((co).symm q)) j) k
    simpa only [Function.comp_apply,f,ContinuousLinearEquiv.apply_symm_apply] using h
  have hfAt : HasFDerivAt f (fderiv ℝ f z) ((co).symm ((co) z)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hf.hasFDerivAt
  have hDeriv : fderiv ℝ (f ∘ (co).symm) ((co) z) =
      (fderiv ℝ f z).comp (co).symm.toContinuousLinearMap :=
    (hfAt.comp ((co) z) (co).symm.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [GC03.metricPartial, hRead, hDeriv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f z ((co).symm (GC03.axisVector a)) = _
  rw [axis_coordinates A a]

private theorem gram_partial_swap (z : A.Model) (hz : z ∈ A.domain i)
    (a j k : Fin A.dimension) :
    fderiv ℝ (fun y => (G) y j k) z ((b) a) =
      fderiv ℝ (fun y => (G) y k j) z ((b) a) := by
  have h : (fun y => (G) y j k) =ᶠ[𝓝 z] (fun y => (G) y k j) :=
    ((A.domain_open i).eventually_mem hz).mono (fun y hy => g.symmetric i y hy ((b) j) ((b) k))
  exact congrArg (fun D : A.Model →L[ℝ] ℝ => D ((b) a)) (h.fderiv_eq (𝕜 := ℝ))

private theorem coordinate_axes {m : ℕ} (P : GC03.MetricCoeff m) (q : GC03.Coord m)
    (out j k : Fin m) :
    (P026LC.coordinateLC P q (GC03.axisVector j) (GC03.axisVector k)) out =
      GC04.frameConnection (P q) (GC03.metricPartial P q) j out k := by
  let C := GC04.frameConnection (P q) (GC03.metricPartial P q)
  rw [P026LC.coordinateLC_apply, P026LC.bilinearContract]
  have hSingle :
      (∑ l : Fin m, (GC03.axisVector j) l • (C l).mulVec (GC03.axisVector k)) =
        (C j).mulVec (GC03.axisVector k) := by
    rw [Fintype.sum_eq_single j]
    · simp [GC03.axisVector, Pi.single_apply]
    · intro l hl
      simp [GC03.axisVector, Pi.single_apply, hl]
  exact (congrArg (fun v : GC03.Coord m => v out) hSingle).trans
    (congrFun (Matrix.mulVec_single_one (C j) k) out)

private theorem coordinate_christoffel (z : A.Model) (hz : z ∈ A.domain i)
    (out j k : Fin A.dimension) :
    (P026LC.coordinateLC (G₀) ((co) z) (GC03.axisVector j) (GC03.axisVector k)) out =
      metricChristoffelSymbol g i z out j k := by
  rw [coordinate_axes, GC04.frameConnection, Matrix.mul_apply, coordinate_gram A g i z]
  simp only [GC04.lower, coordinate_partial A g i z hz, metricChristoffelSymbol, one_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [gram_partial_swap A g i z hz k l j]
  ring

private theorem coordinates_sum_basis (c : GC03.Coord A.dimension) :
    (co) (∑ j, c j • (b) j) = c := by
  have hb : (∑ j, ((co).symm c) j • (b) j) = (co).symm c := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ).sum_repr ((co).symm c)
  have hc (j : Fin A.dimension) : ((co).symm c) j = c j :=
    congrFun ((co).apply_symm_apply c) j
  have he : (∑ j, c j • (b) j) = ∑ j, ((co).symm c) j • (b) j :=
    Finset.sum_congr rfl (fun j _ => congrArg (fun r : ℝ => r • (b) j) (hc j).symm)
  exact (congrArg (co) (he.trans hb)).trans ((co).apply_symm_apply c)

theorem native_koszul (z : A.Model) (hz : z ∈ A.domain i) :
    P026LC.nativeLC A g i z = metricChristoffel g i z := by
  have hBasis (j k : Fin A.dimension) :
      P026LC.nativeLC A g i z ((b) j) ((b) k) =
        metricChristoffel g i z ((b) j) ((b) k) := by
    apply (co).injective
    funext out
    rw [P026LC.nativeLC_apply, ContinuousLinearEquiv.apply_symm_apply,
      basis_coordinates A j, basis_coordinates A k, coordinate_christoffel A g i z hz out j k,
      metricChristoffel_basis]
    exact (congrFun (coordinates_sum_basis A (fun l => metricChristoffelSymbol g i z l j k)) out).symm
  apply ContinuousLinearMap.coe_injective
  apply (b).toBasis.ext
  intro j
  change P026LC.nativeLC A g i z ((b) j) = metricChristoffel g i z ((b) j)
  apply ContinuousLinearMap.coe_injective
  apply (b).toBasis.ext
  intro k
  exact hBasis j k

theorem native_torsion (z : A.Model) (hz : z ∈ A.domain i) (u v : A.Model) :
    P026LC.nativeLC A g i z u v = P026LC.nativeLC A g i z v u := by
  rw [native_koszul A g i z hz]
  exact metricChristoffel_torsionFree g i z hz u v

theorem native_metric (z : A.Model) (hz : z ∈ A.domain i) (u v w : A.Model) :
    fderiv ℝ (g.tensor i) z u v w =
      g.tensor i z (P026LC.nativeLC A g i z u v) w +
      g.tensor i z v (P026LC.nativeLC A g i z u w) := by
  rw [native_koszul A g i z hz]
  exact metricChristoffel_metricCompatible g i z hz u v w

#print axioms native_koszul
#print axioms native_torsion
#print axioms native_metric

end Knot036.Chart
end
