import P026NativeLCModelRead
import KnotHolonomy.P002I02.MetricChristoffelKoszul

/-! The two existing Levi-Civita implementations for the SAME native metric
are equal. This is obtained from their coordinate formulas, not from a new
connection-compatibility input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeMetricConnectionIdentity
open KnotHolonomy.P002I02 P026LC GC03 GC04
universe u
variable {X : Type u} [TopologicalSpace X] (A : NativeAtlasData X)
  (g : NativeMetricData A)

theorem coordinateMetric_eq (i : A.Chart) (q : Coord A.dimension) :
    coordinateMetric A g i q = nativeCoordinateGram g i ((coordinates A).symm q) := by
  ext j k
  change g.tensor i ((coordinates A).symm q)
    (modelCoordinates.symm (axisVector j)) (modelCoordinates.symm (axisVector k)) = _
  rw [modelCoordinates_symm_axis,modelCoordinates_symm_axis]
  rfl

theorem coordinateMetric_partial (i : A.Chart) (q : Coord A.dimension)
    (hq : (coordinates A).symm q∈A.domain i) (j k l : Fin A.dimension) :
    metricPartial (coordinateMetric A g i) q j k l =
      fderiv ℝ (fun z=>nativeCoordinateGram g i z k l) ((coordinates A).symm q)
        (nativeCoordinateBasis j) := by
  have hs : DifferentiableAt ℝ (fun z=>nativeCoordinateGram g i z k l)
      ((coordinates A).symm q) :=
    ((nativeCoordinateGramEntry_smooth g i k l).contDiffAt
      ((A.domain_open i).mem_nhds hq)).differentiableAt (by simp)
  simp only [metricPartial,coordinateMetric_eq]
  change fderiv ℝ ((fun z=>nativeCoordinateGram g i z k l) ∘ (coordinates A).symm) q
    (axisVector j)=_
  rw [fderiv_comp q hs (coordinates A).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  exact congrArg (fun v=>fderiv ℝ (fun z=>nativeCoordinateGram g i z k l)
    ((coordinates A).symm q) v) (modelCoordinates_symm_axis j)

theorem coordinateMetric_christoffel (i : A.Chart) (z : A.Model)
    (hz : z∈A.domain i) (out j k : Fin A.dimension) :
    GC03.christoffel (coordinateMetric A g i) (coordinates A z) out j k =
      metricChristoffelSymbol g i z out j k := by
  have hq : (coordinates A).symm (coordinates A z)∈A.domain i := by simpa using hz
  simp only [GC03.christoffel,metricChristoffelSymbol,
    coordinateMetric_partial A g i (coordinates A z) hq,
    coordinateMetric_eq,ContinuousLinearEquiv.symm_apply_apply,one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [nativeCoordinateGramDerivative_symmetric g i z hz l j]

theorem nativeLC_basis_eq (i : A.Chart) (z : A.Model) (hz : z∈A.domain i)
    (j k : Fin A.dimension) :
    nativeLC A g i z (nativeCoordinateBasis j) (nativeCoordinateBasis k)=
      metricChristoffel g i z (nativeCoordinateBasis j) (nativeCoordinateBasis k) := by
  apply (coordinates A).injective
  ext out
  rw [nativeLC_apply,ContinuousLinearEquiv.apply_symm_apply]
  change coordinateLC (coordinateMetric A g i) (coordinates A z)
    (modelCoordinates (EuclideanSpace.basisFun (Fin A.dimension) ℝ j))
    (modelCoordinates (EuclideanSpace.basisFun (Fin A.dimension) ℝ k)) out = _
  rw [modelCoordinates_basis,modelCoordinates_basis,coordinateLC_basis,
    coordinateMetric_christoffel A g i z hz]
  rw [metricChristoffel_basis]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change metricChristoffelSymbol g i z out j k =
    ∑ c, metricChristoffelSymbol g i z c j k * (modelCoordinates
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ c)) out
  simp [modelCoordinates_basis,axisVector,Pi.single_apply]

theorem nativeLC_eq_metricChristoffel (i : A.Chart) (z : A.Model)
    (hz : z∈A.domain i) : nativeLC A g i z=metricChristoffel g i z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hv := (nativeCoordinateBasis (A:=A)).toBasis.sum_repr v
  have hw := (nativeCoordinateBasis (A:=A)).toBasis.sum_repr w
  rw [←hv,←hw]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [OrthonormalBasis.coe_toBasis]
  rw [nativeLC_basis_eq A g i z hz k j]

#print axioms nativeLC_eq_metricChristoffel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeMetricConnectionIdentity
