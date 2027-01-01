import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualGeneratedSeamCube
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalNormalFirstParity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01
def collarDiag (r h : ℝ) : V 4 →L[ℝ] V 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => (if i = 3 then h else r) • EuclideanSpace.proj i))
theorem collarDiag_read (r h : ℝ) (y : V 4) (i : Fin 4) : collarDiag r h y i = (if i=3 then h else r)*y i := rfl
private theorem det4 (L : V 4 →L[ℝ] V 4) :
    (Matrix.det (fun i j : Fin 4 => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i)) = L.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hh := LinearMap.det_toMatrix b L.toLinearMap
  rw [←show LinearMap.det L.toLinearMap = L.det from rfl,←hh]
  congr 1;ext i j;simp [LinearMap.toMatrix_apply,b,OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
theorem collarDiag_det (r h : ℝ) : (collarDiag r h).det = r^3*h := by
  rw [←det4]
  let v : Fin 4 → ℝ := fun i => if i=3 then h else r
  have eq : (fun i j : Fin 4 => collarDiag r h (EuclideanSpace.basisFun (Fin 4) ℝ j) i) = Matrix.diagonal v := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [v,collarDiag_read,Matrix.diagonal,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  rw [eq,Matrix.det_diagonal]; simp [v,Fin.prod_univ_succ];ring
def trueSeamClock (u : Raw3) (r ε : ℝ) (y : V 4) : V 4 :=
  tangentNormalSplit4.symm (u + r • tanCube (tangentialProjection y),inwardTime ε y)
def innerDifferential (r ε : ℝ) := normalFirstToLast.symm.toContinuousLinearMap.comp (collarDiag r (ε/4))
theorem smallCoords : ∀ᶠ y : V 4 in 𝓝 0,∀ i : Fin 4,y i ∈ Icc (-1:ℝ) 1 := by
  apply Filter.eventually_all.mpr;intro i
  have h : ContinuousAt (fun y : V 4 => y i) 0 := (EuclideanSpace.proj i).continuous.continuousAt
  apply (h.eventually (Ioo_mem_nhds (show (-1:ℝ) < (0:V 4) i by norm_num) (show (0:V 4) i < 1 by norm_num))).mono
  intro y hy;exact ⟨hy.1.le,hy.2.le⟩
theorem innerDifferential_atZero (u : Raw3) (r ε : ℝ) : HasFDerivAt (trueSeamClock u r ε) (innerDifferential r ε) 0 := by
  have H := (innerDifferential r ε).hasFDerivAt (x:=0)
  have H' := H.const_add (trueSeamClock u r ε 0)
  apply H'.congr_of_eventuallyEq
  filter_upwards [smallCoords] with y hy
  have clamp (i : Fin 4) : max (-1) (min 1 (y i)) = y i := unitClamp_eq _ (hy i)
  apply normalFirstToLast.injective
  rw [map_add]
  change nativeDoubleFour (tangentNormalSplit4 (tangentNormalSplit4.symm _)) =
    nativeDoubleFour (tangentNormalSplit4 (tangentNormalSplit4.symm _)) + normalFirstToLast (normalFirstToLast.symm (collarDiag r (ε/4) y))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · change u 0 + r * unitClamp (y 0) = (u 0 + r * unitClamp 0) + r * y 0
    rw [unitClamp_eq _ (hy 0)];simp [unitClamp]
  · change u 1 + r * unitClamp (y 1) = (u 1 + r * unitClamp 0) + r * y 1
    rw [unitClamp_eq _ (hy 1)];simp [unitClamp]
  · change u 2 + r * unitClamp (y 2) = (u 2 + r * unitClamp 0) + r * y 2
    rw [unitClamp_eq _ (hy 2)];simp [unitClamp]
  · change ε/4*(unitClamp (y 3)+1) = ε/4*(unitClamp 0+1) + ε/4*y 3
    rw [unitClamp_eq _ (hy 3)];simp [unitClamp];ring
#print axioms innerDifferential_atZero
#print axioms collarDiag_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
