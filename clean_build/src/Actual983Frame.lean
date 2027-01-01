import Retained982ActualOverlapV4
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open GC03
/-- Flip one real tangential coordinate; leave both normal coordinates 2 and 3 intact. -/
def axis953Reflect (x:Coord 4) : Coord 4 :=fun i=>if i=0 then -x i else x i
def axis953ReflectionLinear : Coord 4 ≃ₗ[ℝ] Coord 4 where
  toFun:=axis953Reflect
  invFun:=axis953Reflect
  left_inv x:=by ext i; by_cases h:i=0 <;> simp [axis953Reflect,h]
  right_inv x:=by ext i; by_cases h:i=0 <;> simp [axis953Reflect,h]
  map_add' a b:=by ext i; by_cases h:i=0 <;> simp [axis953Reflect,h,add_comm]
  map_smul' r x:=by ext i; by_cases h:i=0 <;> simp [axis953Reflect,h]
def axis953Reflection : Coord 4 ≃L[ℝ] Coord 4:=axis953ReflectionLinear.toContinuousLinearEquiv

theorem axis953_reflect_normal (x:Coord 4):
 axis953Reflection x 2=x 2 ∧ axis953Reflection x 3=x 3:=by
 change (if (2:Fin 4)=0 then -x 2 else x 2)=x 2 ∧ (if (3:Fin 4)=0 then -x 3 else x 3)=x 3
 norm_num

theorem axis953_reflect_det : axis953Reflection.toLinearMap.det = -1 :=by
 let b:=Pi.basisFun ℝ (Fin 4)
 let v:=fun i:Fin 4=>if i=0 then (-1:ℝ) else 1
 have eq:LinearMap.toMatrix b b axis953Reflection.toLinearMap = Matrix.diagonal v :=by
   ext i j
   simp only [b,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
   change axis953Reflect (Pi.single j (1:ℝ)) i = (Matrix.diagonal v) i j
   by_cases h:i=j
   · subst j
     simp [axis953Reflect,v]
   · simp [axis953Reflect,v,h]
 rw [←LinearMap.det_toMatrix b,eq,Matrix.det_diagonal,Fin.prod_univ_four]
 norm_num [v]
#print axioms axis953_reflect_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
