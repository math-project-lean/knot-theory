import Field809AllAxes
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG02.Reentry983

theorem field809_gauge_symm_normal (a:ℝ) (z:Model 4):
 ((retained950NativeGauge a).symm z) 2=z 2 ∧ ((retained950NativeGauge a).symm z) 3=z 3:=by
 change ((axis953Frame a).symm (original891SourceFrame.symm z)) 2=z 2 ∧
  ((axis953Frame a).symm (original891SourceFrame.symm z)) 3=z 3
 by_cases h:a<0
 · simp only [axis953Frame,h,↓reduceIte]
   change (if (2:Fin 4)=0 then -z 2 else z 2)=z 2 ∧ (if (3:Fin 4)=0 then -z 3 else z 3)=z 3
   norm_num
 · simp only [axis953Frame,h,↓reduceIte]
   exact ⟨rfl,rfl⟩
#print axioms field809_gauge_symm_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
