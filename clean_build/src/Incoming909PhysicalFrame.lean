import Incoming909JointGate
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
def incoming909PhysicalBasis : Fin 4→E4 :=
 fun i=>original891TargetFrame (Pi.single i (1:ℝ))
theorem incoming909_frame_positive :
 physicalFourVolume incoming909PhysicalBasis=1 := by
 rw [physicalFourVolume_apply]
 change Matrix.det (fun i j:Fin 4=>(Pi.single j (1:ℝ):Fin 4→ℝ) i)=1
 have eq:(fun i j:Fin 4=>(Pi.single j (1:ℝ):Fin 4→ℝ) i)=(1:Matrix (Fin 4) (Fin 4) ℝ):=by
   ext i j
   by_cases h:i=j
   · subst j;simp
   · simp [h]
 rw [eq,Matrix.det_one]

theorem incoming909_frame_jacobian (A:E4→L[ℝ]E4):
 physicalFourVolume (fun i=>A (incoming909PhysicalBasis i))=A.toLinearMap.det := by
 let e:=original891TargetFrame
 let B:Coord 4→ₗ[ℝ]Coord 4:=e.symm.toLinearMap.comp (A.toLinearMap.comp e.toLinearMap)
 have eq:(fun i j:Fin 4=>(A (incoming909PhysicalBasis j)).ofLp i)=
   LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) B:=by
   ext i j
   simp only [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
     B,LinearMap.comp_apply,incoming909PhysicalBasis]
   rfl
 rw [physicalFourVolume_apply,eq,LinearMap.det_toMatrix]
 exact LinearMap.det_conj A.toLinearMap e.symm.toLinearEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
