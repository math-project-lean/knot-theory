import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalCapNoExtraPoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG06ActualPositiveEightRectangles
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightBlockCubeFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open GC03 GC02 GC11
def Eucl (n : ℕ) : Coord n ≃L[ℝ] V n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
def rawDoubleToFour : DoubleCoordinates ≃ₗ[ℝ] Coord 4 where
  toFun x := ![x.1 0,x.1 1,x.1 2,x.2]
  invFun y := (fun i => y i.castSucc,y 3)
  left_inv x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  right_inv y := by funext i;fin_cases i <;> rfl
  map_add' x y := by funext i;fin_cases i <;> rfl
  map_smul' c x := by funext i;fin_cases i <;> rfl
def nativeDoubleFour := rawDoubleToFour.toContinuousLinearEquiv.trans (Eucl 4)
def nativeDoubleEight : (DoubleCoordinates × DoubleCoordinates) ≃L[ℝ] V 8 :=
  ((rawDoubleToFour.toContinuousLinearEquiv.prodCongr rawDoubleToFour.toContinuousLinearEquiv).trans eightCoordinates).trans (Eucl 8)
theorem nativeDoubleFour_axes (x : DoubleCoordinates) : (∀ i : Fin 3,nativeDoubleFour x i.castSucc = x.1 i) ∧ nativeDoubleFour x (Fin.last 3) = x.2 := by
  constructor
  · intro i; fin_cases i <;> rfl
  · rfl
theorem original_product_axes (x : DoubleCoordinates × DoubleCoordinates) (b : Bool) (i : Fin 4) :
    nativeDoubleEight x (axis44 b i) = nativeDoubleFour (if b then x.2 else x.1) i := by
  cases b <;> fin_cases i <;> rfl
#print axioms original_product_axes
#print axioms nativeDoubleFour_axes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
