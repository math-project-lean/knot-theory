import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
import Mathlib.MeasureTheory.Constructions.Pi

/-! The actual four-dimensional Lebesgue model, split into the original
three-dimensional Pi coordinate space and the unchanged real end time.
The map is volume preserving.  The Pi coordinate space has its original
norm; no incompatible isometry is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SphereIntegration

def nativeEndEuclideanSplit : Model 4 ≃L[ℝ] Model 3 × Model 1 :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 1)

def nativeEndCoordinateSplit : Model 4 ≃L[ℝ] R3 × ℝ :=
  nativeEndEuclideanSplit.trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))

theorem nativeEndEuclideanSplit_measurePreserving :
    MeasurePreserving nativeEndEuclideanSplit := by
  have h₁ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : (Fin 3 ⊕ Fin 1) ≃ Fin 4).symm).measurePreserving
  have h₂ := (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 3 ⊕ Fin 1 => ℝ)).measurePreserving
  have h₃ := WithLp.volume_preserving_ofLp (Model 3) (Model 1)
  exact h₃.comp (h₂.comp h₁)

theorem nativeEndCoordinateSplit_measurePreserving :
    MeasurePreserving nativeEndCoordinateSplit := by
  have h₃ : MeasurePreserving (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h₁ : MeasurePreserving (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)) :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  exact (h₃.prod h₁).comp nativeEndEuclideanSplit_measurePreserving

theorem nativeEndCoordinateSplit_symm_measurePreserving :
    MeasurePreserving nativeEndCoordinateSplit.symm :=
  MeasurePreserving.symm nativeEndCoordinateSplit.toHomeomorph.toMeasurableEquiv
    nativeEndCoordinateSplit_measurePreserving

theorem nativeEndCoordinateSplit_basis_spatial (i : Fin 3) :
    nativeEndCoordinateSplit (EuclideanSpace.basisFun (Fin 4) ℝ i.castSucc) =
      (Pi.single i 1,0) := by
  apply Prod.ext
  · ext j
    change (EuclideanSpace.basisFun (Fin 4) ℝ i.castSucc) j.castSucc = (Pi.single i (1 : ℝ) : R3) j
    rw [EuclideanSpace.basisFun_apply]
    fin_cases i <;> fin_cases j <;> simp
  · change (EuclideanSpace.basisFun (Fin 4) ℝ i.castSucc) 3 = 0
    rw [EuclideanSpace.basisFun_apply]
    fin_cases i <;> simp

theorem nativeEndCoordinateSplit_basis_time :
    nativeEndCoordinateSplit (EuclideanSpace.basisFun (Fin 4) ℝ 3) = (0,1) := by
  apply Prod.ext
  · ext j
    change (EuclideanSpace.basisFun (Fin 4) ℝ 3) j.castSucc = 0
    rw [EuclideanSpace.basisFun_apply]
    fin_cases j <;> simp
  · change (EuclideanSpace.basisFun (Fin 4) ℝ 3) 3 = 1
    rw [EuclideanSpace.basisFun_apply]
    simp

#print axioms nativeEndCoordinateSplit_measurePreserving

end KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit
