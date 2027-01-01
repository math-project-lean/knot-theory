import GeometrySourcePairing
import GeometryFiniteCoefficientEnergy
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualSobolev
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteJets
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.ContractRevision20261125.P003
open P038Geometry
namespace P038.BoundaryCoordinates

/-- The three literal FixedCone colour probes, retaining the original
real trace-Hilbert su2 fibre. -/
def colourLinear : HilbertSU2 ≃ₗ[ℝ] NativeE 3 where
  toFun v := WithLp.toLp 2 (fun a => FixedCone.colorCoordinate a v)
  invFun w := WithLp.toLp 2 (w 0, ⟨w 1,w 2⟩)
  left_inv v := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> rfl
  right_inv w := by
    apply PiLp.ext
    intro a
    fin_cases a <;> rfl
  map_add' v w := by
    apply PiLp.ext
    intro a
    exact (FixedCone.colorCoordinate a).map_add v w
  map_smul' r v := by
    apply PiLp.ext
    intro a
    exact (FixedCone.colorCoordinate a).map_smul r v

/-- Exact original colour metric, not a rank replacement. -/
def colour : HilbertSU2 ≃ₗᵢ[ℝ] NativeE 3 :=
  { colourLinear with
    norm_map' := by
      intro v
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,← real_inner_self_eq_norm_sq,
        FixedCone.color_inner]
      simp only [colourLinear,Real.inner_apply]
      apply Finset.sum_congr rfl
      intro j _
      rfl }

def covector : (BoundaryI01Atlas.E3 →L[ℝ] HilbertSU2) ≃L[ℝ] (Fin 3 → NativeE 3) :=
  (((EuclideanSpace.equiv (Fin 3) ℝ).arrowCongr colour.toContinuousLinearEquiv).trans
    (ContinuousLinearEquiv.piRing (Fin 3)))

private def blocks : (NativeE 3 × (Fin 3 → NativeE 3)) ≃L[ℝ] (Fin 4 → NativeE 3) :=
  ({ toFun := fun p => Fin.cons p.1 p.2
     invFun := fun f => (f 0,Fin.tail f)
     left_inv := by intro p; rfl
     right_inv := by intro f; exact Fin.cons_self_tail f
     map_add' := by intro p q; funext j; fin_cases j <;> rfl
     map_smul' := by intro r p; funext j; fin_cases j <;> rfl } :
    (NativeE 3 × (Fin 3 → NativeE 3)) ≃ₗ[ℝ] (Fin 4 → NativeE 3)).toContinuousLinearEquiv

/-- The actual scalar probe followed by the three actual covector probes. -/
def slots : BoundaryActualTransport.Fiber ≃L[ℝ] (Fin 4 → NativeE 3) :=
  (colour.toContinuousLinearEquiv.prodCongr covector).trans blocks

def readout : BoundaryActualTransport.Fiber ≃L[ℝ] NativeE 12 :=
  slots.trans (flattenEuclidean 4 3)

@[simp] theorem slots_zero (v : BoundaryActualTransport.Fiber) : slots v 0 = colour v.1 := rfl

theorem slots_succ (v : BoundaryActualTransport.Fiber) (j : Fin 3) :
    slots v j.succ = colour (v.2 (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  change colour (v.2 ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single j 1))) = _
  congr 2
  ext k
  simp [EuclideanSpace.basisFun_apply,Pi.single_apply]

theorem readout_norm_sq (v : BoundaryActualTransport.Fiber) :
    ‖readout v‖^2 = ∑ j : Fin 4, ‖slots v j‖^2 :=
  flattenEuclidean_norm_sq 4 3 (slots v)

end P038.BoundaryCoordinates
