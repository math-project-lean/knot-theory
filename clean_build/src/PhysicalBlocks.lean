import DiracCurvature
import LocalPair
import GeometrySourceFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


open KnotHolonomy.ContractRevision20261117.SourceForward0306
open scoped Matrix Kronecker

abbrev RGB := EuclideanSpace ℝ (Fin 3)
abbrev Row := Fin 4 × Fin 3
abbrev Spin := Matrix (Fin 4) (Fin 4) ℝ
abbrev Hue := Matrix (Fin 3) (Fin 3) ℝ
abbrev Band := Matrix Row Row ℝ
abbrev pack : Row ≃ Fin 12 := finProdFinEquiv
abbrev FlatOp := Fibre →L[ℝ] Fibre
abbrev ColOp := RGB →L[ℝ] RGB
abbrev stack : (Fin 4 → RGB) ≃L[ℝ] Fibre := P038Geometry.flattenEuclidean 4 3

def readCol (j : Fin 4) : Fibre →L[ℝ] RGB :=
  (ContinuousLinearMap.proj j).comp stack.symm.toContinuousLinearMap

def injectCol (j : Fin 4) : RGB →L[ℝ] Fibre :=
  stack.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => RGB) j)

def block (L : FlatOp) (i j : Fin 4) : ColOp := (readCol i).comp (L.comp (injectCol j))

def spread : ColOp →L[ℝ] FlatOp :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ Fibre RGB Fibre (injectCol i)).comp
    ((ContinuousLinearMap.compL ℝ Fibre RGB RGB).flip (readCol i))

def fibreMatrix (L : FlatOp) : Band :=
  Matrix.of fun i j => L (EuclideanSpace.single (pack j) 1) (pack i)

def colourMatrix (L : ColOp) : Hue :=
  Matrix.of fun i j => L (EuclideanSpace.single j 1) i

def IsSpin (L : FlatOp) : Prop := ∃ σ : Spin, fibreMatrix L = σ ⊗ₖ (1:Hue)

theorem stack_read (f : Fin 4 → RGB) (i : Fin 4) (a : Fin 3) :
    stack f (pack (i,a)) = f i a := by
  simp [stack, P038Geometry.flattenEuclidean,pack]

theorem readCol_read (x : Fibre) (i : Fin 4) (a : Fin 3) :
    readCol i x a = x (pack (i,a)) := rfl

theorem readCol_stack (f : Fin 4 → RGB) (i : Fin 4) : readCol i (stack f) = f i := by
  change stack.symm (stack f) i = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem readCol_inject (i j : Fin 4) (x : RGB) :
    readCol i (injectCol j x) = if i=j then x else 0 := by
  change readCol i (stack (Pi.single j x)) = _
  rw [readCol_stack,Pi.single_apply]

theorem readCol_spread (L : ColOp) (v : Fibre) (i : Fin 4) :
    readCol i (spread L v) = L (readCol i v) := by
  simp only [spread,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply,ContinuousLinearMap.flip_apply,map_sum,readCol_inject]
  simp

#print axioms RGB
#print axioms Row
#print axioms Spin
#print axioms Hue
#print axioms Band
#print axioms pack
#print axioms stack
#print axioms readCol
#print axioms injectCol
#print axioms block
#print axioms spread
#print axioms fibreMatrix
#print axioms colourMatrix
#print axioms IsSpin
#print axioms stack_read
#print axioms readCol_read
#print axioms readCol_stack
#print axioms readCol_inject
#print axioms readCol_spread
end Knot036.Chart
end
