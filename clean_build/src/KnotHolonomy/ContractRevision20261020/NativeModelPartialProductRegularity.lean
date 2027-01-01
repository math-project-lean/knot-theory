import KnotHolonomy.ContractRevision20261020.NativeModelWeakFourierSobolev

/-! Multiplying the actual corrected scalar partial by another actual
tensor coefficient gives a finite combination of products involving the
SAME tensor or its SAME next jet. This is an exact scalar identity with
the original smooth B/Gamma, independent of any bracket derivation law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open NativeCovariantCalculus NativeModelCovariantPartialBounds

variable {n p r t : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance nativeModelPartialProductEndNormed : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeModelPartialProductConnectionNormed :
    NormedAddCommGroup (Model n →L[ℝ] W →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup

theorem nativeModelScalarPartial_mul_localFourierSobolev
    (b : Module.Basis (Fin t) ℝ W) (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (U : Set (Model n)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (df : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W)
    (h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) W)
    (s : ℝ)
    (hfh : ∀ (index : Fin p → Fin n) (out : Fin t)
        (index' : Fin r → Fin n) (out' : Fin t),
      nativeLocalFourierSobolev U (fun z => nativeModelScalarTensorCoefficient b f index out z*
        nativeModelScalarTensorCoefficient b h index' out' z) s)
    (hdfh : ∀ (index : Fin (p+1) → Fin n) (out : Fin t)
        (index' : Fin r → Fin n) (out' : Fin t),
      nativeLocalFourierSobolev U (fun z => nativeModelScalarTensorCoefficient b df index out z*
        nativeModelScalarTensorCoefficient b h index' out' z) s)
    (i : Fin n) (index : Fin p → Fin n) (out : Fin t)
    (index' : Fin r → Fin n) (out' : Fin t) :
    nativeLocalFourierSobolev U (fun z => nativeModelScalarPartialCoefficient b g B f df i index out z*
      nativeModelScalarTensorCoefficient b h index' out' z) s := by
  let H : Model n → ℝ := nativeModelScalarTensorCoefficient b h index' out'
  have hconn (input : Fin t) : nativeLocalFourierSobolev U
      (fun z => nativeModelConnectionScalarCoefficient b B i out input z*
        (nativeModelScalarTensorCoefficient b f index input z*H z)) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU (hfh index input index' out')
      (nativeModelConnectionScalarCoefficient_contDiffOn b B U hB i out input)
  have hchrist (slot : Fin p) (l : Fin n) : nativeLocalFourierSobolev U
      (fun z => christoffel g (0 : Model n) z l i (index slot)*
        (nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z*H z)) s :=
    nativeLocalFourierSobolev_mul_contDiffOn hU (hfh (Function.update index slot l) out index' out')
      (actualModelChristoffel_contDiff g l i (index slot)).contDiffOn
  have hsumconn := nativeLocalFourierSobolev_finsetSum Finset.univ U s
    (fun input z => nativeModelConnectionScalarCoefficient b B i out input z*
      (nativeModelScalarTensorCoefficient b f index input z*H z)) hconn
  have hsumchrist := nativeLocalFourierSobolev_finsetSum Finset.univ U s
    (fun slot z => ∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot)*
      (nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z*H z))
    (fun slot => nativeLocalFourierSobolev_finsetSum Finset.univ U s
      (fun l z => christoffel g (0 : Model n) z l i (index slot)*
        (nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z*H z)) (hchrist slot))
  have hexact : (fun z => nativeModelScalarPartialCoefficient b g B f df i index out z*H z) =
      ((fun z => nativeModelScalarTensorCoefficient b df (Fin.cons i index) out z*H z)-
        (fun z => ∑ input : Fin t, nativeModelConnectionScalarCoefficient b B i out input z*
          (nativeModelScalarTensorCoefficient b f index input z*H z)))+
        (fun z => ∑ slot : Fin p, ∑ l : Fin n, christoffel g (0 : Model n) z l i (index slot)*
          (nativeModelScalarTensorCoefficient b f (Function.update index slot l) out z*H z)) := by
    funext z
    rw [nativeModelScalarPartialCoefficient_eq]
    simp only [Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,Finset.sum_mul,mul_assoc]
  rw [hexact]
  exact nativeLocalFourierSobolev_add
    (nativeLocalFourierSobolev_sub (hdfh (Fin.cons i index) out index' out') hsumconn) hsumchrist

end KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
