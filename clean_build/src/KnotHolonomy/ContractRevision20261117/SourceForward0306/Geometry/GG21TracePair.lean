import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualBoundaryForward
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TracePair
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis

def tracePair (A B : Matrix2) : ℝ := -(1/2:ℝ) * (Matrix.trace (A*B)).re

theorem original_inner_tracePair (A B : AdjointModel) :
    ⟪A,B⟫_ℝ = tracePair (modelMatrix A) (modelMatrix B) := by
  rw [← nativeHilbertEquiv_inner,SU2HilbertTrace.inner_eq_neg_half_trace,
    toMatrix_nativeHilbertEquiv,toMatrix_nativeHilbertEquiv]
  rfl

theorem tracePair_hasDerivAt (F G : ℝ→Matrix2) (F' G' : Matrix2) (t : ℝ)
    (hF : ∀i j,HasDerivAt (fun s=>F s i j) (F' i j) t)
    (hG : ∀i j,HasDerivAt (fun s=>G s i j) (G' i j) t) :
    HasDerivAt (fun s=>tracePair (F s) (G s))
      (tracePair F' (G t)+tracePair (F t) G') t := by
  have h := (((hF 0 0).mul (hG 0 0)).add ((hF 0 1).mul (hG 1 0))).add
    (((hF 1 0).mul (hG 0 1)).add ((hF 1 1).mul (hG 1 1)))
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul (-(1/2:ℝ))
  convert hr using 1 <;>
    simp [tracePair,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
      Complex.add_re] <;> ring

theorem tracePair_covariant_cancel (H A B D : Matrix2) :
    tracePair (-(H*A-A*H)) B + tracePair A (D-(H*B-B*H)) = tracePair A D := by
  simp [tracePair,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im]
  ring

theorem tracePair_parallel_hasDerivAt (H : Matrix2) (F G : ℝ→Matrix2) (D : Matrix2) (t : ℝ)
    (hF : ∀i j,HasDerivAt (fun s=>F s i j) (-(H*F t-F t*H) i j) t)
    (hG : ∀i j,HasDerivAt (fun s=>G s i j) ((D-(H*G t-G t*H)) i j) t) :
    HasDerivAt (fun s=>tracePair (F s) (G s)) (tracePair (F t) D) t := by
  have h:=tracePair_hasDerivAt F G (-(H*F t-F t*H)) (D-(H*G t-G t*H)) t hF hG
  rw [tracePair_covariant_cancel] at h
  exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TracePair
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TracePair.original_inner_tracePair
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TracePair.tracePair_parallel_hasDerivAt
