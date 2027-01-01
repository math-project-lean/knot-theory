import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketCalculus
import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

theorem originalHilbert_inner_coordinates (a b : HilbertSU2) :
    inner ℝ a b = a.fst*b.fst+a.snd.re*b.snd.re+a.snd.im*b.snd.im := by
  simp [WithLp.prod_inner_apply]
  <;> ring

theorem originalHilbert_three_coordinates (q : HilbertSU2) :
    q = q.fst • SU2HilbertTrace.diagonal 1 + q.snd.re • root 1 + q.snd.im • root Complex.I := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [SU2HilbertTrace.diagonal,root,Complex.real_smul]
  · apply Complex.ext <;> simp [SU2HilbertTrace.diagonal,root,Complex.real_smul]

/-- In the literal ORIGINAL three-dimensional trace metric and bracket
normalization, every skew map is an actual inner derivation. The witness is
constructed from its three fixed coordinate columns, not assumed. -/
theorem originalHilbert_skew_is_inner
    (L : HilbertSU2 →ₗ[ℝ] HilbertSU2)
    (hL : ∀ a b : HilbertSU2, inner ℝ (L a) b + inner ℝ a (L b) = 0) :
    ∃ w : HilbertSU2, ∀ q : HilbertSU2, L q = bracketCoordinates w q := by
  let A := L (SU2HilbertTrace.diagonal 1)
  let B := L (root 1)
  let C := L (root Complex.I)
  have h00 : A.fst = 0 := by
    have h := hL (SU2HilbertTrace.diagonal 1) (SU2HilbertTrace.diagonal 1)
    simp [originalHilbert_inner_coordinates,SU2HilbertTrace.diagonal] at h
    simp only [A,SU2HilbertTrace.diagonal,root]
    linarith
  have h01 : B.fst = -A.snd.re := by
    have h := hL (SU2HilbertTrace.diagonal 1) (root 1)
    simp [originalHilbert_inner_coordinates,SU2HilbertTrace.diagonal,root] at h
    simp only [A,B,SU2HilbertTrace.diagonal,root]
    linarith
  have h02 : C.fst = -A.snd.im := by
    have h := hL (SU2HilbertTrace.diagonal 1) (root Complex.I)
    simp [originalHilbert_inner_coordinates,SU2HilbertTrace.diagonal,root] at h
    simp only [A,C,SU2HilbertTrace.diagonal,root]
    linarith
  have h11 : B.snd.re = 0 := by
    have h := hL (root 1) (root 1)
    simp [originalHilbert_inner_coordinates,root] at h
    simp only [B,SU2HilbertTrace.diagonal,root]
    linarith
  have h12 : C.snd.re = -B.snd.im := by
    have h := hL (root 1) (root Complex.I)
    simp [originalHilbert_inner_coordinates,root] at h
    simp only [B,C,SU2HilbertTrace.diagonal,root]
    linarith
  have h22 : C.snd.im = 0 := by
    have h := hL (root Complex.I) (root Complex.I)
    simp [originalHilbert_inner_coordinates,root] at h
    simp only [C,SU2HilbertTrace.diagonal,root]
    linarith
  let w : HilbertSU2 := WithLp.toLp 2
    (B.snd.im/2, Complex.mk (-A.snd.im/2) (A.snd.re/2))
  refine ⟨w,?_⟩
  intro q
  have he : L q = q.fst • A + q.snd.re • B + q.snd.im • C := by
    conv_lhs => rw [originalHilbert_three_coordinates q]
    simp only [map_add,map_smul]
    rfl
  rw [he]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [bracketCoordinates,w,Complex.mul_re,Complex.mul_im,Complex.real_smul,
      h00,h01,h02,h11,h12,h22]
    <;> ring
  · apply Complex.ext
    all_goals
      simp [bracketCoordinates,w,Complex.mul_re,Complex.mul_im,Complex.real_smul,
        h00,h01,h02,h11,h12,h22]
      <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalHilbert_inner_coordinates
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalHilbert_three_coordinates
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalHilbert_skew_is_inner
