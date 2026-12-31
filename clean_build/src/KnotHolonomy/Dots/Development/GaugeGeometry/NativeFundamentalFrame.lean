import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalConnection
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePullback

/-!
# Actual faithful frame equations for the original native connection

A supplied smooth matrix frame has native derivative (dG+AG)v on every actual
column. The unchanged defining representation detects the full matrix equation.
For an actual SU2 frame, its inverse gauge trivializes the original canonical
form. Existence of such a frame is not an input to the connection construction
and is the separate radial-ODE problem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Actual smooth matrix fields give actual smooth faithful defining columns. -/
theorem fundamentalMatrixColumn_contMDiff (G : M → Matrix2)
    (hG : ContMDiff I 𝓘(ℝ, Matrix2) ∞ G) (v : FundamentalFiber) :
    ContMDiff I 𝓘(ℝ, FundamentalFiber) ∞ (fun p => G p *ᵥ v) :=
  (matrixFundamentalAction.flip v).contDiff.comp_contMDiff hG

/-- Native differentiation of a genuine matrix column is literally (dG+AG)v,
with actual manifold derivatives and explicit pointwise differentiability. -/
theorem nativeFundamentalConnection_matrixFrame_apply
    (A : TangentMatrixForm I (M := M)) (G : M → Matrix2)
    (p : M) (u : TangentSpace I p) (hG : MDifferentiableAt I 𝓘(ℝ, Matrix2) G p)
    (v : FundamentalFiber) :
    nativeFundamentalConnection I A (fun q => G q *ᵥ v) p u =
      (mvfderiv I G p u + A p u * G p) *ᵥ v := by
  have hd := clm_mvfderiv_comp I (matrixFundamentalAction.flip v) hG
  have he := congrArg (fun L : TangentSpace I p →L[ℝ] FundamentalFiber => L u) hd
  change mvfderiv I (fun q => G q *ᵥ v) p u = (mvfderiv I G p u) *ᵥ v at he
  rw [nativeFundamentalConnection_apply, he, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- The original faithful columns detect precisely the full matrix frame
PDE, without passing through the center-forgetting adjoint representation. -/
theorem nativeFundamentalConnection_matrixFrame_iff
    (A : TangentMatrixForm I (M := M)) (G : M → Matrix2)
    (p : M) (u : TangentSpace I p) (hG : MDifferentiableAt I 𝓘(ℝ, Matrix2) G p) :
    (∀ v : FundamentalFiber, nativeFundamentalConnection I A (fun q => G q *ᵥ v) p u = 0) ↔
      mvfderiv I G p u = -(A p u * G p) := by
  constructor
  · intro h
    have hz : mvfderiv I G p u + A p u * G p = 0 := by
      apply Matrix.mulVec_injective
      funext v
      simpa only [Matrix.zero_mulVec] using
        (nativeFundamentalConnection_matrixFrame_apply I A G p u hG v).symm.trans (h v)
    exact eq_neg_of_add_eq_zero_left hz
  · intro h v
    rw [nativeFundamentalConnection_matrixFrame_apply I A G p u hG v,
      h, neg_add_cancel, Matrix.zero_mulVec]

/-- Specialization to the exact existing full SU2 defining action. -/
theorem nativeFundamentalConnection_su2Frame_iff
    (A : TangentMatrixForm I (M := M)) (U : M → SU2)
    (p : M) (u : TangentSpace I p)
    (hU : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (U q : Matrix2)) p) :
    (∀ v : FundamentalFiber, nativeFundamentalConnection I A (fun q => fundamentalAction (U q) v) p u = 0) ↔
      mvfderiv I (fun q => (U q : Matrix2)) p u = -(A p u * (U p : Matrix2)) :=
  nativeFundamentalConnection_matrixFrame_iff I A (fun q => (U q : Matrix2)) p u hU

/-- A supplied actual SU2 solution of the full matrix frame equation gives
native parallel faithful columns. The theorem does not assume frame existence. -/
theorem nativeFundamentalConnection_su2Frame_parallel
    (A : TangentMatrixForm I (M := M)) (U : M → SU2)
    (hU : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (U q : Matrix2)))
    (hparallel : ∀ p u, mvfderiv I (fun q => (U q : Matrix2)) p u = -(A p u * (U p : Matrix2)))
    (v : FundamentalFiber) (p : M) (u : TangentSpace I p) :
    nativeFundamentalConnection I A (fun q => fundamentalAction (U q) v) p u = 0 :=
  (nativeFundamentalConnection_su2Frame_iff I A U p u (hU p)).mpr (hparallel p u) v

/-- The actual inverse SU2 frame gauge kills the original form when its
matrix frame PDE holds. This is an algebraic/differential consequence, not
an existence assumption or a global triviality theorem. -/
theorem manifoldGaugeTransform_inverse_of_parallelFrame [I.Boundaryless]
    (A : TangentMatrixForm I (M := M)) (U : M → SU2)
    (hU : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (U q : Matrix2)))
    (hparallel : ∀ p u, mvfderiv I (fun q => (U q : Matrix2)) p u = -(A p u * (U p : Matrix2))) :
    manifoldGaugeTransform I A (fun q => (U q)⁻¹) = 0 := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change manifoldGaugeTransform I A (fun q => (U q)⁻¹) p u = 0
  have hinv : (((U p)⁻¹ : SU2) : Matrix2) * (U p : Matrix2) = 1 := by
    change (((U p)⁻¹ * U p : SU2) : Matrix2) = 1
    simp
  rw [manifoldGaugeTransform_apply, su2Inverse_mvfderiv_apply I U u (hU p), hparallel p u]
  simp only [inv_inv, mul_neg, neg_mul, neg_neg, mul_assoc, hinv, mul_one, sub_self]

section Pullback
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ W H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The original defining connection pulls back along the actual map and
its actual tangent derivative, on genuinely differentiable sections. -/
theorem nativeFundamentalConnection_pullback_section
    (A : TangentMatrixForm J (M := N)) (f : M → N) (ψ : N → FundamentalFiber)
    (p : M) (u : TangentSpace I p) (hf : MDifferentiableAt I J f p)
    (hψ : MDifferentiableAt J 𝓘(ℝ, FundamentalFiber) ψ (f p)) :
    nativeFundamentalConnection I (manifoldPullback I J A f) (fun q => ψ (f q)) p u =
      nativeFundamentalConnection J A ψ (f p) (mfderiv I J f p u) := by
  rw [nativeFundamentalConnection_apply, nativeFundamentalConnection_apply]
  congr 1
  exact congrArg (fun L : TangentSpace I p →L[ℝ] FundamentalFiber => L u) (mvfderiv_comp p hψ hf)

end Pullback
end KnotHolonomy.Dots.Development.GaugeGeometry
