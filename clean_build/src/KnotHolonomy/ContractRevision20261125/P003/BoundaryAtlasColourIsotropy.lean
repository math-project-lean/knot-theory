import KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointModel

/-! Literal readback of the original orbifold isotropy in the original
three-dimensional Hilbert colour model. No alternate deck character is chosen. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryAtlasColourIsotropy
open KnotHolonomy.FullContracts20261013
open ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace CompatibleCover
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open BoundaryAdjointModel

 theorem modelEnd_apply (T : AdjointModel) (v : SU2Model) (i : Fin 2) :
    AdjointFiber.toEnd SU2Model T v i = ∑ j : Fin 2, modelMatrix T i j * v j := by
  have h := congrArg (fun w : Fin 2 → ℂ => w i)
    (LinearMap.toMatrix_mulVec_repr standardBasis standardBasis
      (AdjointFiber.toEnd SU2Model T).toLinearMap v)
  simpa [LinearMap.toMatrix_apply, standardBasis, EuclideanSpace.basisFun_repr,
    modelMatrix, Matrix.mulVec, dotProduct] using h.symm

theorem deckCircle_neg (n : ℕ) (k : ℤ) : deckCircle n (-k) = (deckCircle n k)⁻¹ := by
  simp [deckCircle, mul_neg, neg_div, Circle.exp_neg]

theorem deckGauge_inv (ell : ℕ) (c : Circle) : deckGauge ell c⁻¹ = (deckGauge ell c)⁻¹ := by
  simp [deckGauge]

theorem deckGauge_deckCircle_neg (n ell : ℕ) (k : ℤ) :
    deckGauge ell (deckCircle n (-k)) = (deckGauge ell (deckCircle n k))⁻¹ := by
  rw [deckCircle_neg, deckGauge_inv]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}

theorem modelMatrix_isotropy (C : OrbifoldChart E n omega) (k : ℤ) (T : AdjointModel) :
    modelMatrix (C.isotropy k T) =
      (deckGauge C.ell (deckCircle n k) : Matrix2) * modelMatrix T *
        ((deckGauge C.ell (deckCircle n k))⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) := by
  ext i j
  have h := congrArg (fun v : SU2Model => v i)
    (C.isotropy_actual k T (EuclideanSpace.basisFun (Fin 2) ℂ j))
  change modelMatrix (C.isotropy k T) i j = _ at h
  simp only [deckUnitaryAction, WithLp.ofLp_toLp, modelEnd_apply,
    deckGauge_deckCircle_neg] at h
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
      Fin.sum_univ_two, Matrix.mul_apply] at h ⊢ <;>
    linear_combination h

theorem hilbert_isotropy (C : OrbifoldChart E n omega) (k : ℤ) (T : AdjointModel) :
    modelIdentification.val (C.isotropy k T) =
      gaugeLinear (deckGauge C.ell (deckCircle n k)) (modelIdentification.val T) := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (modelIdentification.val (C.isotropy k T)) =
    toMatrix (gaugeLinear (deckGauge C.ell (deckCircle n k)) (modelIdentification.val T))
  rw [modelIdentification.property, toMatrix_gaugeLinear, modelIdentification.property]
  exact modelMatrix_isotropy E C k T

#print axioms hilbert_isotropy

end KnotHolonomy.ContractRevision20261125.P003.BoundaryAtlasColourIsotropy
