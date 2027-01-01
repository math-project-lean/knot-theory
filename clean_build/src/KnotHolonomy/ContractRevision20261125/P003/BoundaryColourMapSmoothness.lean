import KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionReadback

/-!
The actual end/atlas colour comparison is smooth as a continuous linear map
on the punctured physical overlap. Constant orthogonal colour correction,
including the actual Weyl correction, conjugates the same connection.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryColourMapSmoothness
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open ASDSectors ASDAdjoint BoundaryConnectionRestriction BoundaryEndColour
open BoundaryEndAdjointGerm BoundaryScalarConnectionReadback

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable {n : ℕ} {omega : ℝ}

def boundaryColourMap (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x : Model 3) : HilbertSU2 →L[ℝ] HilbertSU2 :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ HilbertSU2 HilbertSU2 (colourCoordinate i)
    (boundaryColourLift S a side t L P (fun _ => colourBasis i) x)

theorem boundaryColourMap_eq (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (x : Model 3) (hx : L x ∈ OffAxisSource (G := S.completion) n (S.atlas.charts a).chart)
    (hp : coverPoint n (S.atlas.charts a).chart ⟨L x,hx⟩ = endSlice S.completion side t (P x)) :
    boundaryColourMap S a side t L P x =
      (actualSColourChange S a ⟨L x,hx⟩ side t (P x) hp).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext v
  simp only [boundaryColourMap, sum_apply, boundaryColourLift_eq S a side t L P _ x hx hp]
  change (∑ i, colourCoordinate i v • actualSColourChange S a ⟨L x,hx⟩ side t (P x) hp
    (colourBasis i)) = actualSColourChange S a ⟨L x,hx⟩ side t (P x) hp v
  calc
    _ = actualSColourChange S a ⟨L x,hx⟩ side t (P x) hp
        (∑ i, colourCoordinate i v • colourBasis i) := by simp only [map_sum, map_smul]
    _ = _ := by rw [colourCoordinate_sum]

theorem boundaryColourMap_contDiffOn (S : ASDSetup.Raw.{u} d n omega)
    (a : Completion.Surface d) (side : Bool) (t : Completion.PositiveTime)
    (L : Model 3 → Model 4)
    (P : Model 3 → Complement (ASDGeometry.endKnot (K := K) side))
    (U : Set (Model 3)) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hP : ContMDiffOn 𝓘(ℝ,Model 3) (𝓡 3) ∞ P U)
    (hLU : MapsTo L U (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart))
    (hsquare : ∀ y ∈ U, ASDGeometry.uniformizingMap S.completion n (S.atlas.charts a).chart
      (L y) = ASDGeometry.openEndMap (d := d) side (endPosition side t (P y))) :
    ContDiffOn ℝ ∞ (boundaryColourMap S a side t L P) U := by
  apply ContDiffOn.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ HilbertSU2 HilbertSU2 (colourCoordinate i)).contDiff.comp_contDiffOn
    (boundaryColourLift_contDiffOn S a side t L P U hU hL hP hLU hsquare
      (fun _ => colourBasis i) contMDiff_const)

/-- Exact conjugation on the original colour operator space. -/
def operatorConjugation (e : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) :
    (HilbertSU2 →L[ℝ] HilbertSU2) →L[ℝ] (HilbertSU2 →L[ℝ] HilbertSU2) :=
  (ContinuousLinearMap.compL ℝ HilbertSU2 HilbertSU2 HilbertSU2
    e.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ HilbertSU2 HilbertSU2 HilbertSU2).flip
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem operatorConjugation_apply (e : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (B : HilbertSU2 →L[ℝ] HilbertSU2) (w : HilbertSU2) :
    operatorConjugation e B w = e (B (e.symm w)) := rfl

def coefficientConjugation (e : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2) :
    (Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) →L[ℝ]
      (Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) :=
  ((ContinuousLinearEquiv.refl ℝ (Model 3)).arrowCongr
    (e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv)).toContinuousLinearMap

theorem coefficientConjugation_apply (e : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (B : Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) (v : Model 3) (w : HilbertSU2) :
    coefficientConjugation e B v w = e (B v (e.symm w)) := rfl

theorem coefficientConjugation_smooth (e : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (B : Model 3 → Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2)
    (U : Set (Model 3)) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun x => coefficientConjugation e (B x)) U := by
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2)
    (F := Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) (n := ∞) (coefficientConjugation e)
  exact hc.comp_contDiffOn hB

/-- A constant colour isometry changes the actual coefficient by literal
operator conjugation and preserves the entire first-order scalar operator. -/
theorem constantColour_connection (e : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2)
    (B : Model 3 → Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2)
    (f : Model 3 → HilbertSU2) (x v : Model 3) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => e (f y)) x v +
      coefficientConjugation e (B x) v (e (f x)) =
      e (fderiv ℝ f x v + B x v (f x)) := by
  have hd := (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hv : fderiv ℝ (fun y => e (f y)) x v = e (fderiv ℝ f x v) :=
    congrArg (fun D : Model 3 →L[ℝ] HilbertSU2 => D v) hd
  rw [hv, coefficientConjugation_apply, LinearIsometryEquiv.symm_apply_apply, map_add]

#print axioms boundaryColourMap_contDiffOn
#print axioms boundaryColourMap_eq
#print axioms constantColour_connection

end KnotHolonomy.ContractRevision20261125.P003.BoundaryColourMapSmoothness
