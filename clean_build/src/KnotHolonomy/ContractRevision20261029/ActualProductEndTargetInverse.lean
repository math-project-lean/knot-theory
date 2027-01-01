import KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
import KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice

/-! The literal inverse of the ORIGINAL scalar/selfdual product-end readout.
The inverse is built in the same physical cotangent-adjoint fiber, using the
actual product tangent basis and the actual orientation sign. Its electric
coefficient is one half of the original boundary coefficient; this is the
factor forced by the original ordered tensor norm. No replacement operator,
orientation convention, regularity assumption or Fredholm input is used.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndTargetInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice

section Basis
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Literal reconstruction in the six ORIGINAL ordered pairs. -/
def actualBasisTwoForm (b : Module.Basis (Fin 4) ℝ V) (c : Fin 6 → W) :
    V [⋀^Fin 2]→L[ℝ] W :=
  ∑ k : Fin 6, (realCovectorWedge
    ((b.coord (ASDGeometry.pairFirst k)).toContinuousLinearMap)
    ((b.coord (ASDGeometry.pairSecond k)).toContinuousLinearMap)).smulRight (c k)

theorem actualBasisTwoForm_coeff (b : Module.Basis (Fin 4) ℝ V)
    (c : Fin 6 → W) (k : Fin 6) :
    actualTwoFormFrameCoefficient (actualBasisTwoForm b c) b k = c k := by
  fin_cases k <;>
    simp [actualBasisTwoForm,actualTwoFormFrameCoefficient,Fin.sum_univ_succ,
      ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smulRight_apply,
      realCovectorWedge_apply,ASDGeometry.pairFirst,ASDGeometry.pairSecond,
      Module.Basis.coord_apply,Module.Basis.repr_self_apply]
end Basis

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
  (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
  (E : FramedSU2Bundle.{u} d G) (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.MetricConditions G nu D) (ht : 1 < p.2.val)

/-- Actual inverse electric coefficients, including the original orientation. -/
def actualProductEndSelfDualPairValues (w : RealForm) :
    Fin 6 → Fiber E (ASDGeometry.endPoint G side p hp) :=
  let H := nativeProductEndHilbertFrame E side p hp
  let s := actualProductEndOrientationSign G nu z₀ side p hp
  let a := fun i : Fin 3 => (1 / 2 : ℝ) • H.symm (w i.succ)
  ![a 0,a 1,a 2,s • a 0,s • a 1,s • a 2]

/-- This is an actual alternating two-form at the original physical point. -/
def actualProductEndSelfDualFromElectric (w : RealForm) :
    TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact actualBasisTwoForm (actualProductEndTangentBasis G nu z₀ side p hp D hD ht)
    (actualProductEndSelfDualPairValues G nu z₀ side p hp E w)

theorem actualProductEndSelfDualFromElectric_coeff (w : RealForm) (k : Fin 6) :
    actualTwoFormFrameCoefficient
      (actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w)
      (actualProductEndFrame G nu z₀ side p hp) k =
        actualProductEndSelfDualPairValues G nu z₀ side p hp E w k := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  have hb : (actualProductEndTangentBasis G nu z₀ side p hp D hD ht :
      Fin 4 → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) =
        actualProductEndFrame G nu z₀ side p hp :=
    funext (actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht)
  rw [← hb]
  exact actualBasisTwoForm_coeff _ _ k

theorem actualProductEndSelfDualFromElectric_selfDual (w : RealForm) :
    ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp)
      (actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w) =
        actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  have hb : (actualProductEndTangentBasis G nu z₀ side p hp D hD ht :
      Fin 4 → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) =
        actualProductEndFrame G nu z₀ side p hp :=
    funext (actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht)
  have hs : actualProductEndOrientationSign G nu z₀ side p hp *
      actualProductEndOrientationSign G nu z₀ side p hp = 1 := by
    unfold actualProductEndOrientationSign nativeScalarOrientationSign
    split <;> norm_num
  apply actualTwoForm_eq_of_basis_pairs
    (actualProductEndTangentBasis G nu z₀ side p hp D hD ht)
  intro k
  rw [hb]
  rw [congrFun (actualHodgeAt_productEndFrame G nu z₀ side p hp D hD ht _) k]
  rw [actualProductEndSelfDualFromElectric_coeff,actualProductEndSelfDualFromElectric_coeff]
  fin_cases k <;>
    simp [actualProductEndSelfDualPairValues,ASDGeometry.complementaryPair,
      smul_smul,← mul_assoc,hs]

theorem actualProductEndSelfDualFromElectric_electric (w : RealForm) (i : Fin 3) :
    actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w
      ![actualProductEndFrame G nu z₀ side p hp 0,
        actualProductEndFrame G nu z₀ side p hp i.succ] =
      (1 / 2 : ℝ) • (nativeProductEndHilbertFrame E side p hp).symm (w i.succ) := by
  fin_cases i
  · exact actualProductEndSelfDualFromElectric_coeff G nu z₀ side p hp E D hD ht w 0
  · exact actualProductEndSelfDualFromElectric_coeff G nu z₀ side p hp E D hD ht w 1
  · exact actualProductEndSelfDualFromElectric_coeff G nu z₀ side p hp E D hD ht w 2

/-- The inverse reads back the SAME four original boundary coefficients. -/
theorem actualProductEndTargetCoordinates_inverse (w : RealForm) :
    actualProductEndTargetCoordinates G nu z₀ side p hp E
      ((nativeProductEndHilbertFrame E side p hp).symm (w 0))
      (actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w) = w := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [actualProductEndTargetCoordinates,PiLp.toLp_apply,Fin.cases_zero,
      LinearIsometryEquiv.apply_symm_apply]
  · simp only [actualProductEndTargetCoordinates,PiLp.toLp_apply,Fin.cases_succ,
      actualProductEndSelfDualFromElectric_electric,smul_smul]
    norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num,one_smul,
      LinearIsometryEquiv.apply_symm_apply]

include D hD ht in
/-- Surjectivity is supplied in the actual scalar and selfdual fibers,
not postulated as part of a maximal-domain or Fredholm condition. -/
theorem actualProductEndTargetCoordinates_surjective (w : RealForm) :
    ∃ (r0 : Fiber E (ASDGeometry.endPoint G side p hp))
      (F : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ]
        Fiber E (ASDGeometry.endPoint G side p hp)),
      ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp) F = F ∧
      actualProductEndTargetCoordinates G nu z₀ side p hp E r0 F = w :=
  ⟨(nativeProductEndHilbertFrame E side p hp).symm (w 0),
    actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w,
    actualProductEndSelfDualFromElectric_selfDual G nu z₀ side p hp E D hD ht w,
    actualProductEndTargetCoordinates_inverse G nu z₀ side p hp E D hD ht w⟩

/-- The same inverse preserves the ORIGINAL scalar-plus-ordered-tensor norm. -/
theorem actualProductEndTargetInverse_norm_sq (w : RealForm) :
    ‖(nativeProductEndHilbertFrame E side p hp).symm (w 0)‖^2 +
      ∑ i : Fin 4, ∑ j : Fin 4,
        ‖actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w
          ![actualProductEndFrame G nu z₀ side p hp i,
            actualProductEndFrame G nu z₀ side p hp j]‖^2 = ‖w‖^2 := by
  have h := actualProductEndTargetCoordinates_norm_sq G nu z₀ side p hp D hD ht E
    ((nativeProductEndHilbertFrame E side p hp).symm (w 0))
    (actualProductEndSelfDualFromElectric G nu z₀ side p hp E D hD ht w)
    (actualProductEndSelfDualFromElectric_selfDual G nu z₀ side p hp E D hD ht w)
  rw [actualProductEndTargetCoordinates_inverse] at h
  exact h.symm

include hD ht in
/-- The actual readout determines both the scalar and the entire same
selfdual two-form. Thus the constructed inverse is unique in the physical
target fiber. -/
theorem actualProductEndTargetCoordinates_injective
    (r0 s0 : Fiber E (ASDGeometry.endPoint G side p hp))
    (F H : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) [⋀^Fin 2]→L[ℝ]
      Fiber E (ASDGeometry.endPoint G side p hp))
    (hF : ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp) F = F)
    (hH : ASDGeometry.hodgeAt G D.metric (ASDGeometry.endPoint G side p hp) H = H)
    (he : actualProductEndTargetCoordinates G nu z₀ side p hp E r0 F =
      actualProductEndTargetCoordinates G nu z₀ side p hp E s0 H) :
    r0 = s0 ∧ F = H := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let e := actualProductEndFrame G nu z₀ side p hp
  let sigma := actualProductEndOrientationSign G nu z₀ side p hp
  have h0 := congrArg (fun w : RealForm => w 0) he
  change nativeProductEndHilbertFrame E side p hp r0 =
    nativeProductEndHilbertFrame E side p hp s0 at h0
  refine ⟨(nativeProductEndHilbertFrame E side p hp).injective h0,?_⟩
  have hE (i : Fin 3) : F ![e 0,e i.succ] = H ![e 0,e i.succ] := by
    have hi := congrArg (fun w : RealForm => w i.succ) he
    change nativeProductEndHilbertFrame E side p hp ((2 : ℝ) • F ![e 0,e i.succ]) =
      nativeProductEndHilbertFrame E side p hp ((2 : ℝ) • H ![e 0,e i.succ]) at hi
    have hc := congrArg (fun w : Fiber E (ASDGeometry.endPoint G side p hp) =>
      (1 / 2 : ℝ) • w) ((nativeProductEndHilbertFrame E side p hp).injective hi)
    simpa only [smul_smul,show (1 / 2 : ℝ) * 2 = 1 by norm_num,one_smul] using hc
  have hFC (k : Fin 6) : actualTwoFormFrameCoefficient F e k =
      sigma • actualTwoFormFrameCoefficient F e (ASDGeometry.complementaryPair k) := by
    have hh := congrFun (actualHodgeAt_productEndFrame G nu z₀ side p hp D hD ht F) k
    rw [hF] at hh
    exact hh
  have hHC (k : Fin 6) : actualTwoFormFrameCoefficient H e k =
      sigma • actualTwoFormFrameCoefficient H e (ASDGeometry.complementaryPair k) := by
    have hh := congrFun (actualHodgeAt_productEndFrame G nu z₀ side p hp D hD ht H) k
    rw [hH] at hh
    exact hh
  have hb : (actualProductEndTangentBasis G nu z₀ side p hp D hD ht :
      Fin 4 → TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) = e :=
    funext (actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht)
  apply actualTwoForm_eq_of_basis_pairs
    (actualProductEndTangentBasis G nu z₀ side p hp D hD ht)
  intro k
  rw [hb]
  fin_cases k
  · exact hE 0
  · exact hE 1
  · exact hE 2
  · change actualTwoFormFrameCoefficient F e 3 = actualTwoFormFrameCoefficient H e 3
    rw [hFC 3,hHC 3]
    exact congrArg (fun v => sigma • v) (hE 0)
  · change actualTwoFormFrameCoefficient F e 4 = actualTwoFormFrameCoefficient H e 4
    rw [hFC 4,hHC 4]
    exact congrArg (fun v => sigma • v) (hE 1)
  · change actualTwoFormFrameCoefficient F e 5 = actualTwoFormFrameCoefficient H e 5
    rw [hFC 5,hHC 5]
    exact congrArg (fun v => sigma • v) (hE 2)

#print axioms actualProductEndSelfDualFromElectric_selfDual
#print axioms actualProductEndTargetCoordinates_inverse
#print axioms actualProductEndTargetCoordinates_surjective
#print axioms actualProductEndTargetInverse_norm_sq
#print axioms actualProductEndTargetCoordinates_injective

end KnotHolonomy.ContractRevision20261029.ActualProductEndTargetInverse
end
