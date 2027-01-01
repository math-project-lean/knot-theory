import KnotHolonomy.ContractRevision20261029.ActualWeakEndASDRows

set_option maxHeartbeats 8000000

/-! The SAME actual E21 curvature and canonical weak first jet on the
original product end.  The electric curvature is the negative signed
spatial curvature of the literal spatial perturbation.  The linear term
is explicitly the antisymmetric SAME first weak tensor; no identification
with a boundary derivative, kernel projection, or decay is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndSpatialCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndElectricForm NativeProductEndSmoothOneForm NativeProductEndTangentBasis
open NativeProductEndAdjointFrame NativeProductEndHilbertConnection NativeEndHilbertAlongMap
open NativeReferenceFlatEnds NativeWeakCurvatureConstruction NativeCovariantCalculus
open NativeEndTranslation PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261029.ActualWeakEndASDRows

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The literal original spatial antisymmetrization of the SAME canonical
weak first tensor, in the actual boundary Hilbert fiber. -/
def actualWeakEndSpatialFirstJet
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (side : Bool) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X Y : TangentSpace (𝓡 3) x) : SU2HilbertTrace.HilbertSU2 :=
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint S.completion side t x
  let L := nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp
  nativeProductEndHilbertFrame S.bundle side (x.val,t) hp
    (canonicalDerivative S hS u.val q ![L X,L Y] -
      canonicalDerivative S hS u.val q ![L Y,L X])

/-- One common physical full-measure set supplies the exact original
spatial polynomial, with the literal SAME alpha in both bracket slots. -/
theorem actualWeakEnd_spatial_polynomial
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ (side : Bool) (t : Completion.PositiveTime)
      (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)),
      1 < t.val → q = nativeProductEndSlicePoint S.completion side t x →
      ∀ X Y : TangentSpace (𝓡 3) x,
      let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
      let alpha := nativeProductEndSpatialOneForm S.completion S.bundle
        (canonicalBackground S hS u.val) side t
      let L := nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp
      nativeProductEndHilbertFrame S.bundle side (x.val,t) hp
          (actualRegularCurvature S hS u (nativeProductEndSlicePoint S.completion side t x)
            ![L X,L Y]) =
        actualWeakEndSpatialFirstJet S hS u side t x X Y +
          SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (alpha x X)) (alpha x Y) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let a := canonicalBackground S hS u.val
  let da := canonicalDerivative S hS u.val
  let Fref := referenceCurvature S u
  let F := actualRegularCurvature S hS u
  filter_upwards [actualRegularCurvature_ae S hS u] with q heq side t x ht hq X Y
  subst q
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint S.completion side t x
  let L := nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp
  have href : Fref q = 0 :=
    originalReferenceCurvature_flatEnd S.bundle S.boundary S.reference hS.ends Fref
      (referenceCurvature_represents S u) side (hAbelian side).1
      q ⟨(x.val,t),rfl⟩
      (by simpa only [q,nativeProductEndSlicePoint,nativeProductEndPoint,
        ASDGeometry.endPoint,actualAttachedTime_openEnd_all] using ht)
  change actualWeakCurvature S.bundle a da Fref q = F q at heq
  have hpoly : F q ![L X,L Y] = da q ![L X,L Y] - da q ![L Y,L X] +
      actualCommutator (S.bundle.Fiber q) (a q (fun _ => L X)) (a q (fun _ => L Y)) := by
    have htuple := NativeCurvatureCoefficientPolynomial.actualWeakCurvature_tuple
      S.bundle a da Fref q ![L X,L Y]
    have hswap : (![L X,L Y] : Fin 2 → TangentSpace (𝓡 4) q) ∘ Equiv.swap 0 1 =
        ![L Y,L X] := by
      funext i
      fin_cases i <;> simp
    rw [hswap,href] at htuple
    change actualWeakCurvature S.bundle a da Fref q ![L X,L Y] =
      0 + (da q ![L X,L Y] - da q ![L Y,L X]) +
        actualCommutator (S.bundle.Fiber q)
          (a q (fun _ => L X)) (a q (fun _ => L Y)) at htuple
    have hvalue := congrArg
      (fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber S.bundle q => W ![L X,L Y]) heq.symm
    exact hvalue.trans (by simpa only [zero_add] using htuple)
  let H := nativeProductEndHilbertFrame S.bundle side (x.val,t) hp
  have hX : nativeProductEndSpatialOneForm S.completion S.bundle a side t x X =
      H (a q (fun _ => L X)) := by
    change H (oneFormLinear a q (L X)) = H (a q (fun _ => L X))
    exact congrArg H (oneFormLinear_apply a q (L X))
  have hY : nativeProductEndSpatialOneForm S.completion S.bundle a side t x Y =
      H (a q (fun _ => L Y)) := by
    change H (oneFormLinear a q (L Y)) = H (a q (fun _ => L Y))
    exact congrArg H (oneFormLinear_apply a q (L Y))
  have hc := nativeProductEndHilbertFrame_commutator S.bundle side (x.val,t) hp
    (a q (fun _ => L X)) (a q (fun _ => L Y))
  dsimp only
  change H (F q ![L X,L Y]) = H (da q ![L X,L Y] - da q ![L Y,L X]) +
    SU2HilbertTrace.adjoint
      (SU2HilbertTrace.toActual (nativeProductEndSpatialOneForm S.completion S.bundle a side t x X))
      (nativeProductEndSpatialOneForm S.completion S.bundle a side t x Y)
  exact (congrArg H hpoly).trans ((H.map_add _ _).trans
    (congrArg (fun v => H (da q ![L X,L Y] - da q ![L Y,L X]) + v)
      (hc.trans (congrArg₂ (fun U V : SU2HilbertTrace.HilbertSU2 =>
        SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual U) V) hX.symm hY.symm))))

/-- The SAME electric field satisfies the actual spatial polynomial and
ASD row simultaneously, with the original orientation sign retained. -/
theorem actualWeakEnd_electric_spatial_polynomial
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, ∀ (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
      (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)),
      1 < t.val → q = nativeProductEndSlicePoint S.completion side t x → ∀ i : Fin 3,
      let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
      let alpha := nativeProductEndSpatialOneForm S.completion S.bundle
        (canonicalBackground S hS u.val) side t
      let e := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x
      let sigma := actualProductEndOrientationSign S.completion nu z0 side (x.val,t) hp
      nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side t x (e i) +
        sigma • (actualWeakEndSpatialFirstJet S hS u side t x
          (e (coneHodgeFirst i)) (e (coneHodgeSecond i)) +
          SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (alpha x (e (coneHodgeFirst i))))
            (alpha x (e (coneHodgeSecond i)))) = 0 := by
  filter_upwards [actualWeakEnd_electric_asd S hS hAbelian u,
    actualWeakEnd_spatial_polynomial S hS hAbelian u]
    with q hASD hpoly z0 side t x ht hq i
  have h := hASD z0 side (x.val,t)
    ((nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property) ht hq i
  have hp := hpoly side t x ht hq
    (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x (coneHodgeFirst i))
    (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x (coneHodgeSecond i))
  dsimp only at h hp ⊢
  rw [← hp]
  exact h

#print axioms actualWeakEnd_spatial_polynomial
#print axioms actualWeakEnd_electric_spatial_polynomial
end KnotHolonomy.ContractRevision20261029.ActualWeakEndSpatialCurvature
end
