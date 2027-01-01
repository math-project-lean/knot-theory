import KnotHolonomy.ContractRevision20261031.ActualBoundaryModelContinuousReadouts
import KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalUntwistedCurl

/-!
The actual local untwisted one-form now has continuous AE representatives
with the SAME full compact-test weak-curl equations. The phase/patch are
chosen before eta. Channel 0 is the original diagonal generator, channels
1/2 are the real and imaginary parts of the original root after the exact
phase rotation. Only these representatives may subsequently be restricted
to rectangles; the rough L2 values are never assigned curve values.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryContinuousUntwistedCurl
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance ActualBoundaryModelWeakCurl ActualClosedScalarModelWeak
open ActualAbelianRootReadouts ActualBoundaryLocalUntwistedCurl FixedWeakAbelianCurlUntwist
open ActualBoundaryModelContinuousReadouts NativeLocalConeCoordinateReadout

private theorem local_ae_ordinary_curl_transfer
    (V : Set (Model 3)) (hV : IsOpen V) (a b : Fin 3 → Model 3 → ℝ)
    (hae : ∀ i, a i =ᵐ[volume.restrict V] b i)
    (i j : Fin 3) (phi : Model 3 → ℝ) (hsub : tsupport phi ⊆ V)
    (hw : Integrable (ordinaryCurlTest a i j phi) ∧
      (∫ x : Model 3, ordinaryCurlTest a i j phi x) = 0) :
    Integrable (ordinaryCurlTest b i j phi) ∧
      (∫ x : Model 3, ordinaryCurlTest b i j phi x) = 0 := by
  have hi := ae_imp_of_ae_restrict (hae i)
  have hj := ae_imp_of_ae_restrict (hae j)
  have he : ordinaryCurlTest a i j phi =ᵐ[volume] ordinaryCurlTest b i j phi := by
    filter_upwards [hi,hj] with x hxi hxj
    by_cases hx : x ∈ tsupport phi
    · simp only [ordinaryCurlTest,hxi (hsub hx),hxj (hsub hx)]
    · simp only [ordinaryCurlTest,fderiv_of_notMem_tsupport (𝕜 := ℝ) hx,
        ContinuousLinearMap.zero_apply,zero_mul,sub_self]
  exact ⟨hw.1.congr he,(integral_congr_ae he).symm.trans hw.2⟩

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

def actualBoundaryUntwistedReadout (psi : Model 3 → ℝ)
    (eta : actualBoundaryOneFormKernel S hS z0 side) : Fin 3 → Fin 3 → Model 3 → ℝ :=
  ![fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i
      (WithLp.toLp 2 ((1 : ℝ),(0 : ℂ))),
    actualBoundaryUntwistedRootReal S hS z0 side psi eta,
    actualBoundaryUntwistedRootImag S hS z0 side psi eta]

theorem exists_actualBoundaryContinuousUntwistedCurl
    (hAb : AbelianBoundary S) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ V : Set (Model 3), IsOpen V ∧
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p ∈ V ∧
      V ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      ∃ psi : Model 3 → ℝ, ContDiffOn ℝ ∞ psi V ∧
        psi (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p) = 0 ∧
        (∀ x ∈ V, ∀ d : Fin 3,
          fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
            ActualAbelianRootReadouts.scalarModelConnectionCoefficient
              (ASDGeometry.endKnot (K := K) side) z0
              (S.boundary side).val (S.boundary side).property.1 d x) ∧
        ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
          ∃ b : Fin 3 → Fin 3 → Model 3 → ℝ,
            (∀ c i, ContinuousOn (b c i) V) ∧
            (∀ c i, actualBoundaryUntwistedReadout S hS z0 side psi eta c i
              =ᵐ[volume.restrict V] b c i) ∧
            ∀ (c k : Fin 3) (phi : Model 3 → ℝ), ContDiff ℝ ∞ phi →
              HasCompactSupport phi → tsupport phi ⊆ V →
              Integrable (ordinaryCurlTest (b c) (coneHodgeFirst k) (coneHodgeSecond k) phi) ∧
                (∫ x : Model 3, ordinaryCurlTest (b c)
                  (coneHodgeFirst k) (coneHodgeSecond k) phi x) = 0 := by
  obtain ⟨Vp,hVp,hpVp,hVpU,psi,hpsi,hpsi0,hgrad,hweak⟩ :=
    exists_actualBoundaryLocalUntwistedCurl S hS z0 side hAb p
  obtain ⟨Vc,hVc,hpVc,hVcU,hcontinuous⟩ :=
    exists_actualBoundaryModelOneForm_continuous S hS z0 side p
  let V := Vp ∩ Vc
  have hV : IsOpen V := hVp.inter hVc
  refine ⟨V,hV,⟨hpVp,hpVc⟩,inter_subset_left.trans hVpU,psi,
    hpsi.mono inter_subset_left,hpsi0,(fun x hx d => hgrad x hx.1 d),?_⟩
  intro eta
  obtain ⟨a,hac,haa⟩ := hcontinuous eta
  let b : Fin 3 → Fin 3 → Model 3 → ℝ :=
    ![fun i => a i (WithLp.toLp 2 ((1 : ℝ),(0 : ℂ))),
      rotatedRootReal psi (fun i => a i rootReal) (fun i => a i rootImag),
      rotatedRootImag psi (fun i => a i rootReal) (fun i => a i rootImag)]
  have ha (i : Fin 3) (X : HilbertSU2) : ContinuousOn (a i X) V :=
    (hac i X).mono inter_subset_right
  have hae (i : Fin 3) (X : HilbertSU2) :
      actualBoundaryModelOneFormReadout S hS z0 side eta i X =ᵐ[volume.restrict V] a i X :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (haa i X)
  have hphase : ContinuousOn (fun x => 2*psi x) V :=
    continuousOn_const.mul (hpsi.continuousOn.mono inter_subset_left)
  have hb (c i : Fin 3) : ContinuousOn (b c i) V := by
    fin_cases c
    · exact ha i _
    · exact ((Real.continuous_cos.comp_continuousOn hphase).mul (ha i rootReal)).sub ((Real.continuous_sin.comp_continuousOn hphase).mul (ha i rootImag))
    · exact ((Real.continuous_sin.comp_continuousOn hphase).mul (ha i rootReal)).add ((Real.continuous_cos.comp_continuousOn hphase).mul (ha i rootImag))
  have hba (c i : Fin 3) : actualBoundaryUntwistedReadout S hS z0 side psi eta c i
      =ᵐ[volume.restrict V] b c i := by
    fin_cases c
    · exact hae i _
    · filter_upwards [hae i rootReal,hae i rootImag] with x hxR hxI
      change Real.cos (2*psi x)*actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal x -
          Real.sin (2*psi x)*actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag x =
        Real.cos (2*psi x)*a i rootReal x - Real.sin (2*psi x)*a i rootImag x
      rw [hxR,hxI]
    · filter_upwards [hae i rootReal,hae i rootImag] with x hxR hxI
      change Real.sin (2*psi x)*actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal x +
          Real.cos (2*psi x)*actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag x =
        Real.sin (2*psi x)*a i rootReal x + Real.cos (2*psi x)*a i rootImag x
      rw [hxR,hxI]
  refine ⟨b,hb,hba,?_⟩
  intro c k phi hphi hc hsub
  have hraw : Integrable (ordinaryCurlTest
      (actualBoundaryUntwistedReadout S hS z0 side psi eta c)
        (coneHodgeFirst k) (coneHodgeSecond k) phi) ∧
      (∫ x : Model 3, ordinaryCurlTest
        (actualBoundaryUntwistedReadout S hS z0 side psi eta c)
          (coneHodgeFirst k) (coneHodgeSecond k) phi x) = 0 := by
    fin_cases c
    · exact actualBoundaryOneFormKernel_model3_diagonal_weak_curl S hS z0 side hAb eta k
        phi hphi hc (hsub.trans (inter_subset_left.trans hVpU))
    · exact (hweak eta k phi hphi hc (hsub.trans inter_subset_left)).1
    · exact (hweak eta k phi hphi hc (hsub.trans inter_subset_left)).2
  exact local_ae_ordinary_curl_transfer V hV _ (b c) (hba c)
    (coneHodgeFirst k) (coneHodgeSecond k) phi hsub hraw

#print axioms local_ae_ordinary_curl_transfer
#print axioms exists_actualBoundaryContinuousUntwistedCurl
end KnotHolonomy.ContractRevision20261031.ActualBoundaryContinuousUntwistedCurl
end
