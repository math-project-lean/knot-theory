import KnotHolonomy.ContractRevision20261031.ActualClosedScalarEuclideanWeak

/-!
The genuine compact one-form psi dx^k X on the unchanged complement.
The original Hodge/wedge identity turns its covariant curl pairing into
the oriented coordinate weak curl, retaining the original positive cone
density. No differentiability or curve value of the tested L2 one-form
is used. SOURCE_ONLY until matching native and recursive-axiom receipts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.NativeCompactCoordinateCurlTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis ChernSimonsFunctional
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualClosedScalarEuclideanWeak

def nativeCoordinateCurlOneForm (K : Representative) (z0 : Circle)
    (k : Fin 3) (psi : ConeSmoothSection K ℝ) (X : HilbertSU2) :
    ConeSmoothOneForm K HilbertSU2 :=
  ⟨fun p => (psi p • nativeCoordinateCovector K z0 p k).smulRight X, by
    apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
    have hb : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) :=
      Bundle.contMDiff_proj (TangentSpace (𝓡 3))
    have hp := (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp psi.contMDiff
    exact ((hp.comp hb).mul (nativeCoordinateCovector_contMDiff K z0 k)).smul
      (contMDiff_const (c := X))⟩

theorem nativeCoordinateCurlOneForm_frame (K : Representative) (z0 : Circle)
    (k : Fin 3) (psi : ConeSmoothSection K ℝ) (X : HilbertSU2)
    (p : Complement K) (j : Fin 3) :
    nativeCoordinateCurlOneForm K z0 k psi X p
      (complementCoordinateFrame K z0 p (Pi.single j 1)) =
      if k=j then psi p • X else 0 := by
  change (psi p * nativeCoordinateCovector K z0 p k
    (complementCoordinateFrame K z0 p (Pi.single j 1))) • X = _
  rw [nativeCoordinateCovector_coordinateFrame]
  split_ifs <;> simp

def nativeCoordinateCurlCore (K : Representative) (nu : ℝ) (z0 : Circle)
    (k : Fin 3) (psi : ConeSmoothSection K ℝ)
    (hpsi : HasCompactSupport (fun p => psi p)) (X : HilbertSU2) :
    nativeCompactSmoothCore K nu z0 := by
  refine ⟨(0,nativeCoordinateCurlOneForm K z0 k psi X),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact hpsi
  intro p hp
  by_contra hn
  have hz : psi p = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hp
  change fiberCoordinates K nu z0 p (0,nativeCoordinateCurlOneForm K z0 k psi X p) = 0
  have hf : nativeCoordinateCurlOneForm K z0 k psi X p = 0 := by
    ext v
    simp [nativeCoordinateCurlOneForm,hz]
  rw [hf]
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

section Curl
variable (K : Representative) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

private theorem nativeCoordinateCurl_covariant_component
    (k : Fin 3) (psi : ConeSmoothSection K ℝ) (X : HilbertSU2)
    (p : Complement K) (i j : Fin 3) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => nativeCoordinateCurlOneForm K z0 k psi X q
        (complementCoordinateFrame K z0 q (Pi.single j 1))) p
      (complementCoordinateFrame K z0 p (Pi.single i 1)) =
      if k=j then
        mvfderiv (𝓡 3) psi p (complementCoordinateFrame K z0 p (Pi.single i 1)) • X +
          psi p • adjoint (tangentFormToSU2 (𝓡 3) A hA p
            (complementCoordinateFrame K z0 p (Pi.single i 1))) X
      else 0 := by
  have he : (fun q => nativeCoordinateCurlOneForm K z0 k psi X q
      (complementCoordinateFrame K z0 q (Pi.single j 1))) =
      (fun q => if k=j then psi q • X else 0) :=
    funext (fun q => nativeCoordinateCurlOneForm_frame K z0 k psi X q j)
  rw [he]
  by_cases hj : k=j
  · simp only [hj,ite_true]
    let L : ℝ →L[ℝ] HilbertSU2 := (ContinuousLinearMap.id ℝ ℝ).smulRight X
    have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) psi p :=
      (((contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp psi.contMDiff).mdifferentiable
        (by simp)) p
    have hd := congrArg (fun D => D (complementCoordinateFrame K z0 p (Pi.single i 1)))
      (clm_mvfderiv_comp (𝓡 3) L hp)
    change mvfderiv (𝓡 3) (fun q => psi q • X) p
      (complementCoordinateFrame K z0 p (Pi.single i 1)) =
      mvfderiv (𝓡 3) psi p (complementCoordinateFrame K z0 p (Pi.single i 1)) • X at hd
    rw [hilbertNativeAdjointConnection_apply,hd,map_smul]
  · simp only [if_neg hj,hilbertNativeAdjointConnection_apply,mvfderiv_const,
      ContinuousLinearMap.zero_apply,map_zero,add_zero]

/-- The sign is the positive cyclic orientation (1,2),(2,0),(0,1).
The first covector a can be an arbitrary original rough representative
value. Only the test is differentiated. -/
theorem nativeCoordinateCurl_pairing
    {nu : ℝ} (hnu : nu ≠ 0) (k : Fin 3)
    (psi : ConeSmoothSection K ℝ) (X : HilbertSU2)
    (p : Complement K) (a : NativeOneForm K p) :
    let E := fun j => complementCoordinateFrame K z0 p (Pi.single j 1)
    let G := fun j => mvfderiv (𝓡 3) psi p (E j) • X +
      psi p • adjoint (tangentFormToSU2 (𝓡 3) A hA p (E j)) X
    coloredCometric K nu z0 p a
      (nativeSmoothHodgeD1 K hnu z0
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
        (nativeCoordinateCurlOneForm K z0 k psi X) p) =
      (nativeConeCoordinateDensity K nu z0 p)⁻¹ *
        (inner ℝ (a (E (coneHodgeFirst k))) (G (coneHodgeSecond k)) -
          inner ℝ (a (E (coneHodgeSecond k))) (G (coneHodgeFirst k))) := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let b := nativeCoordinateCurlOneForm K z0 k psi X
  let rho := nativeConeCoordinateDensity K nu z0 p
  let E := fun j => complementCoordinateFrame K z0 p (Pi.single j 1)
  let G := fun j => mvfderiv (𝓡 3) psi p (E j) • X +
    psi p • adjoint (tangentFormToSU2 (𝓡 3) A hA p (E j)) X
  have hw := nativeInnerWedge_coordinates K hnu z0 p a (nativeSmoothD1 cov b p)
    (nativeSmoothD1_self cov b p)
  have hcoord (i j : Fin 3) : nativeSmoothD1 cov b p (E i) (E j) =
      (if k=j then G i else 0) - (if k=i then G j else 0) := by
    rw [nativeSmoothD1_coordinateFrame]
    exact congrArg₂ (·-·)
      (nativeCoordinateCurl_covariant_component K z0 A hA k psi X p i j)
      (nativeCoordinateCurl_covariant_component K z0 A hA k psi X p j i)
  have hf : nativeConeOneFormInner K nu z0 p a
      (patchedConeHodgeTwo K nu z0 p (nativeSmoothD1 cov b p))*rho =
      inner ℝ (a (E (coneHodgeFirst k))) (G (coneHodgeSecond k)) -
        inner ℝ (a (E (coneHodgeSecond k))) (G (coneHodgeFirst k)) := by
    rw [← hw]
    change inner ℝ (a (E 0)) (nativeSmoothD1 cov b p (E 1) (E 2)) +
      inner ℝ (a (E 1)) (nativeSmoothD1 cov b p (E 2) (E 0)) +
      inner ℝ (a (E 2)) (nativeSmoothD1 cov b p (E 0) (E 1)) = _
    simp only [hcoord]
    fin_cases k <;>
      simp [coneHodgeFirst,coneHodgeSecond,inner_sub_right] <;> ring
  have hrho : rho ≠ 0 := (nativeConeCoordinateDensity_pos K hnu z0 p).ne'
  rw [← nativeConeOneFormInner_eq_coloredCometric K hnu]
  change nativeConeOneFormInner K nu z0 p a
      (patchedConeHodgeTwo K nu z0 p (nativeSmoothD1 cov b p)) = rho⁻¹ * _
  rw [← hf]
  field_simp

end Curl

#print axioms nativeCoordinateCurlOneForm_frame
#print axioms nativeCoordinateCurlCore
#print axioms nativeCoordinateCurl_covariant_component
#print axioms nativeCoordinateCurl_pairing
end KnotHolonomy.ContractRevision20261031.NativeCompactCoordinateCurlTests
end
