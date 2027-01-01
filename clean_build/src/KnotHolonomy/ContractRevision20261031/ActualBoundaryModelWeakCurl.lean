import KnotHolonomy.ContractRevision20261031.ActualBoundaryCoordinateWeakCurl

/-!
The SAME original one-form covector and connection in the already used
Model3 coordinates. The explicit volume-preserving norm change preserves
the full compact-test quantifier. The two real root equations retain the
literal factor 2 from the physical su2 bracket. No regularity of the
unknown or curve evaluation is introduced.
SOURCE_ONLY until matching native and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryModelWeakCurl
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualBoundaryKernelBalance ActualBoundaryOneFormWeakClosed
open ActualBoundaryCoordinateWeakCurl ActualClosedScalarModelWeak ActualAbelianRootReadouts

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

def actualBoundaryModelOneFormReadout
    (eta : actualBoundaryOneFormKernel S hS z0 side) (i : Fin 3) (X : HilbertSU2) : Model 3 → ℝ :=
  fun x => actualBoundaryCoordinateOneFormReadout S hS z0 side eta i X
    (SphereChart.euclideanCoordinates.symm x)

def actualBoundaryModelOneFormConnectionReadout
    (eta : actualBoundaryOneFormKernel S hS z0 side) (i j : Fin 3) (X : HilbertSU2) : Model 3 → ℝ :=
  fun x => actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta i j X
    (SphereChart.euclideanCoordinates.symm x)

theorem actualBoundaryOneFormKernel_model3_weak_curl
    (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
    (phi : Model 3 → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0)
    (X : HilbertSU2) :
    let i := coneHodgeFirst k
    let j := coneHodgeSecond k
    let F := fun x =>
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j) *
          actualBoundaryModelOneFormReadout S hS z0 side eta i X x -
        fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
          actualBoundaryModelOneFormReadout S hS z0 side eta j X x +
        phi x * (actualBoundaryModelOneFormConnectionReadout S hS z0 side eta i j X x -
          actualBoundaryModelOneFormConnectionReadout S hS z0 side eta j i X x)
    Integrable F ∧ (∫ x : Model 3, F x) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let psi : R3 → ℝ := phi ∘ SphereChart.euclideanCoordinates
  have hpsi : ContDiff ℝ ∞ psi := hphi.comp SphereChart.euclideanCoordinates.contDiff
  have hcpsi : HasCompactSupport psi :=
    hc.comp_isClosedEmbedding SphereChart.euclideanCoordinates.toHomeomorph.isClosedEmbedding
  have hsubpsi : tsupport psi ⊆ complementCoordinateOpen L z0 := by
    intro x hx
    have hh := hsub (tsupport_comp_subset_preimage phi SphereChart.euclideanCoordinates.continuous hx)
    simpa only [scalarModelOpen,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hh
  have hw := actualBoundaryOneFormKernel_coordinate_weak_curl S hS z0 side eta k
    psi hpsi hcpsi hsubpsi X
  let i := coneHodgeFirst k
  let j := coneHodgeSecond k
  let F : R3 → ℝ := fun x =>
    fderiv ℝ psi x (Pi.single j 1)*actualBoundaryCoordinateOneFormReadout S hS z0 side eta i X x -
      fderiv ℝ psi x (Pi.single i 1)*actualBoundaryCoordinateOneFormReadout S hS z0 side eta j X x +
      psi x*(actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta i j X x -
        actualBoundaryCoordinateOneFormConnectionReadout S hS z0 side eta j i X x)
  have hd (x : Model 3) (d : Fin 3) :
      fderiv ℝ psi (SphereChart.euclideanCoordinates.symm x) (Pi.single d 1) =
        fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ d) := by
    rw [show psi = phi ∘ SphereChart.euclideanCoordinates from rfl,
      fderiv_comp _ (hphi.differentiable (by simp) _) SphereChart.euclideanCoordinates.differentiableAt,
      SphereChart.euclideanCoordinates.fderiv]
    change fderiv ℝ phi (SphereChart.euclideanCoordinates (SphereChart.euclideanCoordinates.symm x))
      (SphereChart.euclideanCoordinates (Pi.single d 1)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply,euclideanCoordinates_coordinate_direction]
  have hFi : Integrable F := hw.1
  have hi := sourceEuclideanCoordinates_symm_measurePreserving.integrable_comp_of_integrable hFi
  have he := sourceEuclideanCoordinates_symm_measurePreserving.integral_comp
    SphereChart.euclideanCoordinates.symm.toHomeomorph.measurableEmbedding F
  have hz : (∫ x : Model 3, F (SphereChart.euclideanCoordinates.symm x)) = 0 := he.trans hw.2
  have hpsiValue (x : Model 3) : psi (SphereChart.euclideanCoordinates.symm x) = phi x := by
    change phi (SphereChart.euclideanCoordinates (SphereChart.euclideanCoordinates.symm x)) = phi x
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hfun : F ∘ SphereChart.euclideanCoordinates.symm = fun x =>
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j) *
          actualBoundaryModelOneFormReadout S hS z0 side eta i X x -
        fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
          actualBoundaryModelOneFormReadout S hS z0 side eta j X x +
        phi x * (actualBoundaryModelOneFormConnectionReadout S hS z0 side eta i j X x -
          actualBoundaryModelOneFormConnectionReadout S hS z0 side eta j i X x) := by
    funext x
    simp only [F,Function.comp_apply,actualBoundaryModelOneFormReadout,
      actualBoundaryModelOneFormConnectionReadout,hd,hpsiValue]
  rw [hfun] at hi
  change (∫ x : Model 3, (F ∘ SphereChart.euclideanCoordinates.symm) x) = 0 at hz
  rw [hfun] at hz
  exact ⟨hi,hz⟩

/-- Root action on the original covector, without differentiating it.
The coefficient is the same literal diagonal projection as in the
already defined actual scalar equation. -/
theorem actualBoundaryOneForm_root_connection_readouts
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    (i j : Fin 3) (x : Model 3) :
    let L := ASDGeometry.endKnot (K := K) side
    let a := scalarModelConnectionCoefficient L z0 (S.boundary side).val (S.boundary side).property.1
    actualBoundaryModelOneFormConnectionReadout S hS z0 side eta i j rootReal x =
      (2*a j x)*actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag x ∧
    actualBoundaryModelOneFormConnectionReadout S hS z0 side eta i j rootImag x =
      -(2*a j x)*actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal x := by
  let L := ASDGeometry.endKnot (K := K) side
  dsimp only
  have hp (p : Complement L) :
      inner ℝ (actualBoundaryOneFormValue S hS z0 side eta p
        (complementCoordinateFrame L z0 p (Pi.single i 1)))
        (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
          (complementCoordinateFrame L z0 p (Pi.single j 1))) rootReal) =
        (2 * SU2Coordinates.diagonalProjection (tangentFormToSU2 (𝓡 3) (S.boundary side).val
          (S.boundary side).property.1 p (complementCoordinateFrame L z0 p (Pi.single j 1)))) *
          inner ℝ (actualBoundaryOneFormValue S hS z0 side eta p
            (complementCoordinateFrame L z0 p (Pi.single i 1))) rootImag ∧
      inner ℝ (actualBoundaryOneFormValue S hS z0 side eta p
        (complementCoordinateFrame L z0 p (Pi.single i 1)))
        (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
          (complementCoordinateFrame L z0 p (Pi.single j 1))) rootImag) =
        -(2 * SU2Coordinates.diagonalProjection (tangentFormToSU2 (𝓡 3) (S.boundary side).val
          (S.boundary side).property.1 p (complementCoordinateFrame L z0 p (Pi.single j 1)))) *
          inner ℝ (actualBoundaryOneFormValue S hS z0 side eta p
            (complementCoordinateFrame L z0 p (Pi.single i 1))) rootReal := by
    obtain ⟨t,ht⟩ := (hAb side).2 p (complementCoordinateFrame L z0 p (Pi.single j 1))
    have ha : tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
        (complementCoordinateFrame L z0 p (Pi.single j 1)) = diagonalInjection t := by
      apply Subtype.val_injective
      have hgen : BoundaryModel.generator = KnotHolonomy.Analysis.SU2AngularConnection.H := rfl
      rw [hgen] at ht
      simpa only [tangentFormToSU2_coe,diagonalInjection_coe] using ht
    rw [ha,physical_diagonal_projection,adjoint_diagonal_rootReal,
      adjoint_diagonal_rootImag,real_inner_smul_right,real_inner_smul_right]
    exact ⟨rfl,rfl⟩
  by_cases hx : SphereChart.euclideanCoordinates.symm x ∈ complementCoordinateOpen L z0
  · let p := (complementCoordinateDiffeomorph L z0).symm
      ⟨SphereChart.euclideanCoordinates.symm x,hx⟩
    have he : complementCoordinates L z0 p = SphereChart.euclideanCoordinates.symm x :=
      congrArg Subtype.val ((complementCoordinateDiffeomorph L z0).apply_symm_apply
        ⟨SphereChart.euclideanCoordinates.symm x,hx⟩)
    simp only [actualBoundaryModelOneFormConnectionReadout,actualBoundaryModelOneFormReadout,
      actualBoundaryCoordinateOneFormConnectionReadout,actualBoundaryCoordinateOneFormReadout,
      scalarModelConnectionCoefficient]
    dsimp only [L] at he ⊢
    rw [← he]
    simp only [complementCoordinateExtension_apply]
    exact hp p
  · dsimp only [L] at hx ⊢
    simp only [actualBoundaryModelOneFormConnectionReadout,actualBoundaryModelOneFormReadout,
      actualBoundaryCoordinateOneFormConnectionReadout,actualBoundaryCoordinateOneFormReadout,
      scalarModelConnectionCoefficient,
      complementCoordinateExtension_zero (ASDGeometry.endKnot (K := K) side) z0 _ hx,
      mul_zero,neg_zero,and_self]

/-- The two literal real equations. The factors/signs are read from the
original physical su2 action; no angular model is inserted. -/
theorem actualBoundaryOneFormKernel_model3_root_weak_curl
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
    (phi : Model 3 → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0) :
    let a := scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
      (S.boundary side).val (S.boundary side).property.1
    let i := coneHodgeFirst k
    let j := coneHodgeSecond k
    let u := fun d => actualBoundaryModelOneFormReadout S hS z0 side eta d rootReal
    let v := fun d => actualBoundaryModelOneFormReadout S hS z0 side eta d rootImag
    let Fr := fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j)*u i x -
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i)*u j x +
      phi x*((2*a j x)*v i x-(2*a i x)*v j x)
    let Fi := fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j)*v i x -
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i)*v j x +
      phi x*(-(2*a j x)*u i x-(-(2*a i x)*u j x))
    (Integrable Fr ∧ (∫ x : Model 3, Fr x) = 0) ∧
      (Integrable Fi ∧ (∫ x : Model 3, Fi x) = 0) := by
  have hr := actualBoundaryOneFormKernel_model3_weak_curl S hS z0 side eta k
    phi hphi hc hsub rootReal
  have hi := actualBoundaryOneFormKernel_model3_weak_curl S hS z0 side eta k
    phi hphi hc hsub rootImag
  have he := actualBoundaryOneForm_root_connection_readouts S hS z0 side hAb eta
  have her := fun i j x => (he i j x).1
  have hei := fun i j x => (he i j x).2
  exact ⟨by simpa only [her] using hr,by simpa only [hei] using hi⟩

/-- The diagonal component is already ordinarily weak closed. This uses
the same physical commuting generator, not a projected model operator. -/
theorem actualBoundaryOneFormKernel_model3_diagonal_weak_curl
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
    (phi : Model 3 → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0) :
    let X : HilbertSU2 := WithLp.toLp 2 ((1 : ℝ),(0 : ℂ))
    let i := coneHodgeFirst k
    let j := coneHodgeSecond k
    let F := fun x => fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ j) *
        actualBoundaryModelOneFormReadout S hS z0 side eta i X x -
      fderiv ℝ phi x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
        actualBoundaryModelOneFormReadout S hS z0 side eta j X x
    Integrable F ∧ (∫ x : Model 3, F x) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let X : HilbertSU2 := WithLp.toLp 2 ((1 : ℝ),(0 : ℂ))
  have ha (p : Complement L) (j : Fin 3) :
      adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
        (complementCoordinateFrame L z0 p (Pi.single j 1))) X = 0 := by
    obtain ⟨t,ht⟩ := (hAb side).2 p (complementCoordinateFrame L z0 p (Pi.single j 1))
    have hA : tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
        (complementCoordinateFrame L z0 p (Pi.single j 1)) = diagonalInjection t := by
      apply Subtype.val_injective
      have hgen : BoundaryModel.generator = KnotHolonomy.Analysis.SU2AngularConnection.H := rfl
      rw [hgen] at ht
      simpa only [tangentFormToSU2_coe,diagonalInjection_coe] using ht
    rw [hA]
    have he := ActualAbelianScalarCoordinates.diagonal_adjoint_coordinates t X
    apply (WithLp.equiv 2 (ℝ × ℂ)).injective
    apply Prod.ext
    · change (adjoint _ _).fst = 0
      exact he.1
    · change (adjoint _ _).snd = 0
      exact he.2.trans (mul_zero _)
  have hzero (i j : Fin 3) (x : Model 3) :
      actualBoundaryModelOneFormConnectionReadout S hS z0 side eta i j X x = 0 := by
    have he : (fun p : Complement L => inner ℝ
        (actualBoundaryOneFormValue S hS z0 side eta p
          (complementCoordinateFrame L z0 p (Pi.single i 1)))
        (adjoint (tangentFormToSU2 (𝓡 3) (S.boundary side).val (S.boundary side).property.1 p
          (complementCoordinateFrame L z0 p (Pi.single j 1))) X)) = (fun _ => (0 : ℝ)) := by
      funext p
      rw [ha p j,inner_zero_right]
    change complementCoordinateExtension L z0 _ (SphereChart.euclideanCoordinates.symm x) = 0
    rw [he]
    change Subtype.val.extend (fun _ : complementCoordinateOpen L z0 => (0 : ℝ))
      (fun _ : R3 => (0 : ℝ)) (SphereChart.euclideanCoordinates.symm x) = 0
    rw [Function.extend_const]
  have hw := actualBoundaryOneFormKernel_model3_weak_curl S hS z0 side eta k
    phi hphi hc hsub X
  simpa only [hzero,sub_self,mul_zero,add_zero] using hw

#print axioms actualBoundaryOneFormKernel_model3_weak_curl
#print axioms actualBoundaryOneForm_root_connection_readouts
#print axioms actualBoundaryOneFormKernel_model3_root_weak_curl
#print axioms actualBoundaryOneFormKernel_model3_diagonal_weak_curl
end KnotHolonomy.ContractRevision20261031.ActualBoundaryModelWeakCurl
end
