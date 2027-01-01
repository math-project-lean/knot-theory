import KnotHolonomy.ContractRevision20261031.ActualAbelianScalarCoordinates
import KnotHolonomy.ContractRevision20261031.ActualClosedScalarWeakParallel

/-!
The real diagonal coordinate of the same actual closed scalar kernel has
ordinary weak gradient zero. The test is constructed inside the original
compact smooth core by literal constant projection in the physical su2
carrier. The connection contribution is computed to be zero and the exact
cone metric density is retained. No new regularity, connectedness, meridian
or domain hypothesis is supplied to the original contract.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarDiagonalWeak
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualAbelianScalarCoordinates ActualClosedScalarWeakParallel

def diagonalCoefficient : ℝ →L[ℝ] HilbertSU2 :=
  toActual.symm.toContinuousLinearMap.comp diagonalInjection

def diagonalProjection : HilbertSU2 →L[ℝ] HilbertSU2 :=
  diagonalCoefficient.comp (WithLp.fstL 2 ℝ ℝ ℂ)

@[simp] theorem diagonalCoefficient_apply (r : ℝ) :
    diagonalCoefficient r = WithLp.toLp 2 (r, (0 : ℂ)) := by
  change toActual.symm (diagonalInjection r) = _
  apply toActual.injective
  rw [toActual.apply_symm_apply]
  rfl

@[simp] theorem diagonalProjection_apply (X : HilbertSU2) :
    diagonalProjection X = WithLp.toLp 2 (X.fst, (0 : ℂ)) :=
  diagonalCoefficient_apply X.fst

def diagonalSection (K : Representative) (sigma : ConeSmoothSection K HilbertSU2) :
    ConeSmoothSection K HilbertSU2 :=
  ⟨fun p => diagonalProjection (sigma p),
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (diagonalProjection.contDiff.comp_contMDiff
        ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp sigma.contMDiff))⟩

def diagonalOneForm (K : Representative) (alpha : ConeSmoothOneForm K HilbertSU2) :
    ConeSmoothOneForm K HilbertSU2 :=
  ⟨fun p => diagonalProjection.comp (alpha p), by
    apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
    apply diagonalProjection.contDiff.comp_contMDiff
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp
      (nativeSmoothOneForm_evaluation_contMDiff alpha z)).2⟩

theorem diagonalOneForm_apply (K : Representative) (alpha : ConeSmoothOneForm K HilbertSU2)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    diagonalOneForm K alpha p v = diagonalProjection (alpha p v) := rfl

/-- Constant physical diagonal projection preserves the original compact
test carrier, with its unchanged metric-frame coordinates. -/
def diagonalCore (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) : nativeCompactSmoothCore K nu z0 := by
  refine ⟨(diagonalSection K u.val.1, diagonalOneForm K u.val.2), ?_⟩
  let P : RealForm → RealForm := fun v => WithLp.toLp 2 (fun i => diagonalProjection (v i))
  have hP : P 0 = 0 := by
    apply PiLp.ext
    intro i
    exact map_zero diagonalProjection
  have he : nativeSmoothCoordinateMap K nu z0
      (diagonalSection K u.val.1, diagonalOneForm K u.val.2) =
        fun p => P (nativeSmoothCoordinateMap K nu z0 u.val p) := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  change HasCompactSupport (nativeSmoothCoordinateMap K nu z0 _)
  rw [he]
  exact u.property.comp_left hP

theorem diagonalCore_oneForm (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) :
    (diagonalCore K nu z0 u).val.2 = diagonalOneForm K u.val.2 := rfl

theorem native_diagonal_derivative (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (sigma : ConeSmoothSection K HilbertSU2) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    hilbertNativeAdjointConnection (𝓡 3) A hA
      (fun q => diagonalProjection (sigma q)) p v =
        diagonalProjection (mvfderiv (𝓡 3) sigma p v) := by
  obtain ⟨t, ht⟩ := hdiag p v
  have hc : tangentFormToSU2 (𝓡 3) A hA p v = diagonalInjection t := by
    apply Subtype.val_injective
    simpa only [tangentFormToSU2_coe, diagonalInjection_coe] using ht
  have hb : adjoint (diagonalInjection t) (diagonalProjection (sigma p)) = 0 := by
    have he := diagonal_adjoint_coordinates t (diagonalProjection (sigma p))
    apply (WithLp.equiv 2 (ℝ × ℂ)).injective
    apply Prod.ext
    · change (adjoint (diagonalInjection t) (diagonalProjection (sigma p))).fst = 0
      exact he.1
    · change (adjoint (diagonalInjection t) (diagonalProjection (sigma p))).snd = 0
      have hp : (diagonalProjection (sigma p)).snd = 0 := by
        rw [diagonalProjection_apply]
        rfl
      rw [he.2, hp, mul_zero]
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) sigma p :=
    (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp sigma.contMDiff).mdifferentiable
      (by simp)) p
  rw [hilbertNativeAdjointConnection_apply, hc, hb, add_zero]
  exact congrArg (fun L => L v) (clm_mvfderiv_comp (𝓡 3) diagonalProjection hs)

/-- Ordinary scalar divergence of the diagonal part of an original
one-form test, using the actual cone density and raised coordinate frame. -/
def ordinaryDiagonalDivergence (K : Representative) (nu : ℝ) (z0 : Circle)
    (alpha : ConeSmoothOneForm K HilbertSU2) (p : Complement K) : ℝ :=
  (nativeConeCoordinateDensity K nu z0 p)⁻¹ * ∑ i : Fin 3,
    mvfderiv (𝓡 3)
      (fun q => nativeConeCoordinateDensity K nu z0 q *
        (alpha q (nativeConeRaisedCoordinate K nu z0 q i)).fst)
      p (complementCoordinateFrame K z0 p (Pi.single i 1))

theorem divergence_diagonalOneForm (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (alpha : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    coneSmoothCoordinateDivergence K hnu z0
      (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (diagonalOneForm K alpha) p =
        diagonalCoefficient (ordinaryDiagonalDivergence K nu z0 alpha p) := by
  let delta (i : Fin 3) : ConeSmoothSection K HilbertSU2 :=
    coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu z0)
      (nativeConeCoordinateDensity_contMDiff K hnu z0)
      (coneSmoothOneFormEvaluate K (fun q => nativeConeRaisedCoordinate K nu z0 q i)
        (nativeConeRaisedCoordinate_contMDiff K hnu z0 i) alpha)
  have delta_apply (i : Fin 3) (q : Complement K) :
      delta i q = nativeConeCoordinateDensity K nu z0 q •
        alpha q (nativeConeRaisedCoordinate K nu z0 q i) := rfl
  have hdelta (i : Fin 3) :
      (fun q => nativeConeCoordinateDensity K nu z0 q •
        diagonalOneForm K alpha q (nativeConeRaisedCoordinate K nu z0 q i)) =
        fun q => diagonalProjection (delta i q) := by
    funext q
    rw [diagonalOneForm_apply, delta_apply]
    exact (map_smul diagonalProjection _ _).symm
  have hpartial (i : Fin 3) :
      diagonalProjection (mvfderiv (𝓡 3) (delta i) p
        (complementCoordinateFrame K z0 p (Pi.single i 1))) =
      diagonalCoefficient (mvfderiv (𝓡 3)
        (fun q => nativeConeCoordinateDensity K nu z0 q *
          (alpha q (nativeConeRaisedCoordinate K nu z0 q i)).fst)
        p (complementCoordinateFrame K z0 p (Pi.single i 1))) := by
    have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) (delta i) p :=
      (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp (delta i).contMDiff).mdifferentiable
        (by simp)) p
    have he := congrArg (fun L => L (complementCoordinateFrame K z0 p (Pi.single i 1)))
      (clm_mvfderiv_comp (𝓡 3) (WithLp.fstL 2 ℝ ℝ ℂ) hs)
    change mvfderiv (𝓡 3) (fun q => (delta i q).fst) p
      (complementCoordinateFrame K z0 p (Pi.single i 1)) =
      (mvfderiv (𝓡 3) (delta i) p
        (complementCoordinateFrame K z0 p (Pi.single i 1))).fst at he
    have heval : (fun q => (delta i q).fst) =
        fun q => nativeConeCoordinateDensity K nu z0 q *
          (alpha q (nativeConeRaisedCoordinate K nu z0 q i)).fst := by
      funext q
      rw [delta_apply, WithLp.smul_fst]
      rfl
    rw [heval] at he
    change diagonalCoefficient _ = diagonalCoefficient _
    rw [he]
    rfl
  rw [coneSmoothCoordinateDivergence_apply]
  simp_rw [hdelta, native_diagonal_derivative K A hA hdiag, hpartial]
  rw [← map_sum, ← map_smul]
  rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual closed kernel itself supplies the ordinary weak-gradient
equation. The universal tests are the same original compact core, projected
by the explicit admissible construction above. -/
theorem actual_closedKernel_diagonal_ordinary_weak
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (u : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0) :
    let f := fun p => (eta p 0).fst * ordinaryDiagonalDivergence
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 u.val.2 p
    Integrable f (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) ∧
      (∫ p, f p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) = 0 := by
  have hw := actual_closedKernel_scalar_weak_parallel S hS hAb side z0 eta heta
    (diagonalCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 u)
  have he (p : Complement (ASDGeometry.endKnot (K := K) side)) :
      inner ℝ (eta p 0)
        (coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
          (hilbertNativeAdjointConnection (𝓡 3)
            (S.boundary side).val (S.boundary side).property.1)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3)
            (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)
          (diagonalOneForm _ u.val.2) p) =
      (eta p 0).fst * ordinaryDiagonalDivergence
        (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 u.val.2 p := by
    rw [divergence_diagonalOneForm (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2 (hAb side).2]
    simp only [diagonalCoefficient_apply, WithLp.prod_inner_apply, WithLp.fst,
      WithLp.snd, inner_zero_right, add_zero, Real.inner_apply]
  simpa only [diagonalCore_oneForm, he] using hw

#print axioms native_diagonal_derivative
#print axioms divergence_diagonalOneForm
#print axioms actual_closedKernel_diagonal_ordinary_weak

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarDiagonalWeak
