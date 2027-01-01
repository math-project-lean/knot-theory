import KnotHolonomy.FullContracts20261013.BoundaryModel

/-!
The original BoundaryModel.NormalForm supplies an actual smooth connection
on the full native covering source, including its axis.  The complete
longitude term and the actual knot speed are retained.  Equality is proved
on every tangent vector of the original punctured source, not merely on
three chosen coefficients.  This is a geometric connection extension;
it does not assert the still separate maximal/minimal operator-domain equality.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone GaugeGeometry ManifoldConnections
open SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The actual covector extending the retained regular longitude term.
Its factor speed converts the unit-longitude coefficient back to the
original angular covector. -/
def nativeBoundaryRegularFullMatrix (K : Representative) (longitude : Source → ℝ) :
    TangentMatrixForm sourceModel (M := Source) :=
  fun x => (tubeSourceLongitudeForm x).smulRight
    ((tubeLongitudinalSpeed K x.1 * longitude x) • BoundaryModel.generator)

theorem nativeBoundaryRegularFullMatrix_apply (K : Representative)
    (longitude : Source → ℝ) (x : Source) (v : TangentSpace sourceModel x) :
    nativeBoundaryRegularFullMatrix K longitude x v =
      (tubeLongitudeForm x.1 v.1 * (tubeLongitudinalSpeed K x.1 * longitude x)) •
        BoundaryModel.generator := by
  simp only [nativeBoundaryRegularFullMatrix, ContinuousLinearMap.smulRight_apply,
    smul_smul]
  rfl

theorem nativeBoundaryRegularFullMatrix_su2 (K : Representative)
    (longitude : Source → ℝ) (x : Source) (v : TangentSpace sourceModel x) :
    nativeBoundaryRegularFullMatrix K longitude x v ∈ su2 := by
  rw [nativeBoundaryRegularFullMatrix_apply]
  exact su2.smul_mem _ H_mem_su2

theorem nativeBoundaryRegularFullMatrix_contMDiff (K : Representative)
    (longitude : Source → ℝ) (hl : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ longitude) :
    ContMDiff sourceModel.tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle sourceModel Source =>
        nativeBoundaryRegularFullMatrix K longitude z.proj z.2) := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun z : TangentBundle sourceModel Source => z.proj) := contMDiff_proj _
  have hs := (tubeLongitudinalSpeed_contMDiff K).comp (contMDiff_fst.comp hb)
  have hc : ContMDiff sourceModel.tangent 𝓘(ℝ,Matrix2) ∞
      (fun _ : TangentBundle sourceModel Source => BoundaryModel.generator) := contMDiff_const
  have h := (tubeLongitudeVelocity_contMDiff.mul (hs.mul (hl.comp hb))).smul hc
  simpa only [nativeBoundaryRegularFullMatrix_apply, Function.comp_def,
    Pi.mul_def, Pi.smul_def'] using h

theorem nativeBoundaryRegularFullConnection_contMDiff (K : Representative)
    (longitude : Source → ℝ) (hl : ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ longitude) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (hilbertNativeAdjointConnection sourceModel (nativeBoundaryRegularFullMatrix K longitude)
        (nativeBoundaryRegularFullMatrix_su2 K longitude)) ∞ :=
  hilbertNativeAdjointConnection_contMDiff sourceModel _ _
    (nativeBoundaryRegularFullMatrix_contMDiff K longitude hl)

/-- Exact spanning identity of the original true-speed Cartesian frame,
with all actual open-inclusion tangent conversions retained. -/
theorem nativeTubeCartesianFrame_expansion (K : Representative)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    (tubeLongitudinalSpeed K x.1.1 *
      tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) •
        nativeTubeCartesianFrame K x 0 +
      (nativeTubeSourceDerivativeEquiv K x v).2 0 • nativeTubeCartesianFrame K x 1 +
      (nativeTubeSourceDerivativeEquiv K x v).2 1 • nativeTubeCartesianFrame K x 2 = v := by
  apply (nativeTubeSourceDerivativeEquiv K x).injective
  simp only [map_add, map_smul, nativeTubeCartesianFrame, nativeTubeSourceConeFrame,
    tubeConeSourceFrame,
    ContinuousLinearEquiv.apply_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  apply Prod.ext
  · change (tubeLongitudinalSpeed K x.1.1 *
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) •
      ((tubeLongitudinalSpeed K x.1.1)⁻¹ • DiagramReparametrization.angularDirection x.1.1) +
      (nativeTubeSourceDerivativeEquiv K x v).2 0 • (0 : TangentSpace (𝓡 1) x.1.1) +
      (nativeTubeSourceDerivativeEquiv K x v).2 1 • (0 : TangentSpace (𝓡 1) x.1.1) =
      (nativeTubeSourceDerivativeEquiv K x v).1
    rw [smul_zero, smul_zero, add_zero, add_zero, smul_smul]
    have hc : tubeLongitudinalSpeed K x.1.1 *
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 *
        (tubeLongitudinalSpeed K x.1.1)⁻¹ =
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 := by
      field_simp [(tubeLongitudinalSpeed_pos K x.1.1).ne']
    rw [hc, tubeLongitudeForm_expansion]
  · change (tubeLongitudinalSpeed K x.1.1 *
        tubeLongitudeForm x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1) • (0 : E2) +
      (nativeTubeSourceDerivativeEquiv K x v).2 0 • EuclideanSpace.single 0 1 +
      (nativeTubeSourceDerivativeEquiv K x v).2 1 • EuclideanSpace.single 1 1 =
        (nativeTubeSourceDerivativeEquiv K x v).2
    rw [smul_zero, zero_add]
    ext j
    fin_cases j <;> simp

/-- The exact original transformed connection equals the restriction of
the full-source extension on every tangent vector.  The equality follows
from the original NormalForm rows and the proved actual frame expansion. -/
theorem nativeBoundaryRegularFullMatrix_eq_of_rows
    (K : Representative) (nu ell : ℕ) (A : Connection K)
    (longitude : Source → ℝ) (x : nativeTubeSourceOpen K)
    (hrows : ∀ i : Fin 3,
      nativeRegularMatrix K nu ell A.val x (nativeTubeCartesianFrame K x i) =
        if i = 0 then longitude x.val • BoundaryModel.generator else 0)
    (v : TangentSpace sourceModel x) :
    nativeRegularMatrix K nu ell A.val x v =
      nativeBoundaryRegularFullMatrix K longitude x.val
        (nativeTubeSourceDerivativeEquiv K x v) := by
  have h := congrArg (nativeRegularMatrix K nu ell A.val x)
    (nativeTubeCartesianFrame_expansion K x v)
  simp [hrows, smul_smul] at h
  rw [← h, nativeBoundaryRegularFullMatrix_apply]
  congr 1
  simp only [nativeTubeSourceDerivativeEquiv_apply]
  ring

/-- The original transformed native covariant derivative is exactly the
restriction of the full-source native connection on every genuinely
differentiable full-source section. -/
theorem nativeBoundaryRegularFullConnection_restrict
    (K : Representative) (nu ell : ℕ) (A : Connection K)
    (longitude : Source → ℝ) (x : nativeTubeSourceOpen K)
    (hrows : ∀ i : Fin 3,
      nativeRegularMatrix K nu ell A.val x (nativeTubeCartesianFrame K x i) =
        if i = 0 then longitude x.val • BoundaryModel.generator else 0)
    (F : Source → HilbertSU2)
    (hF : MDifferentiableAt sourceModel 𝓘(ℝ,HilbertSU2) F x.val)
    (v : TangentSpace sourceModel x) :
    hilbertNativeAdjointConnection sourceModel (nativeRegularMatrix K nu ell A.val)
      (nativeRegularMatrix_su2 K nu ell A.val A.property.1)
      (fun y : nativeTubeSourceOpen K => F y.val) x v =
    hilbertNativeAdjointConnection sourceModel (nativeBoundaryRegularFullMatrix K longitude)
      (nativeBoundaryRegularFullMatrix_su2 K longitude) F x.val
      (nativeTubeSourceDerivativeEquiv K x v) := by
  have hc : ContMDiff sourceModel sourceModel ∞
      (fun y : nativeTubeSourceOpen K => (y : Source)) := contMDiff_subtype_val
  have hi : MDifferentiableAt sourceModel sourceModel
      (fun y : nativeTubeSourceOpen K => (y : Source)) x :=
    hc.mdifferentiable (by simp) x
  have hd := congrArg (fun L : TangentSpace sourceModel x →L[ℝ] HilbertSU2 => L v)
    (mvfderiv_comp x hF hi)
  change mvfderiv sourceModel (fun y : nativeTubeSourceOpen K => F y.val) x v =
    mvfderiv sourceModel F x.val (nativeTubeSourceDerivativeEquiv K x v) at hd
  have hmat : tangentFormToSU2 sourceModel (nativeRegularMatrix K nu ell A.val)
      (nativeRegularMatrix_su2 K nu ell A.val A.property.1) x v =
    tangentFormToSU2 sourceModel (nativeBoundaryRegularFullMatrix K longitude)
      (nativeBoundaryRegularFullMatrix_su2 K longitude) x.val
      (nativeTubeSourceDerivativeEquiv K x v) := by
    apply Subtype.ext
    exact nativeBoundaryRegularFullMatrix_eq_of_rows K nu ell A longitude x hrows v
  rw [hilbertNativeAdjointConnection_apply, hilbertNativeAdjointConnection_apply, hd, hmat]

/-- A full, smooth genuine source connection exists from the literal
original boundary hypothesis.  No flatness of the retained longitude
term, endpoint reparameterization, or domain conclusion is assumed. -/
theorem nativeBoundaryNormalForm_fullSource_extension
    (K : Representative) (nu ell : ℕ) (A : Connection K)
    (hA : BoundaryModel.NormalForm K nu ell A) :
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ ReferenceConnection.innerRadius K ∧
      ∃ longitude : Source → ℝ,
        ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ longitude ∧
        (∀ x : Source, longitude x = longitude (x.1,0)) ∧
        ContMDiff sourceModel.tangent 𝓘(ℝ,Matrix2) ∞
          (fun z : TangentBundle sourceModel Source =>
            nativeBoundaryRegularFullMatrix K longitude z.proj z.2) ∧
        ∀ (x : nativeTubeSourceOpen K), ‖x.val.2‖ < radius →
          ∀ v : TangentSpace sourceModel x,
            nativeRegularMatrix K nu ell A.val x v =
              nativeBoundaryRegularFullMatrix K longitude x.val
                (nativeTubeSourceDerivativeEquiv K x v) := by
  obtain ⟨radius, hr, hrad, longitude, hl, hnormal, hrows⟩ := hA
  refine ⟨radius, hr, hrad, longitude, hl, hnormal,
    nativeBoundaryRegularFullMatrix_contMDiff K longitude hl, ?_⟩
  intro x hx v
  exact nativeBoundaryRegularFullMatrix_eq_of_rows K nu ell A longitude x (hrows x hx) v

end KnotHolonomy.ContractRevision20261020.NativeFredholm
