import KnotHolonomy.FullContracts20261013.BoundaryModel
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCoframe
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual
import KnotHolonomy.ProofExecution20261113.NativeDiagonalEndHessianGapAndWeight

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B697:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_697167f22577_B697_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false

private theorem normal_coordinates (w : KnotHolonomy.Family.KnotNormalTwoFrame.E2) :
    w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 = w := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [EuclideanSpace.single]

private theorem undo_gauge_subtraction {R : Type} [Ring R]
    (g gi d X Y : R) (hgi : gi * g = 1)
    (h : g * X * gi - d = g * Y * gi - d) : X = Y := by
  have h' : g * X * gi = g * Y * gi := sub_left_inj.mp h
  have cancel (Z : R) : gi * (g * Z * gi) * g = Z := by
    calc
      gi * (g * Z * gi) * g = (gi * g) * Z * (gi * g) := by
        simp only [mul_assoc]
      _ = Z := by rw [hgi, one_mul, mul_one]
  rw [← cancel X, ← cancel Y, h']

private theorem regular_matrix_from_cartesian
    (K : Representative) (ν ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (longitude : Source → ℝ) (longitude_const : ∀ x : Source, longitude x = longitude (x.1, 0))
    (x : nativeTubeSourceOpen K)
    (hFrame : ∀ i : Fin 3, nativeRegularMatrix K ν ell A x (nativeTubeCartesianFrame K x i) =
      if i = 0 then longitude x.val • KnotHolonomy.FullContracts20261013.BoundaryModel.generator else 0)
    (v : TangentSpace sourceModel x) :
    nativeRegularMatrix K ν ell A x v =
      ((longitude (x.val.1, 0) * tubeLongitudinalSpeed K x.val.1) *
        tubeLongitudeForm x.val.1 (nativeTubeSourceDerivativeEquiv K x v).1) •
      KnotHolonomy.Analysis.SU2AngularConnection.H := by
  let d := nativeTubeSourceDerivativeEquiv K x
  let w := d v
  let speed := tubeLongitudinalSpeed K x.val.1
  let rate := tubeLongitudeForm x.val.1 w.1
  have hs : speed ≠ 0 := (tubeLongitudinalSpeed_pos K x.val.1).ne'
  have h₀ : d (nativeTubeCartesianFrame K x 0) =
      (speed⁻¹ • DiagramReparametrization.angularDirection x.val.1, 0) := by
    rw [nativeTubeCartesianFrame_longitude, nativeTubeSourceConeFrame]
    exact d.apply_symm_apply _
  have h₁ : d (nativeTubeCartesianFrame K x 1) = (0, EuclideanSpace.single 0 1) := by
    change d (d.symm (0, EuclideanSpace.single 0 1)) = _
    exact d.apply_symm_apply _
  have h₂ : d (nativeTubeCartesianFrame K x 2) = (0, EuclideanSpace.single 1 1) := by
    change d (d.symm (0, EuclideanSpace.single 1 1)) = _
    exact d.apply_symm_apply _
  have hspeed : (speed * rate) * speed⁻¹ = rate := by
    calc
      (speed * rate) * speed⁻¹ = rate * (speed * speed⁻¹) := by ring
      _ = rate := by rw [mul_inv_cancel₀ hs, mul_one]
  have hdecomp : (speed * rate) • nativeTubeCartesianFrame K x 0 +
      w.2 0 • nativeTubeCartesianFrame K x 1 + w.2 1 • nativeTubeCartesianFrame K x 2 = v := by
    apply d.injective
    rw [map_add, map_add, map_smul, map_smul, map_smul, h₀, h₁, h₂]
    apply Prod.ext
    · change (speed * rate) • (speed⁻¹ • DiagramReparametrization.angularDirection x.val.1) +
          (w.2 0) • 0 + (w.2 1) • 0 = w.1
      simp only [smul_zero, add_zero, smul_smul, hspeed]
      exact tubeLongitudeForm_expansion _ _
    · change (speed * rate) • (0 : KnotHolonomy.Family.KnotNormalTwoFrame.E2) +
          w.2 0 • EuclideanSpace.single 0 1 + w.2 1 • EuclideanSpace.single 1 1 = w.2
      simpa only [smul_zero, zero_add] using (normal_coordinates w.2)
  have hvalue₀ : nativeRegularMatrix K ν ell A x (nativeTubeCartesianFrame K x 0) =
      longitude x.val • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    calc
      _ = longitude x.val • KnotHolonomy.FullContracts20261013.BoundaryModel.generator := by
        simpa using hFrame 0
      _ = _ := rfl
  have hvalue₁ : nativeRegularMatrix K ν ell A x (nativeTubeCartesianFrame K x 1) = 0 := by
    simpa only [ite_eq_right (show (1 : Fin 3) ≠ 0 by decide)] using hFrame 1
  have hvalue₂ : nativeRegularMatrix K ν ell A x (nativeTubeCartesianFrame K x 2) = 0 := by
    simpa only [ite_eq_right (show (2 : Fin 3) ≠ 0 by decide)] using hFrame 2
  have hvalue : nativeRegularMatrix K ν ell A x v =
      (speed * rate) • (longitude x.val • KnotHolonomy.Analysis.SU2AngularConnection.H) := by
    calc
      _ = nativeRegularMatrix K ν ell A x ((speed * rate) • nativeTubeCartesianFrame K x 0 +
          w.2 0 • nativeTubeCartesianFrame K x 1 + w.2 1 • nativeTubeCartesianFrame K x 2) :=
        congrArg (nativeRegularMatrix K ν ell A x) hdecomp.symm
      _ = _ := by simp only [map_add, map_smul, hvalue₀, hvalue₁, hvalue₂, smul_zero, add_zero]
  rw [hvalue, longitude_const x.val, smul_smul]
  change ((speed * rate) * longitude (x.val.1, 0)) • KnotHolonomy.Analysis.SU2AngularConnection.H =
    ((longitude (x.val.1, 0) * speed) * rate) • KnotHolonomy.Analysis.SU2AngularConnection.H
  congr 1
  ring

run_cmd recordBoundary "ALL_TANGENTS_IN_ORIGINAL_CARTESIAN_FRAME"

private theorem covered_matrix_before_killing_gauge
    (K : Representative) (ν ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) (longTerm : ℝ)
    (hReg : nativeRegularMatrix K ν ell A x v =
      longTerm • KnotHolonomy.Analysis.SU2AngularConnection.H) :
    nativeTubeCoveredMatrix K ν A x v =
      (-(ell : ℝ) * thetaForm x.val.2 (nativeTubeSourceDerivativeEquiv K x v).2 + longTerm) •
        KnotHolonomy.Analysis.SU2AngularConnection.H := by
  let G := nativeRegularGauge K ell x
  let C := KnotHolonomy.Analysis.SU2AngularConnection.H
  let angular := -(ell : ℝ) * thetaForm x.val.2 (nativeTubeSourceDerivativeEquiv K x v).2
  have hG : (((G⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) * (G : Matrix2)) = 1 := by
    change ((G⁻¹ * G : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) = 1
    simp
  have hConj : (G : Matrix2) * C * ((G⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) = C :=
    CompatibleCover.killingGauge_conjugates_H ell x.val.2
  have hTransformed :
      (G : Matrix2) * nativeTubeCoveredMatrix K ν A x v *
        ((G⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) - angular • C =
      (G : Matrix2) * ((angular + longTerm) • C) *
        ((G⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) - angular • C := by
    calc
      _ = longTerm • C := by
        rw [nativeRegularMatrix, manifoldGaugeTransform_apply, nativeRegularGauge_logDerivative] at hReg
        exact hReg
      _ = _ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hConj, ← sub_smul]
        congr 1
        ring
  exact undo_gauge_subtraction _ _ _ _ _ hG hTransformed

run_cmd recordBoundary "SAME_KILLING_GAUGE_INVERTED"

private theorem cover_preimage_at_same_radius (K : Representative) (ν : ℕ) (hν : ν ≠ 0)
    (y : nativeTubeSourceOpen K) (radius : ℝ) (hy : ‖y.val.2‖ < radius) :
    ∃ x : nativeTubeSourceOpen K, ‖x.val.2‖ < radius ∧ nativeTubeSourceCover K ν x = y := by
  obtain ⟨z, hz⟩ := coverMap_surjective hν y.val.2
  have hzNorm : ‖z‖ = ‖y.val.2‖ := (coverMap_norm ν z).symm.trans (congrArg norm hz)
  have hz0 : z ≠ 0 := by
    intro h
    apply y.property.2
    apply norm_eq_zero.mp
    rw [← hzNorm, h, norm_zero]
  let x : nativeTubeSourceOpen K := ⟨(y.val.1, z), by
    constructor
    · change ‖z‖ < tubeRadius K
      rw [hzNorm]
      exact y.property.1
    · exact hz0⟩
  exact ⟨x, hzNorm.trans_lt hy, Subtype.ext (Prod.ext rfl hz)⟩

private theorem cover_tangent_preimage (K : Representative) (ν : ℕ) (hν : ν ≠ 0)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel (nativeTubeSourceCover K ν x)) :
    ∃ u : TangentSpace sourceModel x, mfderiv sourceModel sourceModel (nativeTubeSourceCover K ν) x u = v := by
  let d := nativeTubeSourceDerivativeEquiv K x
  let dy := nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K ν x)
  let w := dy v
  let f := fderiv ℝ (coverMap ν) x.val.2
  have hS : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp (coverMap_fderiv_injective hν x.property.2)
  obtain ⟨u₂, hu₂⟩ := hS w.2
  let u : TangentSpace sourceModel x := d.symm (w.1, u₂)
  have hdu : nativeTubeSourceDerivativeEquiv K x u = (w.1, u₂) := d.apply_symm_apply _
  refine ⟨u, dy.injective ?_⟩
  change dy (mfderiv sourceModel sourceModel (nativeTubeSourceCover K ν) x u) = w
  rw [show dy = nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K ν x) from rfl,
    nativeTubeSourceCover_mfderiv, tubeSourceCover_mfderiv ν x.property.2, hdu]
  exact Prod.ext rfl hu₂

run_cmd recordBoundary "ACTUAL_COVER_POINT_AND_DIFFERENTIAL_ONTO"

private theorem descend_covered_matrix_at_tangent
    (K : Representative) (ν ell : ℕ) (hν : ν ≠ 0) (omega : ℝ)
    (hCompat : (ν : ℝ) * omega = (ell : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (x : nativeTubeSourceOpen K)
    (hCover : ∀ u : TangentSpace sourceModel x,
      nativeTubeCoveredMatrix K ν A x u =
        (-(ell : ℝ) * thetaForm x.val.2 (nativeTubeSourceDerivativeEquiv K x u).2 +
          beta x.val.1 (nativeTubeSourceDerivativeEquiv K x u).1) •
          KnotHolonomy.Analysis.SU2AngularConnection.H)
    (v : TangentSpace sourceModel (nativeTubeSourceCover K ν x)) :
    nativeTubeMatrixPullback K A (nativeTubeSourceCover K ν x) v =
      (-omega * sourceAngularForm (nativeTubeSourceCover K ν x : Source)
        (nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K ν x) v)) •
        KnotHolonomy.Analysis.SU2AngularConnection.H +
      beta (nativeTubeSourceCover K ν x).val.1
        (nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K ν x) v).1 •
        KnotHolonomy.Analysis.SU2AngularConnection.H := by
  obtain ⟨u, hu⟩ := cover_tangent_preimage K ν hν x v
  have hA := hCover u
  rw [nativeTubeCoveredMatrix_eq_iterated, manifoldPullback_apply, hu] at hA
  rw [hA, ← hu, sourceAngularForm_eq_normalTheta, nativeTubeSourceCover_mfderiv,
    tubeSourceCover_mfderiv ν x.property.2, ← add_smul]
  change (-(ell : ℝ) * thetaForm x.val.2 (nativeTubeSourceDerivativeEquiv K x u).2 +
      beta x.val.1 (nativeTubeSourceDerivativeEquiv K x u).1) • KnotHolonomy.Analysis.SU2AngularConnection.H =
    (-omega * thetaForm (coverMap ν x.val.2)
      (fderiv ℝ (coverMap ν) x.val.2 (nativeTubeSourceDerivativeEquiv K x u).2) +
      beta x.val.1 (nativeTubeSourceDerivativeEquiv K x u).1) • KnotHolonomy.Analysis.SU2AngularConnection.H
  rw [coverMap_thetaForm ν x.property.2, ← hCompat]
  congr 1
  ring

run_cmd recordBoundary "SAME_ORIGINAL_ANGULAR_AND_LONGITUDINAL_FORM"

theorem the_same_regular_boundary_coefficients_descend_to_the_original_collar :
  ∀ (K : Representative) (ν ell : ℕ), ν ≠ 0 →
  ∀ (omega : ℝ), (ν : ℝ) * omega = (ell : ℝ) →
  ∀ (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (radius : ℝ), 0 < radius → radius ≤ innerRadius K →
  ∀ (longitude : Source → ℝ),
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ longitude →
    (∀ x : Source, longitude x = longitude (x.1, 0)) →
    (∀ (x : nativeTubeSourceOpen K), ‖x.val.2‖ < radius → ∀ i : Fin 3,
      nativeRegularMatrix K ν ell A.val x (nativeTubeCartesianFrame K x i) =
        if i = 0 then longitude x.val • KnotHolonomy.FullContracts20261013.BoundaryModel.generator else 0) →
    let beta := fun s : Circle =>
      (longitude (s, 0) * tubeLongitudinalSpeed K s) • tubeLongitudeForm s;
    ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2) ∧
    (∀ s : Circle,
      beta s ((tubeLongitudinalSpeed K s)⁻¹ • DiagramReparametrization.angularDirection s) = longitude (s, 0)) ∧
    NativeCollarNormalForm K A.val omega beta radius := by
  intro K ν ell hν omega hCompat A radius _ _ longitude hLongitude hConst hFrame
  let beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
    fun s => (longitude (s, 0) * tubeLongitudinalSpeed K s) • tubeLongitudeForm s
  change ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2) ∧
    (∀ s : Circle,
      beta s ((tubeLongitudinalSpeed K s)⁻¹ • DiagramReparametrization.angularDirection s) =
        longitude (s, 0)) ∧
    NativeCollarNormalForm K A.val omega beta radius
  have hLongitudeBase : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s : Circle => longitude (s, 0)) := by
    exact hLongitude.comp (contMDiff_id.prodMk contMDiff_const)
  have hMul : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  have hBaseSpeed : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun s : Circle => longitude (s, 0) * tubeLongitudinalSpeed K s) :=
    hMul.comp (hLongitudeBase.prodMk_space (tubeLongitudinalSpeed_contMDiff K))
  have hProj : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
      (fun z : TangentBundle (𝓡 1) Circle => z.proj) := contMDiff_proj _
  refine ⟨hMul.comp ((hBaseSpeed.comp hProj).prodMk_space tubeLongitudeForm_contMDiff), ?_, ?_⟩
  · intro s
    change (longitude (s, 0) * tubeLongitudinalSpeed K s) *
      tubeLongitudeForm s ((tubeLongitudinalSpeed K s)⁻¹ • DiagramReparametrization.angularDirection s) =
        longitude (s, 0)
    rw [map_smul, tubeLongitudeForm_angularDirection, smul_eq_mul, mul_one, mul_assoc,
      mul_inv_cancel₀ (tubeLongitudinalSpeed_pos K s).ne', mul_one]
  · intro y hy v
    obtain ⟨x, hx, hxy⟩ := cover_preimage_at_same_radius K ν hν y radius hy
    have hCover (u : TangentSpace sourceModel x) :
        nativeTubeCoveredMatrix K ν A.val x u =
          (-(ell : ℝ) * thetaForm x.val.2 (nativeTubeSourceDerivativeEquiv K x u).2 +
            beta x.val.1 (nativeTubeSourceDerivativeEquiv K x u).1) •
            KnotHolonomy.Analysis.SU2AngularConnection.H :=
      covered_matrix_before_killing_gauge K ν ell A.val x u
        (beta x.val.1 (nativeTubeSourceDerivativeEquiv K x u).1)
        (regular_matrix_from_cartesian K ν ell A.val longitude hConst x (hFrame x hx) u)
    have hDesc := descend_covered_matrix_at_tangent K ν ell hν omega hCompat A.val beta x hCover
    rw [hxy] at hDesc
    exact hDesc v

run_cmd recordBoundary "ORIGINAL_COLLAR_AND_SMOOTH_LONGITUDE"

theorem the_actual_boundary_normal_form_supplies_the_native_diagonal_hessian_gap :
  ∀ (K : Representative) {ν : ℕ} (hν : 0 < (ν : ℝ)) (ell : ℕ) (z₀ : Circle)
    (a b omega : ℝ),
    0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
    max (1 / (b-a)) (1 / boundaryGap a b) < (ν : ℝ) →
    (ν : ℝ) * omega = (ell : ℝ) →
  ∀ (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
    KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm K ν ell A →
  ∀ (α : (p : Complement K) → TangentSpace (𝓡 3) p → ℝ),
    (∀ p v, A.val p v = α p v • KnotHolonomy.Analysis.SU2AngularConnection.H) →
    let T := minimalHessian K hν z₀ A.val A.property.1 A.property.2;
    let L := KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K (ν : ℝ);
    let cartan := referenceStabilizerH K hν z₀;
    T.adjoint = T ∧
    maximalHessian K hν z₀ A.val A.property.1 A.property.2 = T ∧
    IsCompactOperator (nativeGraphValue K hν z₀ A.val A.property.1 A.property.2) ∧
    (∀ u v : L, (u, v) ∈ T.graph ↔ (u, v) ∈ nativeWeakHessianGraph K hν z₀ A.val A.property.1 A.property.2) ∧
    cartan ≠ 0 ∧
    (∃ h : cartan ∈ T.domain, T ⟨cartan, h⟩ = 0) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ u : T.domain,
        (∀ z : T.domain, T z = 0 → inner ℝ (u : L) (z : L) = 0) →
        η * ‖(u : L)‖ ≤ ‖T u‖) ∧
      (∀ cap : ℝ, 0 < cap →
        let δ := min (η / 4) (cap / 2);
        0 < δ ∧ δ < η / 2 ∧ δ < cap) := by
  intro K ν hν ell z₀ a b omega ha hab hb hmem hlarge hCompat A hNF α hDiag
  obtain ⟨radius, hRadius, hInner, longitude, hSmooth, hConst, hFrame⟩ := hNF
  have hn : ν ≠ 0 := by
    intro h
    have : (ν : ℝ) = 0 := by exact_mod_cast h
    exact hν.ne' this
  obtain ⟨hBeta, _, hCollar⟩ :=
    the_same_regular_boundary_coefficients_descend_to_the_original_collar
      K ν ell hn omega hCompat A radius hRadius hInner longitude hSmooth hConst hFrame
  exact NativeDiagonalEndHessianGapAndWeight.the_actual_diagonal_collar_hessian_has_its_native_cartan_mode_and_an_admissible_gap
    K hν z₀ a b omega ha hab hb hmem hlarge A.val A.property.1 A.property.2 α hDiag
    (fun s => (longitude (s, 0) * tubeLongitudinalSpeed K s) • tubeLongitudeForm s)
    hBeta radius hRadius hCollar

run_cmd recordBoundary "ACTUAL_DIAGONAL_HESSIAN_GAP"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
