import KnotHolonomy.FullContracts20261013.BoundaryModel
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrameRegularity
import KnotHolonomy.Family.KnotTubeMap

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.Dots.SharedGeometry
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.NativeMeridianArgumentOriginalBoundaryCollar

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B703:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5c4bafb9a648_B703_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false

private theorem imaginary_log_scaled_product (r dr : ℝ) (p q dp dq : ℂ)
    (hr : r ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ((r • (p * q))⁻¹ * (r • (p * dq + q * dp) + dr • (p * q))).im =
      (q⁻¹ * dq).im + (p⁻¹ * dp).im := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h :
      (r • (p * q))⁻¹ * (r • (p * dq + q * dp) + dr • (p * q)) =
        (q⁻¹ * dq + p⁻¹ * dp) + ((dr / r : ℝ) : ℂ) := by
    change (((r : ℂ) * (p * q))⁻¹ *
      ((r : ℂ) * (p * dq + q * dp) + (dr : ℂ) * (p * q))) = _
    rw [Complex.ofReal_div]
    field_simp [hrC, hp, hq]
  rw [h, Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_im]

private theorem scaled_phase_normal_derivative
    (rho : E2 → ℝ) (hRho : ContDiff ℝ ∞ rho)
    (phase : Circle → ℂ) (hPhase : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ phase)
    (N : E2 →L[ℝ] ℂ) (x : Source) (w : TangentSpace sourceModel x) :
    mvfderiv sourceModel (fun y : Source => rho y.2 • (phase y.1 * N y.2)) x w =
      rho x.2 • (phase x.1 * N w.2 + N x.2 * mvfderiv (𝓡 1) phase x.1 w.1) +
        (fderiv ℝ rho x.2 w.2) • (phase x.1 * N x.2) := by
  let P : Source → ℂ := phase ∘ Prod.fst
  let Q : Source → ℂ := N ∘ Prod.snd
  let S : Source → ℝ := rho ∘ Prod.snd
  have hP : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) P x :=
    (hPhase.mdifferentiable (by simp) x.1).comp x mdifferentiableAt_fst
  have hQ : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) Q x :=
    N.differentiableAt.mdifferentiableAt.comp x mdifferentiableAt_snd
  have hS : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) S x :=
    ((hRho.differentiable (by simp)) x.2).mdifferentiableAt.comp x mdifferentiableAt_snd
  have hdP : mvfderiv sourceModel P x w = mvfderiv (𝓡 1) phase x.1 w.1 := by
    unfold P
    rw [mvfderiv_comp x (hPhase.mdifferentiable (by simp) x.1) mdifferentiableAt_fst, mfderiv_fst]
    rfl
  have hdQ : mvfderiv sourceModel Q x w = N w.2 := by
    unfold Q
    rw [mvfderiv_comp x N.differentiableAt.mdifferentiableAt mdifferentiableAt_snd,
      mvfderiv_eq_fderiv, N.fderiv, mfderiv_snd]
    rfl
  have hdS : mvfderiv sourceModel S x w = fderiv ℝ rho x.2 w.2 := by
    unfold S
    rw [mvfderiv_comp x ((hRho.differentiable (by simp)) x.2).mdifferentiableAt
      mdifferentiableAt_snd, mvfderiv_eq_fderiv, mfderiv_snd]
    rfl
  have hdPQ : mvfderiv sourceModel (P * Q) x w =
      phase x.1 * N w.2 + N x.2 * mvfderiv (𝓡 1) phase x.1 w.1 := by
    have h := (hP.hasMFDerivAt.mul hQ.hasMFDerivAt).mfderiv
    change mvfderiv sourceModel (P * Q) x =
      P x • mvfderiv sourceModel Q x + Q x • mvfderiv sourceModel P x at h
    rw [h, add_apply, smul_apply,
      smul_apply, hdQ, hdP]
    rfl
  change mvfderiv sourceModel (S • (P * Q)) x w = _
  rw [mvfderiv_smul hS (hP.mul hQ), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, hdPQ, hdS]
  rfl

private def phaseCovector (phase : Circle → ℂ) (omega : ℝ) (s : Circle) :
    TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  (-omega) • (Complex.imCLM.comp
    ((ContinuousLinearMap.mul ℝ ℂ (phase s)⁻¹).comp (mvfderiv (𝓡 1) phase s)))

private theorem phaseCovector_contMDiff (phase : Circle → ℂ) (omega : ℝ)
    (hPhase : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ phase) (hNonzero : ∀ s, phase s ≠ 0) :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => phaseCovector phase omega z.proj z.2) := by
  have hInv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun s => (phase s)⁻¹) :=
    by
      intro s
      have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (phase s) :=
        contDiffAt_id.inv (hNonzero s)
      exact hi.contMDiffAt.comp s (hPhase s)
  have hProj : ContMDiff (𝓡 1).tangent (𝓡 1) ∞
      (fun z : TangentBundle (𝓡 1) Circle => z.proj) := contMDiff_proj _
  have hDeriv : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℂ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => mvfderiv (𝓡 1) phase z.proj z.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp
      (hPhase.contMDiff_tangentMap (by simp))
  have hMul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞
      (fun p : ℂ × ℂ => p.1 * p.2) := (contDiff_fst.mul contDiff_snd).contMDiff
  have hIm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun w : ℂ => (-omega) • Complex.imCLM w) :=
    (Complex.imCLM.contDiff.const_smul (-omega)).contMDiff
  exact hIm.comp (hMul.comp ((hInv.comp hProj).prodMk_space hDeriv))

run_cmd recordBoundary "REAL_SCALE_CANCELS_AND_PHASE_COVECTOR_IS_SMOOTH"

private theorem native_collar_of_meridian_argument
    (K : Representative) (zeta : S3 → ℂ) (phase : Circle → ℂ) (omega : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hZeta : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ zeta)
    (hPhase : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ phase)
    (hPhaseNonzero : ∀ s, phase s ≠ 0)
    (hTube : ∀ (s : Circle) (v : E2), zeta (tubeMap K (s, v)) =
      scale v • (phase s * normalComplexCLM v))
    (hA : ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      A p v = (-omega * ((zeta p.val)⁻¹ *
        mvfderiv (𝓡 3) (fun x : Complement K => zeta x.val) p v).im) •
          KnotHolonomy.Analysis.SU2AngularConnection.H) :
    NativeCollarNormalForm K A omega (phaseCovector phase omega) (innerRadius K) := by
  intro x _ v
  let f : Complement K → ℂ := fun p => zeta p.val
  let F : Source → ℂ := fun y => scale y.2 • (phase y.1 * normalComplexCLM y.2)
  let w := nativeTubeSourceDerivativeEquiv K x v
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f := hZeta.comp contMDiff_subtype_val
  have hF : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ) F (x : Source) := by
    have hs : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ)
        (scale ∘ (Prod.snd : Source → E2)) (x : Source) :=
      ((scale_contDiff.differentiable (by simp)) x.val.2).mdifferentiableAt.comp
        (x : Source) mdifferentiableAt_snd
    have hp : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ)
        (phase ∘ (Prod.fst : Source → Circle)) (x : Source) :=
      (hPhase.mdifferentiable (by simp) x.val.1).comp (x : Source) mdifferentiableAt_fst
    have hn : MDifferentiableAt sourceModel 𝓘(ℝ, ℂ)
        (normalComplexCLM ∘ (Prod.snd : Source → E2)) (x : Source) :=
      normalComplexCLM.differentiableAt.mdifferentiableAt.comp (x : Source) mdifferentiableAt_snd
    exact hs.smul (hp.mul hn)
  have hFun : f ∘ nativeTubeParam K = F ∘ (fun y : nativeTubeSourceOpen K => (y : Source)) := by
    funext y
    exact hTube y.val.1 y.val.2
  have hParam :
      mvfderiv (𝓡 3) f (nativeTubeParam K x)
          (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x v) =
        mvfderiv sourceModel F (x : Source) w := by
    rw [← nativeTubeParam_mvfderiv K f x (hf.mdifferentiable (by simp) _), hFun]
    exact mvfderiv_comp_apply x hF ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x) v
  have hVal : zeta (nativeTubeParam K x).val = scale x.val.2 • (phase x.val.1 * normalComplexCLM x.val.2) :=
    hTube x.val.1 x.val.2
  have hLog := imaginary_log_scaled_product (scale x.val.2) (fderiv ℝ scale x.val.2 w.2)
    (phase x.val.1) (normalComplexCLM x.val.2) (mvfderiv (𝓡 1) phase x.val.1 w.1)
    (normalComplexCLM w.2) (scale_pos x.val.2).ne' (hPhaseNonzero x.val.1)
    (normalComplex_ne_zero x.property.2)
  have hD := scaled_phase_normal_derivative scale scale_contDiff phase hPhase normalComplexCLM (x : Source) w
  change A (nativeTubeParam K x) (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x v) =
    (-omega * sourceAngularForm (x : Source) w) • KnotHolonomy.Analysis.SU2AngularConnection.H +
      phaseCovector phase omega x.val.1 w.1 • KnotHolonomy.Analysis.SU2AngularConnection.H
  rw [hA, hVal, hParam, hD, hLog, sourceAngularForm_eq_normalTheta, ← add_smul]
  apply congrArg (fun c : ℝ => c • KnotHolonomy.Analysis.SU2AngularConnection.H)
  change (-omega) * (((normalComplexCLM x.val.2)⁻¹ * normalComplexCLM w.2).im +
      ((phase x.val.1)⁻¹ * mvfderiv (𝓡 1) phase x.val.1 w.1).im) =
    (-omega) * ((normalComplexCLM x.val.2)⁻¹ * normalComplexCLM w.2).im +
      (-omega) * ((phase x.val.1)⁻¹ * mvfderiv (𝓡 1) phase x.val.1 w.1).im
  ring

run_cmd recordBoundary "ORIGINAL_COLLAR_LOGARITHMIC_DERIVATIVE"

private def actualLongitude (K : Representative) (phase : Circle → ℂ) (omega : ℝ)
    (x : Source) : ℝ :=
  phaseCovector phase omega x.1
    ((tubeLongitudinalSpeed K x.1)⁻¹ • DiagramReparametrization.angularDirection x.1)

private theorem native_longitude_contMDiff
    (K : Representative) (phase : Circle → ℂ) (omega : ℝ)
    (hBeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => phaseCovector phase omega z.proj z.2)) :
    ContMDiff sourceModel 𝓘(ℝ, ℝ) ∞ (actualLongitude K phase omega) := by
  have hSpeed : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => (tubeLongitudinalSpeed K s)⁻¹) :=
    (tubeLongitudinalSpeed_contMDiff K).inv₀ (fun s => (tubeLongitudinalSpeed_pos K s).ne')
  have hDirection : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun s : Circle =>
        (⟨s, (tubeLongitudinalSpeed K s)⁻¹ • DiagramReparametrization.angularDirection s⟩ :
          TangentBundle (𝓡 1) Circle)) :=
    hSpeed.smul_section tubeAngularDirection_contMDiff
  exact (hBeta.comp hDirection).comp contMDiff_fst

private theorem matrix_from_fin_three_values
    (value : Fin 3 → ℝ) (longitudinal : ℝ) (M J : Matrix2) (hM : M = J)
    (h₀ : value 0 = longitudinal) (h₁ : value 1 = 0) (h₂ : value 2 = 0)
    (i : Fin 3) : value i • M = if i = 0 then longitudinal • J else 0 := by
  subst J
  fin_cases i
  · change value 0 • M = _
    rw [h₀]
    simp
  · change value 1 • M = _
    rw [h₁]
    simp
  · change value 2 • M = _
    rw [h₂]
    simp

set_option maxHeartbeats 600000 in
private theorem compatible_boundary_from_collar
    (K : Representative) (phase : Circle → ℂ) (omega : ℝ)
    (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K)
    (hCollar : NativeCollarNormalForm K A.val omega (phaseCovector phase omega) (innerRadius K))
    (ν ell : ℕ) (hCompat : (ν : ℝ) * omega = (ell : ℝ))
    (x : nativeTubeSourceOpen K) (hx : ‖x.val.2‖ < innerRadius K) (i : Fin 3) :
    nativeRegularMatrix K ν ell A.val x (nativeTubeCartesianFrame K x i) =
      if i = 0 then actualLongitude K phase omega x.val •
        KnotHolonomy.FullContracts20261013.BoundaryModel.generator else 0 := by
  rw [nativeRegularMatrix_collar_compatible K ν ell A.val omega hCompat
    (phaseCovector phase omega) (innerRadius K) hCollar x hx]
  let d := nativeTubeSourceDerivativeEquiv K x
  have hd₀ : d (nativeTubeCartesianFrame K x 0) =
      ((tubeLongitudinalSpeed K x.val.1)⁻¹ • DiagramReparametrization.angularDirection x.val.1, 0) := by
    rw [nativeTubeCartesianFrame_longitude, nativeTubeSourceConeFrame]
    exact d.apply_symm_apply _
  have hd₁ : d (nativeTubeCartesianFrame K x 1) = (0, EuclideanSpace.single 0 1) := by
    change d (d.symm (0, EuclideanSpace.single 0 1)) = _
    exact d.apply_symm_apply _
  have hd₂ : d (nativeTubeCartesianFrame K x 2) = (0, EuclideanSpace.single 1 1) := by
    change d (d.symm (0, EuclideanSpace.single 1 1)) = _
    exact d.apply_symm_apply _
  let evaluate : TangentSpace sourceModel (x : Source) → ℝ :=
    fun w => phaseCovector phase omega x.val.1 w.1
  let value (j : Fin 3) := evaluate (d (nativeTubeCartesianFrame K x j))
  have h₀ : value 0 = actualLongitude K phase omega x.val :=
    congrArg evaluate hd₀
  have h₁ : value 1 = 0 :=
    (congrArg evaluate hd₁).trans (map_zero (phaseCovector phase omega x.val.1))
  have h₂ : value 2 = 0 :=
    (congrArg evaluate hd₂).trans (map_zero (phaseCovector phase omega x.val.1))
  exact matrix_from_fin_three_values value (actualLongitude K phase omega x.val)
    KnotHolonomy.Analysis.SU2AngularConnection.H
    KnotHolonomy.FullContracts20261013.BoundaryModel.generator rfl h₀ h₁ h₂ i

run_cmd recordBoundary "SAME_COMPATIBLE_CARTESIAN_NORMAL_FORM"

theorem the_same_meridian_argument_has_the_original_native_and_compatible_boundary_forms :
  ∀ (K : Representative) (zeta : S3 → ℂ) (phase : Circle → ℂ),
    ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ zeta →
    ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ phase →
    (∀ s : Circle, phase s ≠ 0) →
    (∀ p : Complement K, zeta p.val ≠ 0) →
    (∀ (s : Circle) (v : E2), zeta (tubeMap K (s,v)) =
      scale v • (phase s * normalComplexCLM v)) →
  ∀ (omega : ℝ) (A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
    (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      A.val p v = (-omega * ((zeta p.val)⁻¹ *
        mvfderiv (𝓡 3) (fun x : Complement K => zeta x.val) p v).im) •
          KnotHolonomy.Analysis.SU2AngularConnection.H) →
    let beta := fun s : Circle => (-omega) •
      (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (phase s)⁻¹).comp (mvfderiv (𝓡 1) phase s)));
    let longitude := fun x : Source => beta x.1
      ((tubeLongitudinalSpeed K x.1)⁻¹ • DiagramReparametrization.angularDirection x.1);
    ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2) ∧
    NativeCollarNormalForm K A.val omega beta (innerRadius K) ∧
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ longitude ∧
    (∀ (ν ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
      (∀ (x : nativeTubeSourceOpen K), ‖x.val.2‖ < innerRadius K → ∀ i : Fin 3,
        nativeRegularMatrix K ν ell A.val x (nativeTubeCartesianFrame K x i) =
          if i = 0 then longitude x.val • KnotHolonomy.FullContracts20261013.BoundaryModel.generator else 0) ∧
      KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm K ν ell A) := by
  intro K zeta phase hZeta hPhase hNonzero _ hTube omega A hA
  change ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => phaseCovector phase omega z.proj z.2) ∧
    NativeCollarNormalForm K A.val omega (phaseCovector phase omega) (innerRadius K) ∧
    ContMDiff sourceModel 𝓘(ℝ, ℝ) ∞ (actualLongitude K phase omega) ∧ _
  have hBeta := phaseCovector_contMDiff phase omega hPhase hNonzero
  have hCollar := native_collar_of_meridian_argument K zeta phase omega A.val hZeta hPhase hNonzero hTube hA
  have hLongitude := native_longitude_contMDiff K phase omega hBeta
  refine ⟨hBeta, hCollar, hLongitude, ?_⟩
  intro ν ell hCompat
  have hFrame := compatible_boundary_from_collar K phase omega A hCollar ν ell hCompat
  refine ⟨hFrame, ?_⟩
  exact ⟨innerRadius K, innerRadius_pos K, le_rfl, actualLongitude K phase omega, hLongitude,
    (fun _ => rfl), hFrame⟩

run_cmd recordBoundary "ORIGINAL_COLLAR_AND_COMPATIBLE_BOUNDARY_MODE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeMeridianArgumentOriginalBoundaryCollar
