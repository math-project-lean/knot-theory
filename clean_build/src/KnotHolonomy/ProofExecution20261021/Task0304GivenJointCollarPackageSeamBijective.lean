import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarSeamDifferential

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304GivenJointCollarPackageSeamBijective

open Set Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceJointCollarQuadrant

private theorem real_mvfderiv_one
    {F : ℝ → E4} {v : E4} {a : ℝ} (h : HasDerivAt F v a) :
    mvfderiv 𝓘(ℝ) F a (1 : TangentSpace 𝓘(ℝ) a) = v := by
  rw [mvfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change (1 : ℝ) • v = v
  exact one_smul ℝ v

private theorem interval_mvfderiv_one
    (eps : ℝ) [hpos : Fact (0 < eps)]
    (F : ℝ → E4) (g : ↥(Icc (0 : ℝ) eps) → E4) (v : E4)
    (hface : ∀ t : ↥(Icc (0 : ℝ) eps), g t = F t.val)
    (hder : HasDerivWithinAt F v (Icc 0 eps) 0) :
    mvfderiv (𝓡∂ 1) g ⟨0, le_rfl, hpos.out.le⟩
      (1 : TangentSpace (𝓡∂ 1) (⟨0, le_rfl, hpos.out.le⟩ : Icc (0 : ℝ) eps)) = v := by
  let zero : Icc (0 : ℝ) eps := ⟨0, le_rfl, hpos.out.le⟩
  let rho : ℝ → Icc (0 : ℝ) eps := Set.projIcc 0 eps hpos.out.le
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) eps := ⟨le_rfl, hpos.out.le⟩
  have hrhozero : rho 0 = zero := Set.projIcc_of_mem hpos.out.le hzero
  have hrestrict (t : ℝ) (ht : t ∈ Icc (0 : ℝ) eps) : (g ∘ rho) t = F t := by
    change g (rho t) = F t
    rw [show rho t = ⟨t, ht⟩ from Set.projIcc_of_mem hpos.out.le ht]
    exact hface ⟨t, ht⟩
  have hreal : HasDerivWithinAt (g ∘ rho) v (Icc 0 eps) 0 :=
    hder.congr_of_mem hrestrict hzero
  have hfd := hreal.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc hpos.out 0 hzero)
  have hmv : mvfderivWithin 𝓘(ℝ) (g ∘ rho) (Icc 0 eps) 0
      (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) = v := by
    rw [mvfderivWithin_eq_fderivWithin, hfd]
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  have hbridge :
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E4) (g ∘ rho) (Icc 0 eps) 0) 1 =
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, E4) g zero) 1 :=
    mfderivWithin_comp_projIcc_one
      (E := E4) (H := E4) (I := 𝓘(ℝ, E4)) (M := E4)
      (x := (0 : ℝ)) (y := eps) (f := g) (w := zero)
  have hcanonical :
      mvfderivWithin 𝓘(ℝ) (g ∘ rho) (Icc 0 eps) 0
        (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) =
      mvfderiv (𝓡∂ 1) g zero (1 : TangentSpace (𝓡∂ 1) zero) := by
    change NormedSpace.fromTangentSpace ((g ∘ rho) 0)
      ((mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E4) (g ∘ rho) (Icc 0 eps) 0) 1) =
        NormedSpace.fromTangentSpace (g zero)
          ((mfderiv (𝓡∂ 1) 𝓘(ℝ, E4) g zero) 1)
    rw [show (g ∘ rho) 0 = g zero from congrArg g hrhozero]
    exact congrArg (fun w : TangentSpace 𝓘(ℝ, E4) (g zero) =>
      NormedSpace.fromTangentSpace (g zero) w) hbridge
  exact hcanonical.symm.trans hmv

private theorem swapped_basis_equivalence
    (B : Module.Basis (Fin 4) ℝ E4) (n t a b : E4)
    (hB : (B : Fin 4 → E4) = ![n, t, a, b]) :
  ∃ A : E4 ≃L[ℝ] E4,
    (∀ x : E4, A x = (x 0) • t + (x 1) • n + (x 2) • a + (x 3) • b) ∧
    ∀ i : Fin 4, A (EuclideanSpace.single i 1) = (![t, n, a, b] : Fin 4 → E4) i := by
  classical
  let sigma : Fin 4 ≃ Fin 4 := Equiv.swap (0 : Fin 4) 1
  let C : Module.Basis (Fin 4) ℝ E4 := B.reindex sigma
  let A : E4 ≃L[ℝ] E4 :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).trans C.equivFunL.symm
  have hb (i : Fin 4) : B i = (![n, t, a, b] : Fin 4 → E4) i :=
    congrFun hB i
  have hC (i : Fin 4) : C i = (![t, n, a, b] : Fin 4 → E4) i := by
    fin_cases i
    · simp [C, sigma, Module.Basis.reindex_apply, hb]
    · simp [C, sigma, Module.Basis.reindex_apply, hb]
    · have hs2 : (Equiv.swap (0 : Fin 4) 1) (2 : Fin 4) = 2 := by decide
      simp [C, sigma, Module.Basis.reindex_apply, hb, hs2]
    · have hs3 : (Equiv.swap (0 : Fin 4) 1) (3 : Fin 4) = 3 := by decide
      simp [C, sigma, Module.Basis.reindex_apply, hb, hs3]
  have hAcoeff (x : E4) :
      A x = (x 0) • t + (x 1) • n + (x 2) • a + (x 3) • b := by
    change C.equivFun.symm (fun i : Fin 4 => x i) = _
    rw [C.equivFun_symm_apply]
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp [hC, add_assoc]
  refine ⟨A, hAcoeff, ?_⟩
  intro i
  rw [hAcoeff]
  fin_cases i <;> simp [EuclideanSpace.single]

private theorem four_images_surjective
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
    [Module ℝ V] [ContinuousSMul ℝ V]
    (d : V →L[ℝ] E4) (v0 v1 v2 v3 : V)
    (B : Module.Basis (Fin 4) ℝ E4) (n t a b : E4)
    (hB : (B : Fin 4 → E4) = ![n, t, a, b])
    (h0 : d v0 = t) (h1 : d v1 = n) (h2 : d v2 = a) (h3 : d v3 = b) :
    Function.Surjective d := by
  obtain ⟨A, hA, _⟩ := swapped_basis_equivalence B n t a b hB
  let K : E4 →L[ℝ] V :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight v0 +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight v1 +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight v2 +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight v3
  have hDK (x : E4) : d (K x) = A x := by
    change d ((x 0) • v0 + (x 1) • v1 + (x 2) • v2 + (x 3) • v3) = A x
    rw [hA x]
    simp only [map_add, map_smul, h0, h1, h2, h3]
  intro y
  exact ⟨K (A.symm y), (hDK (A.symm y)).trans (A.apply_symm_apply y)⟩

private theorem native_bijective_of_surjective
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (p : M) (d : TangentSpace I p →L[ℝ] E4)
    (hdim : Module.finrank ℝ E = 4) (hs : Function.Surjective d) :
    Function.Bijective d := by
  let eM := (tangentSpaceCastModel I p).toLinearEquiv
  let _ : Module.Finite ℝ (TangentSpace I p) := Module.Finite.equiv eM.symm
  have hE4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hdimT : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E4 :=
    eM.finrank_eq.trans (hdim.trans hE4.symm)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := d.toLinearMap) hdimT).2 hs, hs⟩

theorem given_joint_collar_package_seam_bijective
    (epsF epsS : ℝ) [hposF : Fact (0 < epsF)] [hposS : Fact (0 < epsS)]
    (CF CS : Circle → ℝ → E4) (q N AF AS : Circle → E4)
    (B : Circle → Module.Basis (Fin 4) ℝ E4) :
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  let zeroF : IF := ⟨0, le_rfl, hposF.out.le⟩
  let zeroS : IS := ⟨0, le_rfl, hposS.out.le⟩
  let JD := (𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
  let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
    CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
  ContMDiff JD 𝓘(ℝ, E4) ∞ J →
  (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) →
  (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) →
  (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) →
  (∀ z : Circle,
    HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
    HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) →
  (∀ z : Circle, (B z : Fin 4 → E4) =
    ![N z, deriv (fun r : ℝ => q (z * Circle.exp r)) 0, AF z, AS z]) →
  ∀ z : Circle,
    Function.Bijective (mfderiv JD 𝓘(ℝ, E4) J (z, (0, (zeroF, zeroS)))) := by
  classical
  intro IF IS zeroF zeroS JD J hJ hfaceF hfaceS hseam hend hcols z
  let M := ℝ × (ℝ × (IF × IS))
  let IM := (𝓘(ℝ)).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
  let a0 : M := (0, (0, (zeroF, zeroS)))
  let Fz : M → E4 := fun a => J (z * Circle.exp a.1, a.2)
  let D := mvfderiv IM Fz a0
  let vr : TangentSpace IM a0 :=
    mfderiv 𝓘(ℝ) IM (fun r : ℝ => ((r, (0, (zeroF, zeroS))) : M)) 0
      (1 : TangentSpace 𝓘(ℝ) (0 : ℝ))
  let vu : TangentSpace IM a0 :=
    mfderiv 𝓘(ℝ) IM (fun u : ℝ => ((0, (u, (zeroF, zeroS))) : M)) 0
      (1 : TangentSpace 𝓘(ℝ) (0 : ℝ))
  let vF : TangentSpace IM a0 :=
    mfderiv (𝓡∂ 1) IM (fun t : IF => ((0, (0, (t, zeroS))) : M)) zeroF
      (1 : TangentSpace (𝓡∂ 1) zeroF)
  let vS : TangentSpace IM a0 :=
    mfderiv (𝓡∂ 1) IM (fun t : IS => ((0, (0, (zeroF, t))) : M)) zeroS
      (1 : TangentSpace (𝓡∂ 1) zeroS)
  let Tz := deriv (fun r : ℝ => q (z * Circle.exp r)) 0
  let clock : M → Circle × (ℝ × (IF × IS)) := fun a => (z * Circle.exp a.1, a.2)
  have hr : ContMDiff IM 𝓘(ℝ) ∞ (fun a : M => a.1) := contMDiff_fst
  have ht : ContMDiff IM ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))) ∞
      (fun a : M => a.2) := contMDiff_snd
  have hexp : ContMDiff IM (𝓡 1) ∞ (fun a : M => Circle.exp a.1) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞) (M := M) (M' := ℝ) (M'' := Circle)
      (I := IM) (I' := 𝓘(ℝ)) (I'' := 𝓡 1)
      (f := fun a : M => a.1) (g := Circle.exp) contMDiff_circleExp hr
  have hangle : ContMDiff IM (𝓡 1) ∞ (fun a : M => z * Circle.exp a.1) :=
    (contMDiff_const : ContMDiff IM (𝓡 1) ∞ (fun _ : M => z)).mul hexp
  have hclock : ContMDiff IM JD ∞ clock := hangle.prodMk ht
  have hFzC : ContMDiff IM 𝓘(ℝ, E4) ∞ Fz :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞)
      (M := M) (M' := Circle × (ℝ × (IF × IS))) (M'' := E4)
      (I := IM) (I' := JD) (I'' := 𝓘(ℝ, E4))
      (f := clock) (g := J) hJ hclock
  have hFz : MDifferentiableAt IM 𝓘(ℝ, E4) Fz a0 :=
    hFzC.mdifferentiableAt (by simp)
  let kr : ℝ → M := fun r => (r, (0, (zeroF, zeroS)))
  let ku : ℝ → M := fun u => (0, (u, (zeroF, zeroS)))
  let kF : IF → M := fun t => (0, (0, (t, zeroS)))
  let kS : IS → M := fun t => (0, (0, (zeroF, t)))
  have hkr : ContMDiff 𝓘(ℝ) IM ∞ kr := contMDiff_id.prodMk contMDiff_const
  have hku : ContMDiff 𝓘(ℝ) IM ∞ ku :=
    contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)
  have hkF : ContMDiff (𝓡∂ 1) IM ∞ kF :=
    contMDiff_const.prodMk (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const))
  have hkS : ContMDiff (𝓡∂ 1) IM ∞ kS :=
    contMDiff_const.prodMk (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
  have hkrD : MDifferentiableAt 𝓘(ℝ) IM kr 0 := hkr.mdifferentiableAt (by simp)
  have hkuD : MDifferentiableAt 𝓘(ℝ) IM ku 0 := hku.mdifferentiableAt (by simp)
  have hkFD : MDifferentiableAt (𝓡∂ 1) IM kF zeroF := hkF.mdifferentiableAt (by simp)
  have hkSD : MDifferentiableAt (𝓡∂ 1) IM kS zeroS := hkS.mdifferentiableAt (by simp)
  have hrEq : (Fz ∘ kr) = (fun r : ℝ => q (z * Circle.exp r)) := by
    funext r
    exact hseam (z * Circle.exp r)
  have hrC : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E4) ∞ (Fz ∘ kr) :=
    ContMDiff.comp (𝕜 := ℝ) (n := ∞) (M := ℝ) (M' := M) (M'' := E4)
      (I := 𝓘(ℝ)) (I' := IM) (I'' := 𝓘(ℝ, E4))
      (f := kr) (g := Fz) hFzC hkr
  have hrDiff : DifferentiableAt ℝ (Fz ∘ kr) 0 :=
    (hrC.mdifferentiableAt (by simp)).differentiableAt
  have hrDer : HasDerivAt (Fz ∘ kr) Tz 0 := by
    rw [hrEq] at hrDiff ⊢
    exact hrDiff.hasDerivAt
  have hR : D vr = Tz := by
    change mvfderiv IM Fz a0 ((mfderiv 𝓘(ℝ) IM kr 0) 1) = Tz
    rw [← mvfderiv_comp_apply_of_eq (I := IM) (I' := 𝓘(ℝ))
      (f := kr) (g := Fz) (x := (0 : ℝ)) hFz hkrD rfl 1]
    exact real_mvfderiv_one hrDer
  have hCF0 : CF z 0 = q z := (hfaceF z zeroF).symm.trans (hseam z)
  have hCS0 : CS z 0 = q z := (hfaceS z zeroS).symm.trans (hseam z)
  have huEq : (Fz ∘ ku) = (fun u : ℝ => q z + u • N z) := by
    funext u
    change CF (z * Circle.exp 0) 0 + CS (z * Circle.exp 0) 0 -
      q (z * Circle.exp 0) + u • N (z * Circle.exp 0) = _
    simp only [Circle.exp_zero, mul_one, hCF0, hCS0, add_sub_cancel_right]
  have huDer : HasDerivAt (Fz ∘ ku) (N z) 0 := by
    rw [huEq]
    have H :=
      (hasDerivAt_const (0 : ℝ) (q z)).add ((hasDerivAt_id (0 : ℝ)).smul_const (N z))
    change HasDerivAt (fun u : ℝ => q z + u • N z)
      ((0 : E4) + (1 : ℝ) • N z) (0 : ℝ) at H
    simpa only [zero_add, one_smul] using H
  have hU : D vu = N z := by
    change mvfderiv IM Fz a0 ((mfderiv 𝓘(ℝ) IM ku 0) 1) = N z
    rw [← mvfderiv_comp_apply_of_eq (I := IM) (I' := 𝓘(ℝ))
      (f := ku) (g := Fz) (x := (0 : ℝ)) hFz hkuD rfl 1]
    exact real_mvfderiv_one huDer
  have hFFace : ∀ t : IF, (Fz ∘ kF) t = CF z t.val := by
    intro t
    change J (z * Circle.exp 0, (0, (t, zeroS))) = CF z t.val
    simpa only [Circle.exp_zero, mul_one] using hfaceF z t
  have hSFace : ∀ t : IS, (Fz ∘ kS) t = CS z t.val := by
    intro t
    change J (z * Circle.exp 0, (0, (zeroF, t))) = CS z t.val
    simpa only [Circle.exp_zero, mul_one] using hfaceS z t
  have hF : D vF = AF z := by
    change mvfderiv IM Fz a0 ((mfderiv (𝓡∂ 1) IM kF zeroF) 1) = AF z
    rw [← mvfderiv_comp_apply_of_eq (I := IM) (I' := 𝓡∂ 1)
      (f := kF) (g := Fz) (x := zeroF) hFz hkFD rfl 1]
    exact interval_mvfderiv_one epsF (CF z) (Fz ∘ kF) (AF z) hFFace (hend z).1
  have hS : D vS = AS z := by
    change mvfderiv IM Fz a0 ((mfderiv (𝓡∂ 1) IM kS zeroS) 1) = AS z
    rw [← mvfderiv_comp_apply_of_eq (I := IM) (I' := 𝓡∂ 1)
      (f := kS) (g := Fz) (x := zeroS) hFz hkSD rfl 1]
    exact interval_mvfderiv_one epsS (CS z) (Fz ∘ kS) (AS z) hSFace (hend z).2
  have hb : (B z : Fin 4 → E4) = ![N z, Tz, AF z, AS z] := hcols z
  have hsurD : Function.Surjective D :=
    four_images_surjective D vr vu vF vS (B z) (N z) Tz (AF z) (AS z) hb hR hU hF hS
  let j0 : Circle × (ℝ × (IF × IS)) := (z, (0, (zeroF, zeroS)))
  have hclock0 : clock a0 = j0 := by
    change (z * Circle.exp 0, (0, (zeroF, zeroS))) = (z, (0, (zeroF, zeroS)))
    simp only [Circle.exp_zero, mul_one]
  have hJMD : MDifferentiableAt JD 𝓘(ℝ, E4) J j0 := hJ.mdifferentiableAt (by simp)
  have hclockMD : MDifferentiableAt IM JD clock a0 := hclock.mdifferentiableAt (by simp)
  have hchain : D = (mvfderiv JD J j0).comp (mfderiv IM JD clock a0) := by
    apply ContinuousLinearMap.ext
    intro a
    have hvalue : mvfderiv IM (J ∘ clock) a0 a =
        mvfderiv JD J j0 ((mfderiv IM JD clock a0) a) :=
      mvfderiv_comp_apply_of_eq (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 1) ×
          (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
        (E' := ℝ × (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
        (M := Circle × (ℝ × (IF × IS))) (M' := M) (F := E4)
        (I := JD) (I' := IM) (f := clock) (g := J) (x := a0) (y := j0)
        hJMD hclockMD hclock0 a
    change mvfderiv IM (J ∘ clock) a0 a =
      mvfderiv JD J j0 ((mfderiv IM JD clock a0) a)
    exact hvalue
  have hsurJ : Function.Surjective (mvfderiv JD J j0) := by
    intro y
    obtain ⟨a, ha⟩ := hsurD y
    refine ⟨(mfderiv IM JD clock a0) a, ?_⟩
    have h := congrArg (fun d : TangentSpace IM a0 →L[ℝ] E4 => d a) hchain
    change D a = (mvfderiv JD J j0) ((mfderiv IM JD clock a0) a) at h
    exact h.symm.trans ha
  have hdimJ : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 1) ×
        (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) = 4 := by
    simp only [Module.finrank_prod, CommSemiring.finrank_self, finrank_euclideanSpace_fin]
  have hbijJ : Function.Bijective (mvfderiv JD J j0) :=
    native_bijective_of_surjective JD j0 (mvfderiv JD J j0) hdimJ hsurJ
  -- Here hbijJ is the SAME given-package mvfderiv bijection, and
  -- j0 := (z, (0, (zeroF, zeroS))) is the SAME native basepoint.
  let C : TangentSpace 𝓘(ℝ, E4) (J j0) ≃L[ℝ] E4 :=
    NormedSpace.fromTangentSpace (J j0)
  constructor
  · intro x y hxy
    apply hbijJ.1
    change C ((mfderiv JD 𝓘(ℝ, E4) J j0) x) =
      C ((mfderiv JD 𝓘(ℝ, E4) J j0) y)
    exact congrArg C hxy
  · intro y
    obtain ⟨x, hx⟩ := hbijJ.2 (C y)
    refine ⟨x, C.injective ?_⟩
    change C ((mfderiv JD 𝓘(ℝ, E4) J j0) x) = C y at hx
    exact hx

end KnotHolonomy.ProofExecution20261021.Task0304GivenJointCollarPackageSeamBijective
