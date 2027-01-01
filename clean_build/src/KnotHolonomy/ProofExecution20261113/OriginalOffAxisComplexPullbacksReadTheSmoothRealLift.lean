import KnotHolonomy.ProofExecution20261113.OriginalSmoothRealTwoFormsHaveTheirComplexChartPullbacks

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology Function Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306 SC01
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalSmoothRealTwoFormsHaveTheirComplexChartPullbacks

namespace KnotHolonomy.ProofExecution20261113.OriginalOffAxisComplexPullbacksReadTheSmoothRealLift

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/- The ambient inclusion has the identity derivative in induced charts.
   The proof uses the chart inverse only on the true open target. -/
private theorem inclusion_derivative
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (U : TopologicalSpace.Opens M) (q : U) :
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q =
      ContinuousLinearMap.id ℝ (Model 4) := by
  have hd := (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := U)).mdifferentiableAt
    (x := q) (by simp)
  rw [hd.mfderiv_abuse]
  have he : writtenInExtChartAt (𝓡 4) (𝓡 4) q (Subtype.val : U → M) =ᶠ[
      𝓝 (extChartAt (𝓡 4) q q)] (id : Model 4 → Model 4) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 4) q] with x hx
    exact (extChartAt (𝓡 4) q).right_inv hx
  simpa only [ModelWithCorners.range_eq_univ, fderivWithin_univ, fderiv_id]
    using (he.fderiv_eq (𝕜 := ℝ))

private theorem inclusion_inverse (q : ASDGeometry.Complement G) (v : Model 4) :
    ASDGeometry.inclusionDerivativeInverse G q v = v := by
  let charts := G.ambientCharts
  have h : mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q =
      ContinuousLinearMap.id ℝ (Model 4) := inclusion_derivative G.complementOpen q
  simp only [ASDGeometry.inclusionDerivativeInverse, h]
  exact congrArg (fun T : Model 4 →L[ℝ] Model 4 => T v)
    (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 4))

/- A germ in the ambient space suffices to recover both smoothness
   and the derivative of a map into the complement. -/
private theorem ambient_germ (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ (g : Model 4 → Completion.Ambient d)
      (f : Model 4 → ASDGeometry.Complement G) (x : Model 4),
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ g x →
      (fun y => (f y).val) =ᶠ[𝓝 x] g →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧
      mfderiv (𝓡 4) (𝓡 4) f x = mfderiv (𝓡 4) (𝓡 4) g x := by
  let charts := G.ambientCharts
  intro g f x hg he
  let ι : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x :=
    (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 4) (I' := 𝓡 4)
      G.complementOpen f x).mp (hg.congr_of_eventuallyEq he)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) ι (f x) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).mdifferentiableAt
      (x := f x) (by simp)
  have hv : mfderiv (𝓡 4) (𝓡 4) ι (f x) = ContinuousLinearMap.id ℝ (Model 4) :=
    inclusion_derivative G.complementOpen (f x)
  have hc := mfderiv_comp x hi (hf.mdifferentiableAt (by simp))
  rw [hv] at hc
  exact ⟨hf, hc.symm.trans (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4))⟩

private theorem ordinary_chart (G : Completion.Geometry d) :
    letI := G.ambientCharts
    ∀ (b : Completion.Ambient d) (L : Model 4 ≃L[ℝ] Model 4)
      (f : Model 4 → ASDGeometry.Complement G) (x : Model 4),
      L x ∈ (chartAt (Model 4) b).target →
      (fun y => (f y).val) =ᶠ[𝓝 x] (chartAt (Model 4) b).symm ∘ L →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x := by
  let charts := G.ambientCharts
  intro b L f x hx he
  let manifold := G.ambientManifold
  let c := chartAt (Model 4) b
  have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hg := (hc.contMDiffAt (c.open_target.mem_nhds hx)).comp x
    (L.contDiff.contDiffAt.contMDiffAt)
  exact (ambient_germ G _ f x hg he).1

/- The radius-preserving normal cover is needed only away from the axis.
   If its argument is zero the two final coordinates vanish, placing the
   image on the surface and contradicting membership in the complement. -/
private theorem nonzero_normal (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource ν C) : ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hz
  apply z.property.2
  apply (C.surface_iff _ z.property.1).mpr
  have h0 : NormalCone.coverMap ν 0 = 0 := by simp [NormalCone.coverMap]
  simp only [ASDGeometry.normalUniformizingCoordinates, hz, h0, map_zero, add_zero]
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply]

private theorem in_cover (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (L : Model 4 ≃L[ℝ] Model 4) (f : Model 4 → ASDGeometry.Complement G)
    (x : Model 4) (hx : L x ∈ ASDGeometry.uniformizingSource G ν C)
    (he : (fun y => (f y).val) =ᶠ[𝓝 x] ASDGeometry.uniformizingMap G ν C ∘ L) :
    L x ∈ ASDAdjoint.OffAxisSource ν C := by
  refine ⟨hx, ?_⟩
  have hv : (f x).val = ASDGeometry.uniformizingMap G ν C (L x) := he.eq_of_nhds
  rw [← hv]
  exact (f x).property

private theorem cover_derivative (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (L : Model 4 ≃L[ℝ] Model 4) (f : Model 4 → ASDGeometry.Complement G)
    (x : Model 4) (hz : L x ∈ ASDAdjoint.OffAxisSource ν C)
    (he : (fun y => (f y).val) =ᶠ[𝓝 x] ASDGeometry.uniformizingMap G ν C ∘ L) :
    let z : ASDAdjoint.OffAxisSource ν C := ⟨L x, hz⟩
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧
    f x = ASDAdjoint.coverPoint ν C z ∧
    ∀ v : Model 4,
      mfderiv (𝓡 4) (𝓡 4) f x ((NormedSpace.fromTangentSpace x).symm v) =
        ASDAdjoint.coverTangent ν C z (L v) := by
  intro z
  let charts := G.ambientCharts
  let manifold := G.ambientManifold
  have hu : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ASDGeometry.uniformizingMap G ν C) (L x) :=
    ASDGeometry.uniformizingMap_contMDiffAt G ν C hz.1 (nonzero_normal ν C z)
  have hL : ContMDiffAt (𝓡 4) (𝓡 4) ∞ L x := L.contDiff.contDiffAt.contMDiffAt
  obtain ⟨hf, hd⟩ := ambient_germ G _ f x (hu.comp x hL) he
  refine ⟨hf, Subtype.ext he.eq_of_nhds, ?_⟩
  intro v
  rw [hd, mfderiv_comp x (hu.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, L.fderiv]
  exact (inclusion_inverse (ASDAdjoint.coverPoint ν C z)
    (ASDGeometry.uniformizingDerivative G ν C z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (L v)))).symm

private abbrev RealTwo (G : Completion.Geometry d) :=
  ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ

private abbrev RealLift := Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ

private def liftPull (lift : RealLift) (L : Model 4 ≃L[ℝ] Model 4) (y : Model 4) :=
  (Complex.ofRealCLM.compContinuousAlternatingMap (lift (L y))).compContinuousLinearMap
    L.toContinuousLinearMap

private def physical (β : RealTwo G) (f : Model 4 → ASDGeometry.Complement G)
    (x : Model 4) :=
  (Complex.ofRealCLM.compContinuousAlternatingMap (β (f x))).compContinuousLinearMap
    ((mfderiv (𝓡 4) (𝓡 4) f x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

/- Both operations on coefficients are fixed continuous linear maps.
   This proof of smoothness never evaluates the derivative of the
   uniformizing map, in particular at points of the axis. -/
private theorem lift_smooth (lift : RealLift) (s : Set (Model 4))
    (hs : ContDiffOn ℝ ∞ lift s) (L : Model 4 ≃L[ℝ] Model 4) :
    ContDiffOn ℝ ∞ (liftPull lift L) (L ⁻¹' s) := by
  let J := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (Model 4) ℝ ℂ (Fin 2)
    Complex.ofRealCLM
  let T := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℂ) (ι := Fin 2)
    L.toContinuousLinearMap
  have h : ContDiffOn ℝ ∞ (lift ∘ L) (L ⁻¹' s) :=
    hs.comp L.contDiff.contDiffOn (fun _ hy => hy)
  exact T.contDiff.comp_contDiffOn (J.contDiff.comp_contDiffOn h)

/- Identify the points and their actual derivatives before evaluating
   the real tensor. The tangent vectors use the numerical model for the
   induced charts, where the inclusion has derivative id. -/
private theorem evaluate_same (β : RealTwo G)
    {p q : ASDGeometry.Complement G} (hp : p = q)
    {w v : Fin 2 → Model 4} (hw : ∀ i, w i = v i) : β p w = β q v := by
  subst q
  rw [funext hw]

private theorem physical_read (β : RealTwo G)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (lift : RealLift)
    (hr : ∀ z : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
      lift z.val v = β (ASDAdjoint.coverPoint ν C z)
        (fun i => ASDAdjoint.coverTangent ν C z (v i)))
    (L : Model 4 ≃L[ℝ] Model 4) (f : Model 4 → ASDGeometry.Complement G)
    (x : Model 4) (hx : L x ∈ ASDGeometry.uniformizingSource G ν C)
    (he : (fun y => (f y).val) =ᶠ[𝓝 x] ASDGeometry.uniformizingMap G ν C ∘ L) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧ physical β f x = liftPull lift L x := by
  have hz := in_cover ν C L f x hx he
  let z : ASDAdjoint.OffAxisSource ν C := ⟨L x, hz⟩
  obtain ⟨hf, hp, hd⟩ := cover_derivative ν C L f x hz he
  refine ⟨hf, ContinuousAlternatingMap.ext ?_⟩
  intro v
  apply congrArg (fun a : ℝ => (a : ℂ))
  exact (evaluate_same β hp (w := fun i => mfderiv (𝓡 4) (𝓡 4) f x
    ((NormedSpace.fromTangentSpace x).symm (v i)))
    (v := fun i => ASDAdjoint.coverTangent ν C z (L (v i))) (fun i => hd (v i))).trans
    (hr z (fun i => L (v i))).symm

theorem off_axis_complex_pullbacks_read_the_smooth_real_lift :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    let a : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (x : Model 4) =>
      (a (f x)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    a ∈ SC01.NativeSmooth (𝓡 4) 2 ∧
    (∀ (f : Model 4 → P) (x : Model 4), ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x →
      ContDiffAt ℝ ∞ (face f) x ∧
      ∀ p : P, f x ∈ (chartAt (Model 4) p).source →
        let ψ := (chartAt (Model 4) p) ∘ f
        let b := SC01.nativeCoordinate (𝓡 4) 2 a p
        ContDiffAt ℝ ∞ ψ x ∧ ContDiffAt ℝ ∞ b (ψ x) ∧
          face f x = (b (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) ∧
          face f =ᶠ[𝓝 x] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) ∧
    (∀ (b : Completion.Ambient d) (L : Model 4 ≃L[ℝ] Model 4)
        (f : Model 4 → P) (x : Model 4), L x ∈ (chartAt (Model 4) b).target →
      (fun y => (f y).val) =ᶠ[𝓝 x] (chartAt (Model 4) b).symm ∘ L →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) ∧
    ∀ (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
        (lift : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ lift U →
      (∀ z : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        lift z.val v = β (ASDAdjoint.coverPoint ν C z)
          (fun i => ASDAdjoint.coverTangent ν C z (v i))) →
      ∀ L : Model 4 ≃L[ℝ] Model 4,
        let B := fun y =>
          (Complex.ofRealCLM.compContinuousAlternatingMap (lift (L y))).compContinuousLinearMap
            L.toContinuousLinearMap
        IsOpen (L ⁻¹' U) ∧ ContDiffOn ℝ ∞ B (L ⁻¹' U) ∧
          ∀ (f : Model 4 → P) (x : Model 4), L x ∈ U →
            (fun y => (f y).val) =ᶠ[𝓝 x] ASDGeometry.uniformizingMap G ν C ∘ L →
            ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧ face f x = B x ∧ face f =ᶠ[𝓝 x] B := by
  intro K d G P β hβ a face
  obtain ⟨ha, hread⟩ := smooth_real_two_forms_have_their_complex_chart_pullbacks β hβ
  refine ⟨ha, hread, ordinary_chart G, ?_⟩
  intro ν C lift U hU hr L B
  have ho : IsOpen (L ⁻¹' U) := (ASDGeometry.uniformizingSource_isOpen G ν C).preimage
    L.continuous
  refine ⟨ho, lift_smooth lift U hU L, ?_⟩
  intro f x hx he
  have h := physical_read β ν C lift hr L f x hx he
  refine ⟨h.1, h.2, ?_⟩
  filter_upwards [ho.eventually_mem (show x ∈ L ⁻¹' U from hx), he.eventuallyEq_nhds]
    with y hy hey
  exact (physical_read β ν C lift hr L f y hy hey).2

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    let a : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (x : Model 4) =>
      (a (f x)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    a ∈ SC01.NativeSmooth (𝓡 4) 2 ∧
    (∀ (f : Model 4 → P) (x : Model 4), ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x →
      ContDiffAt ℝ ∞ (face f) x ∧
      ∀ p : P, f x ∈ (chartAt (Model 4) p).source →
        let ψ := (chartAt (Model 4) p) ∘ f
        let b := SC01.nativeCoordinate (𝓡 4) 2 a p
        ContDiffAt ℝ ∞ ψ x ∧ ContDiffAt ℝ ∞ b (ψ x) ∧
          face f x = (b (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) ∧
          face f =ᶠ[𝓝 x] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) ∧
    (∀ (b : Completion.Ambient d) (L : Model 4 ≃L[ℝ] Model 4)
        (f : Model 4 → P) (x : Model 4), L x ∈ (chartAt (Model 4) b).target →
      (fun y => (f y).val) =ᶠ[𝓝 x] (chartAt (Model 4) b).symm ∘ L →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) ∧
    ∀ (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
        (lift : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
      let U := ASDGeometry.uniformizingSource G ν C
      ContDiffOn ℝ ∞ lift U →
      (∀ z : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        lift z.val v = β (ASDAdjoint.coverPoint ν C z)
          (fun i => ASDAdjoint.coverTangent ν C z (v i))) →
      ∀ L : Model 4 ≃L[ℝ] Model 4,
        let B := fun y =>
          (Complex.ofRealCLM.compContinuousAlternatingMap (lift (L y))).compContinuousLinearMap
            L.toContinuousLinearMap
        IsOpen (L ⁻¹' U) ∧ ContDiffOn ℝ ∞ B (L ⁻¹' U) ∧
          ∀ (f : Model 4 → P) (x : Model 4), L x ∈ U →
            (fun y => (f y).val) =ᶠ[𝓝 x] ASDGeometry.uniformizingMap G ν C ∘ L →
            ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧ face f x = B x ∧ face f =ᶠ[𝓝 x] B := off_axis_complex_pullbacks_read_the_smooth_real_lift

end KnotHolonomy.ProofExecution20261113.OriginalOffAxisComplexPullbacksReadTheSmoothRealLift
