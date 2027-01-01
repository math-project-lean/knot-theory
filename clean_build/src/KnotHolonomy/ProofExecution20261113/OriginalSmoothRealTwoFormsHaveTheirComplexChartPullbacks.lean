import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01AlternatingPullbackSmooth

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothRealTwoFormsHaveTheirComplexChartPullbacks

universe u

private abbrev Form := Model 4 [⋀^Fin 2]→L[ℝ] ℂ

/- The array is indexed by ordered pairs. Its image need not be all
   arrays. A linear left inverse on the image extended to the ambient
   finite-dimensional space suffices for reconstructing smooth forms. -/
private def components : Form →ₗ[ℝ] ((Fin 2 → Fin 4) → ℂ) where
  toFun a i := a (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (i j))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem components_injective : Injective components := by
  intro a b h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext_alternating
  intro i _
  exact congrFun h i

private theorem smooth_components
    (u : Model 4 → Form) (s : Set (Model 4))
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z => components (u z) i) s) :
    ContDiffOn ℝ ∞ u s := by
  obtain ⟨r, hr⟩ := components.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr components_injective)
  let R : ((Fin 2 → Fin 4) → ℂ) →L[ℝ] Form :=
    ⟨r, r.continuous_of_finiteDimensional⟩
  have hc : ContDiffOn ℝ ∞ (components ∘ u) s := contDiffOn_pi.mpr hu
  have he : R ∘ (components ∘ u) = u := by
    funext z
    exact DFunLike.congr_fun hr (u z)
  exact he ▸ R.contDiff.comp_contDiffOn hc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]

/- Trivializing the scalar line leaves both the value and the domain
   unchanged. In particular the input controls the entire chart target. -/
private theorem smooth_frame
    (β : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap))
    (p : M) (i : Fin 2 → Fin 4) :
    ContDiffOn ℝ ∞
      (fun z => β ((extChartAt (𝓡 4) p).symm z) (fun j => chartFrame p z (i j)))
      (extChartAt (𝓡 4) p).target := by
  exact (hβ p i).mono (fun _ hz => ⟨hz, Set.mem_univ _⟩)

private theorem smooth_complex
    (β : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap)) :
    (fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)) ∈
      SC01.NativeSmooth (M := M) (𝓡 4) 2 := by
  intro p
  apply smooth_components
  intro i
  unfold SC01.nativeCoordinate
  dsimp only
  rw [show Set.range (⇑(𝓡 4)) = univ from Set.range_id]
  simp only [mfderivWithin_univ]
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (smooth_frame β hβ p i)

private def read (a : PointForms (M := M) (𝓡 4) 2)
    (f : Model 4 → M) (x : Model 4) : Form :=
  (a (f x)).compContinuousLinearMap ((mfderiv (𝓡 4) (𝓡 4) f x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

private theorem read_apply (a : PointForms (M := M) (𝓡 4) 2)
    (f : Model 4 → M) (x : Model 4) (v : Fin 2 → Model 4) :
    read a f x v = a (f x) (fun i =>
      mfderiv (𝓡 4) (𝓡 4) f x ((NormedSpace.fromTangentSpace x).symm (v i))) := rfl

/- The base point of the tangent space varies with the germ. Transport
   the derivative and the form together before using equality of values. -/
private theorem read_germ (a : PointForms (M := M) (𝓡 4) 2)
    {f g : Model 4 → M} {x : Model 4} (h : f =ᶠ[𝓝 x] g) :
    read a f x = read a g x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [read_apply, read_apply, h.mfderiv_eq]
  generalize ht : mfderiv (𝓡 4) (𝓡 4) g x = T
  have he := h.eq_of_nhds
  generalize g x = q at T he ⊢
  subst q
  rfl

private theorem read_comp (a : PointForms (M := M) (𝓡 4) 2)
    (f : Model 4 → M) (g : Model 4 → Model 4) (x : Model 4)
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f (g x)) (hg : DifferentiableAt ℝ g x) :
    read a (f ∘ g) x = (read a f (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [read_apply, mfderiv_comp x hf (mdifferentiableAt_iff_differentiableAt.mpr hg),
    mfderiv_eq_fderiv]
  rfl

private theorem read_chart (a : PointForms (M := M) (𝓡 4) 2) (p : M) :
    nativeCoordinate (𝓡 4) 2 a p = read a (chartAt (Model 4) p).symm := by
  funext z
  unfold nativeCoordinate
  dsimp only
  rw [show Set.range (⇑(𝓡 4)) = univ from Set.range_id, mfderivWithin_univ]
  rfl

/- Get the joint smooth map of a form and a linear map from the two
   projections. This keeps the pointwise ∞ hypothesis local at x. -/
private theorem smooth_joint :
    ContDiff ℝ ∞ (fun t : Form × (Model 4 →L[ℝ] Model 4) =>
      t.1.compContinuousLinearMap t.2) :=
  contDiffOn_univ.mp (SC01.contDiffOn_alternatingPullback
    contDiff_fst.contDiffOn contDiff_snd.contDiffOn)

private theorem smooth_pull (b : Model 4 → Form) (ψ : Model 4 → Model 4)
    (x : Model 4) (hb : ContDiffAt ℝ ∞ b (ψ x)) (hψ : ContDiffAt ℝ ∞ ψ x) :
    ContDiffAt ℝ ∞ (fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ ψ) x := hψ.fderiv_right (by simp)
  exact smooth_joint.contDiffAt.comp x ((hb.comp x hψ).prodMk hd)

variable [IsManifold (𝓡 4) ∞ M]

private theorem chart_smooth (p : M) (f : Model 4 → M) (x : Model 4)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) (hp : f x ∈ (chartAt (Model 4) p).source) :
    ContDiffAt ℝ ∞ ((chartAt (Model 4) p) ∘ f) x := by
  have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (chartAt (Model 4) p)
      (chartAt (Model 4) p).source := contMDiffOn_chart
  exact contMDiffAt_iff_contDiffAt.mp
    ((hc.contMDiffAt ((chartAt (Model 4) p).open_source.mem_nhds hp)).comp x hf)

omit [IsManifold (𝓡 4) ∞ M] in
private theorem native_smooth_at (a : PointForms (M := M) (𝓡 4) 2)
    (ha : a ∈ NativeSmooth (𝓡 4) 2) (p q : M)
    (hp : q ∈ (chartAt (Model 4) p).source) :
    ContDiffAt ℝ ∞ (nativeCoordinate (𝓡 4) 2 a p) (chartAt (Model 4) p q) := by
  apply (ha p).contDiffAt
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  exact (chartAt (Model 4) p).open_target.mem_nhds ((chartAt (Model 4) p).map_source hp)

/- Only first-order differentiability of ψ is used near x. Pointwise
   infinite differentiability at x need not hold on a fixed neighborhood. -/
private theorem chart_germ (a : PointForms (M := M) (𝓡 4) 2)
    (p : M) (f : Model 4 → M) (x : Model 4)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) (hp : f x ∈ (chartAt (Model 4) p).source) :
    let ψ := (chartAt (Model 4) p) ∘ f
    let b := nativeCoordinate (𝓡 4) 2 a p
    read a f =ᶠ[𝓝 x] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y) := by
  intro ψ b
  let c := chartAt (Model 4) p
  have hψ : ContDiffAt ℝ 1 ψ x := (chart_smooth p f x hf hp).of_le (by simp)
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ c.source := hf.continuousAt (c.open_source.mem_nhds hp)
  have he : c.symm ∘ ψ =ᶠ[𝓝 x] f := hs.mono fun y hy => c.left_inv hy
  have hi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target := contMDiffOn_chart_symm
  filter_upwards [he.eventuallyEq_nhds, hs, hψ.eventually (by simp)] with y hey hy hdy
  have ht : ψ y ∈ c.target := c.map_source hy
  have hd := (hi.contMDiffAt (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  refine (read_germ a hey).symm.trans ?_
  dsimp only [b]
  rw [read_chart]
  exact read_comp a c.symm ψ y hd (hdy.differentiableAt (by simp))

private theorem smooth_read (a : PointForms (M := M) (𝓡 4) 2)
    (ha : a ∈ NativeSmooth (𝓡 4) 2)
    (f : Model 4 → M) (x : Model 4) (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x) :
    ContDiffAt ℝ ∞ (read a f) x := by
  have hp := mem_chart_source (Model 4) (f x)
  have hc := chart_smooth (f x) f x hf hp
  have hb := native_smooth_at a ha (f x) (f x) hp
  exact (smooth_pull _ _ x hb hc).congr_of_eventuallyEq (chart_germ a (f x) f x hf hp)

theorem smooth_real_two_forms_have_their_complex_chart_pullbacks :
  ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (β : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    let a : SC01.PointForms (M := M) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → M) (x : Model 4) =>
      (a (f x)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    a ∈ SC01.NativeSmooth (𝓡 4) 2 ∧
      ∀ (f : Model 4 → M) (x : Model 4), ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x →
        ContDiffAt ℝ ∞ (face f) x ∧
        ∀ p : M, f x ∈ (chartAt (Model 4) p).source →
          let ψ := (chartAt (Model 4) p) ∘ f
          let b := SC01.nativeCoordinate (𝓡 4) 2 a p
          ContDiffAt ℝ ∞ ψ x ∧ ContDiffAt ℝ ∞ b (ψ x) ∧
            face f x = (b (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) ∧
            face f =ᶠ[𝓝 x] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y) := by
  intro M _ _ _ β hβ a face
  have ha : a ∈ NativeSmooth (𝓡 4) 2 := smooth_complex β hβ
  refine ⟨ha, ?_⟩
  intro f x hf
  refine ⟨smooth_read a ha f x hf, ?_⟩
  intro p hp ψ b
  have he := chart_germ a p f x hf hp
  exact ⟨chart_smooth p f x hf hp, native_smooth_at a ha p (f x) hp, he.eq_of_nhds, he⟩

private theorem checkedExpected :
  ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (β : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    let a : SC01.PointForms (M := M) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → M) (x : Model 4) =>
      (a (f x)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    a ∈ SC01.NativeSmooth (𝓡 4) 2 ∧
      ∀ (f : Model 4 → M) (x : Model 4), ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x →
        ContDiffAt ℝ ∞ (face f) x ∧
        ∀ p : M, f x ∈ (chartAt (Model 4) p).source →
          let ψ := (chartAt (Model 4) p) ∘ f
          let b := SC01.nativeCoordinate (𝓡 4) 2 a p
          ContDiffAt ℝ ∞ ψ x ∧ ContDiffAt ℝ ∞ b (ψ x) ∧
            face f x = (b (ψ x)).compContinuousLinearMap (fderiv ℝ ψ x) ∧
            face f =ᶠ[𝓝 x] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y) := smooth_real_two_forms_have_their_complex_chart_pullbacks.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothRealTwoFormsHaveTheirComplexChartPullbacks
