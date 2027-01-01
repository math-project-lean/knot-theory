import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCoordinates

/-!
The actual SOURCE sphere/time map is a smooth local diffeomorphism on its
already generated common time window.  Its differential is proved injective
from the literal smooth return identities, and its inverse is constructed by
the normed inverse function theorem in the actual full sphere charts.
No cap invariance, collar, tubular neighborhood, or cap covering is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open KnotHolonomy.Unknotting.DiagramEquivalence
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapSphereCoordinates

abbrev SphereTimeModel := (𝓡 3).prod 𝓘(ℝ,ℝ)
abbrev SphereTimeVector := EuclideanSpace ℝ (Fin 3) × ℝ

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by
  simp [E4,KnotHolonomy.Unknotting.SphereChart.E4]⟩

local instance : ChartedSpace SphereTimeVector (S3 × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) ℝ) (S3 × ℝ))

theorem sphereTimeModel_eq : SphereTimeModel = 𝓘(ℝ,SphereTimeVector) :=
  modelWithCornersSelf_prod.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private theorem sphereTime_mvfderiv_germ {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : S3 × ℝ → F} {p : S3 × ℝ} (he : f =ᶠ[𝓝 p] g) :
    mvfderiv SphereTimeModel f p = mvfderiv SphereTimeModel g p := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  ext v
  rfl

theorem capSphereTimeMap_return_derivative (p : S3 × ℝ)
    (hp : p ∈ capSphereTimeDomain x d) (v : TangentSpace SphereTimeModel p) :
    fderiv ℝ (fun y => (capSphereReturn x d y).1) (capSphereTimeMap x d p)
        (mvfderiv SphereTimeModel (capSphereTimeMap x d) p v) =
      mvfderiv (𝓡 3) (Subtype.val : S3 → E4) p.1 v.1 := by
  have he : ((fun y => (capSphereReturn x d y).1) ∘ capSphereTimeMap x d) =ᶠ[𝓝 p]
      ((Subtype.val : S3 → E4) ∘ Prod.fst) := by
    filter_upwards [(capSphereTimeDomain_isOpen x d).mem_nhds hp] with q hq
    exact congrArg (fun z : E4 × ℝ => z.1) (capSphereReturn_after_time x d q hq)
  have hd := congrArg (fun L => L v) (sphereTime_mvfderiv_germ he)
  rw [mvfderiv_comp_apply p
      (((capSphereReturn_contDiff x d).fst).contMDiff.mdifferentiableAt (by simp))
      ((capSphereTimeMap_contMDiff x d).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv,
    mvfderiv_comp_apply p ((contMDiff_coe_sphere (m := ∞) p.1).mdifferentiableAt (by simp))
      ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)),mfderiv_fst] at hd
  exact hd

theorem capSphereTimeMap_time_derivative (p : S3 × ℝ)
    (hp : p ∈ capSphereTimeDomain x d) (v : TangentSpace SphereTimeModel p) :
    fderiv ℝ ballDefiner (capSphereTimeMap x d p)
        (mvfderiv SphereTimeModel (capSphereTimeMap x d) p v) = v.2 := by
  have he : (ballDefiner ∘ capSphereTimeMap x d) =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [(capSphereTimeDomain_isOpen x d).mem_nhds hp] with q hq
    exact capSphereTimeMap_time x d q hq
  have hd := congrArg (fun L => L v) (sphereTime_mvfderiv_germ he)
  rw [mvfderiv_comp_apply p (ballDefiner_contDiff.contMDiff.mdifferentiableAt (by simp))
      ((capSphereTimeMap_contMDiff x d).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv] at hd
  have hs : mvfderiv SphereTimeModel (Prod.snd : S3 × ℝ → ℝ) p v=v.2 := by
    unfold mvfderiv
    rw [mfderiv_snd]
    rfl
  rw [hs] at hd
  exact hd

theorem capSphereTimeMap_mvfderiv_injective (p : S3 × ℝ)
    (hp : p ∈ capSphereTimeDomain x d) :
    Injective (mvfderiv SphereTimeModel (capSphereTimeMap x d) p) := by
  intro v w he
  apply Prod.ext
  · apply injective_mvfderiv_subtypeVal_sphere p.1
    rw [←capSphereTimeMap_return_derivative x d p hp v,
      ←capSphereTimeMap_return_derivative x d p hp w,he]
  · rw [←capSphereTimeMap_time_derivative x d p hp v,
      ←capSphereTimeMap_time_derivative x d p hp w,he]

theorem capSphereTimeMap_mfderiv_bijective (p : S3 × ℝ)
    (hp : p ∈ capSphereTimeDomain x d) :
    Bijective (mfderiv SphereTimeModel 𝓘(ℝ,E4) (capSphereTimeMap x d) p) := by
  have hi : Injective (mfderiv SphereTimeModel 𝓘(ℝ,E4) (capSphereTimeMap x d) p) := by
    intro v w hv
    apply capSphereTimeMap_mvfderiv_injective x d p hp
    simp only [mvfderiv,ContinuousLinearMap.comp_apply,hv]
  have hdim : Module.finrank ℝ (TangentSpace SphereTimeModel p) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,E4) (capSphereTimeMap x d p)) := by
    change Module.finrank ℝ SphereTimeVector = Module.finrank ℝ E4
    simp [SphereTimeVector,E4,KnotHolonomy.Unknotting.SphereChart.E4,Module.finrank_prod]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- The full-target chart version needed here has a globally smooth Euclidean target. -/
private theorem actual_local_inverse_of_full_chart
    {A M B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace M] [ChartedSpace A M]
    (f : M → B) (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f) (p : M)
    (hb : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f p))
    (c : OpenPartialHomeomorph M A) (hcT : c.target=univ) (hcp : p∈c.source)
    (hc : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm c.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f p := by
  let a := c p
  let g : A → B := f ∘ c.symm
  have hcig : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm := by
    rw [←contMDiffOn_univ,←hcT]
    exact hci
  have hg : ContDiff ℝ ∞ g := (hf.comp hcig).contDiff
  have hcD : c.MDifferentiable 𝓘(ℝ,A) 𝓘(ℝ,A) :=
    ⟨hc.mdifferentiableOn (by simp),hci.mdifferentiableOn (by simp)⟩
  have hca : a∈c.target := c.map_source hcp
  have hgb : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) g a) := by
    rw [mfderiv_comp a (hf.mdifferentiableAt (by simp))
      (hcD.mdifferentiableAt_symm hca)]
    have hfb : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f (c.symm a)) := by
      rw [show c.symm a=p from c.left_inv hcp]
      exact hb
    exact hfb.comp (hcD.symm.mfderiv_bijective hca)
  have hgf : Bijective (fderiv ℝ g a) := by
    rw [mfderiv_eq_fderiv] at hgb
    convert hgb using 1 <;> rfl
  let L : A ≃L[ℝ] B :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hgf).toContinuousLinearEquiv
  have hGD : HasFDerivAt g (L : A →L[ℝ] B) a := (hg.differentiable (by simp) a).hasFDerivAt
  obtain ⟨e,he,hea,hes,het⟩ := exists_smooth_inverse_chart hg L hGD
  let pc : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,A) M A ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hc
      contMDiffOn_invFun := hci }
  let pe : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,B) A B ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hes.contMDiffOn
      contMDiffOn_invFun := het.contMDiffOn }
  refine ⟨pc.trans pe,⟨hcp,hea⟩,?_⟩
  intro q hq
  change f q=e (c q)
  rw [he]
  exact congrArg f (c.left_inv hq.1).symm

theorem capSphereTimeMap_isLocalDiffeomorphAt (p : S3 × ℝ)
    (hp : p ∈ capSphereTimeDomain x d) :
    IsLocalDiffeomorphAt SphereTimeModel 𝓘(ℝ,E4) ∞ (capSphereTimeMap x d) p := by
  let : IsManifold 𝓘(ℝ,SphereTimeVector) ∞ (S3 × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod S3 ℝ
  rw [sphereTimeModel_eq]
  let c : OpenPartialHomeomorph (S3 × ℝ) SphereTimeVector := chartAt SphereTimeVector p
  have hcT : c.target=univ := by
    change ((stereographic' 3 (-p.1)).prod (OpenPartialHomeomorph.refl ℝ)).target=univ
    simp
  have hf : ContMDiff 𝓘(ℝ,SphereTimeVector) 𝓘(ℝ,E4) ∞ (capSphereTimeMap x d) := by
    simpa only [←sphereTimeModel_eq] using capSphereTimeMap_contMDiff x d
  have hb : Bijective (mfderiv 𝓘(ℝ,SphereTimeVector) 𝓘(ℝ,E4) (capSphereTimeMap x d) p) := by
    rw [←sphereTimeModel_eq]
    exact capSphereTimeMap_mfderiv_bijective x d p hp
  exact actual_local_inverse_of_full_chart (capSphereTimeMap x d) hf p hb c hcT
    (mem_chart_source SphereTimeVector p) contMDiffOn_chart contMDiffOn_chart_symm

#print axioms capSphereTimeMap_return_derivative
#print axioms capSphereTimeMap_mfderiv_bijective
#print axioms capSphereTimeMap_isLocalDiffeomorphAt
end KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity
