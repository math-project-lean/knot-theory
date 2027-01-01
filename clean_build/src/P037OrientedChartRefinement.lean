import P037DiffeomorphicNativeAtlas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OrientedCharts
open P037NativeAtlas
variable {m : ℕ} [NeZero m]

def reflection : (NativeE m) ≃L[ℝ] (NativeE m) :=
  ((ℝ ∙ ((EuclideanSpace.basisFun (Fin m) ℝ) 0))ᗮ.reflection).toContinuousLinearEquiv

theorem reflection_det : (reflection (m := m)).toLinearEquiv.toLinearMap.det = -1 := by
  change ((ℝ ∙ ((EuclideanSpace.basisFun (Fin m) ℝ) 0))ᗮ.reflection).toLinearMap.det = -1
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal]
  have hd : Module.finrank ℝ (ℝ ∙ ((EuclideanSpace.basisFun (Fin m) ℝ) 0))=1 :=
    finrank_span_singleton ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ne_zero 0)
  rw [hd]
  norm_num

def signValue (positive : Bool) : ℝ := if positive then 1 else -1

def signEquiv (positive : Bool) : (NativeE m) ≃L[ℝ] (NativeE m) :=
  if positive then ContinuousLinearEquiv.refl ℝ (NativeE m) else reflection (m := m)

theorem signEquiv_det (positive : Bool) :
    (signEquiv (m := m) positive).toLinearEquiv.toLinearMap.det = signValue positive := by
  cases positive
  · exact reflection_det (m := m)
  · change LinearMap.det (LinearMap.id : (NativeE m) →ₗ[ℝ] (NativeE m))=1
    simp

theorem signEquiv_symm_det (positive : Bool) :
    (signEquiv (m := m) positive).symm.toLinearEquiv.toLinearMap.det = signValue positive := by
  have h := (signEquiv (m := m) positive).toLinearEquiv.det_mul_det_symm
  rw [signEquiv_det (m := m)] at h
  cases positive <;> simp [signValue] at h ⊢ <;> linarith

universe u
variable {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,(NativeE m)) M (NativeE m) ∞)
  (σ : ∀ i, (C i).source → ℝ)

def signSource (i : ι) (positive : Bool) : Set M :=
  Subtype.val '' {p : (C i).source | σ i p=signValue positive}

theorem signSource_subset (i : ι) (positive : Bool) :
    signSource I C σ i positive ⊆ (C i).source := by
  rintro _ ⟨p,_,rfl⟩
  exact p.property

theorem signSource_value (i : ι) (positive : Bool) (p : M)
    (hp : p ∈ signSource I C σ i positive) :
    σ i ⟨p,signSource_subset I C σ i positive hp⟩=signValue positive := by
  obtain ⟨q,hq,rfl⟩ := hp
  exact hq

theorem signSource_open (hσ : ∀ i, IsLocallyConstant (σ i)) (i : ι) (positive : Bool) :
    IsOpen (signSource I C σ i positive) :=
  (C i).open_source.isOpenEmbedding_subtypeVal.isOpenMap _ ((hσ i).isOpen_fiber _)

def restrictedChart (hσ : ∀ i, IsLocallyConstant (σ i)) (i : ι) (positive : Bool) :
    PartialDiffeomorph I 𝓘(ℝ,(NativeE m)) M (NativeE m) ∞ := by
  let e := (C i).toOpenPartialHomeomorph.restrOpen (signSource I C σ i positive)
    (signSource_open I C σ hσ i positive)
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (C i).contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := (C i).contMDiffOn_invFun.mono inter_subset_left }

theorem restrictedChart_source (hσ : ∀ i, IsLocallyConstant (σ i)) (i : ι) (positive : Bool) :
    (restrictedChart I C σ hσ i positive).source=signSource I C σ i positive := by
  change (C i).source ∩ signSource I C σ i positive=signSource I C σ i positive
  exact inter_eq_right.mpr (signSource_subset I C σ i positive)

/-- The original actual chart, restricted to a genuine orientation-sign
component and re-expressed by a fixed linear reflection when necessary. -/
def refinedChart (hσ : ∀ i, IsLocallyConstant (σ i)) (a : ι × Bool) :
    PartialDiffeomorph I 𝓘(ℝ,(NativeE m)) M (NativeE m) ∞ :=
  recoordinateChart I (signEquiv (m := m) a.2) (restrictedChart I C σ hσ a.1 a.2)

theorem refinedChart_source (hσ : ∀ i, IsLocallyConstant (σ i)) (a : ι × Bool) :
    (refinedChart I C σ hσ a).source=signSource I C σ a.1 a.2 := by
  rw [refinedChart,recoordinateChart_source,restrictedChart_source]

theorem refinedChart_value (hσ : ∀ i, IsLocallyConstant (σ i)) (a : ι × Bool) (p : M) :
    refinedChart I C σ hσ a p=signEquiv (m := m) a.2 (C a.1 p) := rfl

theorem refinedChart_inverse (hσ : ∀ i, IsLocallyConstant (σ i)) (a : ι × Bool) (z : (NativeE m)) :
    (refinedChart I C σ hσ a).symm z=(C a.1).symm ((signEquiv (m := m) a.2).symm z) := rfl

theorem refinedChart_cover (hσ : ∀ i, IsLocallyConstant (σ i))
    (hsq : ∀ i (p : (C i).source), (σ i p)^2=1)
    (cover : ∀ p : M, ∃ i, p ∈ (C i).source) :
    ∀ p : M, ∃ a, p ∈ (refinedChart I C σ hσ a).source := by
  intro p
  obtain ⟨i,hi⟩ := cover p
  rcases (sq_eq_one_iff).mp (hsq i ⟨p,hi⟩) with h | h
  · refine ⟨(i,true),?_⟩
    rw [refinedChart_source]
    exact ⟨⟨p,hi⟩,h,rfl⟩
  · refine ⟨(i,false),?_⟩
    rw [refinedChart_source]
    exact ⟨⟨p,hi⟩,h,rfl⟩

theorem refined_overlap_derivative (hσ : ∀ i, IsLocallyConstant (σ i))
    (a b : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (overlap I (refinedChart I C σ hσ) a b).source) :
    (overlapDerivative I (refinedChart I C σ hσ) a b z).toContinuousLinearMap =
      (signEquiv (m := m) b.2).toContinuousLinearMap.comp
        ((fderiv ℝ (overlap I C a.1 b.1) ((signEquiv (m := m) a.2).symm z)).comp
          (signEquiv (m := m) a.2).symm.toContinuousLinearMap) := by
  let D := refinedChart I C σ hσ
  let p := (D a).symm z
  let z₀ := (signEquiv (m := m) a.2).symm z
  have hpa : p ∈ signSource I C σ a.1 a.2 := by
    have h := (D a).map_target hz.1
    rwa [refinedChart_source] at h
  have hpb : p ∈ signSource I C σ b.1 b.2 := by
    have h := hz.2
    change p ∈ (D b).source at h
    rwa [refinedChart_source] at h
  have hv : C a.1 p=z₀ := by
    apply (signEquiv (m := m) a.2).injective
    exact ((D a).right_inv hz.1).trans ((signEquiv (m := m) a.2).apply_symm_apply z).symm
  have hz₀ : z₀ ∈ (overlap I C a.1 b.1).source := by
    refine ⟨?_,?_⟩
    · rw [←hv]
      exact (C a.1).map_source (signSource_subset I C σ a.1 a.2 hpa)
    · exact signSource_subset I C σ b.1 b.2 hpb
  have hd : DifferentiableAt ℝ (overlap I C a.1 b.1) z₀ :=
    ((contMDiffOn_iff_contDiffOn.mp (overlap I C a.1 b.1).contMDiffOn_toFun).contDiffAt
      ((overlap I C a.1 b.1).open_source.mem_nhds hz₀)).differentiableAt (by simp)
  have hc := (signEquiv (m := m) b.2).hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z (signEquiv (m := m) a.2).symm.hasFDerivAt)
  have hdeq : (overlapDerivative I D a b z).toContinuousLinearMap =
      (signEquiv (m := m) b.2).toContinuousLinearMap.comp
        ((fderiv ℝ (overlap I C a.1 b.1) z₀).comp (signEquiv (m := m) a.2).symm.toContinuousLinearMap) := by
    rw [overlapDerivative_eq I D a b z hz,
      fderivWithin_of_isOpen (overlap I D a b).open_source hz]
    exact hc.fderiv
  exact hdeq

theorem refined_overlap_det (hσ : ∀ i, IsLocallyConstant (σ i))
    (a b : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (overlap I (refinedChart I C σ hσ) a b).source) :
    (overlapDerivative I (refinedChart I C σ hσ) a b z).toLinearEquiv.toLinearMap.det =
      signValue b.2 * (fderiv ℝ (overlap I C a.1 b.1) ((signEquiv (m := m) a.2).symm z)).det * signValue a.2 := by
  let D := refinedChart I C σ hσ
  let z₀ := (signEquiv (m := m) a.2).symm z
  have hdeq := refined_overlap_derivative I C σ hσ a b z hz
  change (overlapDerivative I D a b z).toContinuousLinearMap.toLinearMap.det = _
  rw [hdeq]
  change ((signEquiv (m := m) b.2).toLinearEquiv.toLinearMap.comp
    ((fderiv ℝ (overlap I C a.1 b.1) z₀).toLinearMap.comp
      (signEquiv (m := m) a.2).symm.toLinearEquiv.toLinearMap)).det = _
  rw [LinearMap.det_comp,LinearMap.det_comp,signEquiv_det,signEquiv_symm_det]
  exact (mul_assoc _ _ _).symm

theorem refined_overlap_positive (hσ : ∀ i, IsLocallyConstant (σ i))
    (calibrated : ∀ i j (p : M) (hi : p ∈ (C i).source) (hj : p ∈ (C j).source),
      0 < σ i ⟨p,hi⟩ * σ j ⟨p,hj⟩ * (fderiv ℝ (overlap I C i j) (C i p)).det)
    (a b : ι × Bool) (z : (NativeE m))
    (hz : z ∈ (overlap I (refinedChart I C σ hσ) a b).source) :
    0 < (overlapDerivative I (refinedChart I C σ hσ) a b z).toLinearEquiv.toLinearMap.det := by
  let D := refinedChart I C σ hσ
  let p := (D a).symm z
  have hpa : p ∈ signSource I C σ a.1 a.2 := by
    have h := (D a).map_target hz.1
    rwa [refinedChart_source] at h
  have hpb : p ∈ signSource I C σ b.1 b.2 := by
    have h := hz.2
    change p ∈ (D b).source at h
    rwa [refinedChart_source] at h
  have hv : C a.1 p=(signEquiv (m := m) a.2).symm z := by
    apply (signEquiv (m := m) a.2).injective
    exact ((D a).right_inv hz.1).trans ((signEquiv (m := m) a.2).apply_symm_apply z).symm
  have hc := calibrated a.1 b.1 p
    (signSource_subset I C σ a.1 a.2 hpa) (signSource_subset I C σ b.1 b.2 hpb)
  rw [signSource_value I C σ a.1 a.2 p hpa,signSource_value I C σ b.1 b.2 p hpb,hv] at hc
  rw [refined_overlap_det I C σ hσ a b z hz]
  nlinarith [hc]

#print axioms refinedChart
#print axioms refinedChart_cover
#print axioms refined_overlap_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OrientedCharts
