import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeFullMetric

/-! Actual differentials of the covered cap collar and its unchanged
native coordinate inclusion. These identities are proved from the literal
maps, including the open-time subtype; no derivative identification is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapPuncturedCollar SourceActualCapProductCoordinates
open SourceActualCapMetricCalculus SourceActualCapCoveredCollar SourceActualCapNativeFullMetric

theorem openReal_val_mfderiv (U : TopologicalSpace.Opens ℝ) (t : U) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) t=ContinuousLinearMap.id ℝ ℝ := by
  have h : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) t :=
    (contMDiff_subtype_val (n := ∞) t).mdifferentiableAt (by simp)
  have he := (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
    (H := ℝ) U (x := t)).symm
  change Subtype.val ∘ (chartAt ℝ t).symm=ᶠ[𝓝 t.val] id at he
  simp only [mfderiv,h,ite_true]
  simp [writtenInExtChartAt,extChartAt]
  change fderiv ℝ (Subtype.val ∘ (chartAt ℝ t).symm) t.val=ContinuousLinearMap.id ℝ ℝ
  rw [he.fderiv_eq]
  simp

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capCoveredTime_mfderiv (t : capCoveredTimeOpen x d) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capCoveredTime x d) t=ContinuousLinearMap.id ℝ ℝ := by
  have hg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun r : ℝ => 2+r) :=
    contMDiff_const.add contMDiff_id
  have hD : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun r : ℝ => 2+r) t.val=
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun r : ℝ => 2+r) t.val=ContinuousLinearMap.id ℝ ℝ
    simpa only [Pi.add_def,id_eq,zero_add] using
      ((hasFDerivAt_const (x := t.val) (2 : ℝ)).add (hasFDerivAt_id t.val)).fderiv
  have he : (Subtype.val : Completion.PositiveTime → ℝ) ∘ capCoveredTime x d=
      (fun r : ℝ => 2+r) ∘ (Subtype.val : capCoveredTimeOpen x d → ℝ) := rfl
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun f : capCoveredTimeOpen x d → ℝ =>
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t v : ℝ)) he
  rw [mfderiv_comp t
      ((contMDiff_subtype_val (n := ∞) (capCoveredTime x d t)).mdifferentiableAt (by simp))
      ((capCoveredTime_smooth x d t).mdifferentiableAt (by simp)),
    mfderiv_comp t ((hg t.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) t).mdifferentiableAt (by simp)),
    positiveTime_val_mfderiv,openReal_val_mfderiv,hD] at h
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capCoveredTime x d) t v : ℝ)=v at h ⊢
  exact h

def capCoveredSourceInclusion (p : CapCoveredCollarSource x d) : NativeFullCollarSource :=
  (p.1.val,p.2.val)

theorem capCoveredSourceInclusion_smooth :
    ContMDiff CoveredCollarModel CoveredCollarModel ∞ (capCoveredSourceInclusion x d) :=
  ((contMDiff_subtype_val (U := nativeTubeSourceOpen d.representative)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := capCoveredTimeOpen x d)).comp contMDiff_snd)

theorem capCoveredSourceInclusion_mfderiv (p : CapCoveredCollarSource x d)
    (u : TangentSpace CoveredCollarModel p) :
    mfderiv CoveredCollarModel CoveredCollarModel (capCoveredSourceInclusion x d) p u=
      (nativeTubeSourceDerivativeEquiv d.representative p.1 u.1,u.2) := by
  change mfderiv CoveredCollarModel CoveredCollarModel
    (Prod.map (Subtype.val : nativeTubeSourceOpen d.representative → Source)
      (Subtype.val : capCoveredTimeOpen x d → ℝ)) p u=_
  rw [mfderiv_prodMap
    ((contMDiff_subtype_val (n := ∞) p.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) p.2).mdifferentiableAt (by simp)),openReal_val_mfderiv]
  rfl

theorem capCoveredProductParameter_mfderiv (n : ℕ) (p : CapCoveredCollarSource x d)
    (u : TangentSpace CoveredCollarModel p) :
    mfderiv CoveredCollarModel Completion.ambientEndModel (capCoveredProductParameter x d n) p u=
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam d.representative n) p.1 u.1,u.2) := by
  change mfderiv CoveredCollarModel Completion.ambientEndModel
    (Prod.map (nativeTubeCoveredParam d.representative n) (capCoveredTime x d)) p u=_
  rw [mfderiv_prodMap
    ((nativeTubeCoveredParam_contMDiff d.representative n p.1).mdifferentiableAt (by simp))
    ((capCoveredTime_smooth x d p.2).mdifferentiableAt (by simp)),capCoveredTime_mfderiv]
  rfl

theorem capCoveredCollarPoint_coordinate_mfderiv (n : ℕ) (p : CapCoveredCollarSource x d)
    (u : TangentSpace CoveredCollarModel p) :
    mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d)
      (capCoveredCollarPoint x d n p)
      (mfderiv CoveredCollarModel (𝓡 4) (capCoveredCollarPoint x d n) p u)=
    mfderiv CoveredCollarModel Completion.ambientEndModel (capCoveredProductParameter x d n) p u := by
  have he : capProductCoordinates x d ∘ capCoveredCollarPoint x d n=
      capCoveredProductParameter x d n := funext (capCoveredCollarPoint_product x d n)
  have h := congrArg (fun f : CapCoveredCollarSource x d →
    KnotHolonomy.Family.KnotComplement.Complement d.representative × Completion.PositiveTime =>
      mfderiv CoveredCollarModel Completion.ambientEndModel f p u) he
  rw [mfderiv_comp p
    ((capProductCoordinates_smooth x d _).mdifferentiableAt (by simp))
    ((capCoveredCollarPoint_smooth x d n p).mdifferentiableAt (by simp))] at h
  exact h

#print axioms capCoveredTime_mfderiv
#print axioms capCoveredCollarPoint_coordinate_mfderiv
end KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredDerivative
