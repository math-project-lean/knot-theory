import KnotHolonomy.ContractRevision20261029.ActualEndCompactTestExtension

/-! Literal differentiation of the SAME positive-time end readout.
The derivative is transferred using the actual positive-half-line inclusion;
no new time coordinate or regularity of a rough maximal element is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndTimePullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndFields NativeProductEndInverse
open NativeProductEndSmoothOneForm NativeProductEndCartan NativeEndTranslation PositiveWeightSupply
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout

/-- The actual time tangent is exactly the ordinary real derivative under
positive-time restriction. This is used only for genuine smooth test readouts. -/
theorem actualEndTime_deriv_of_positive_readout
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : UnitS3) (t : Completion.PositiveTime)
    (f : ℝ → V) (fTime : V) (hf : HasDerivAt f fTime t.val)
    (F : UnitS3 × Completion.PositiveTime → V)
    (hF : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,V) F (x,t))
    (he : ∀ s : Completion.PositiveTime, f s.val = F (x,s)) :
    fTime = mvfderiv Completion.ambientEndModel F (x,t) (0,1) := by
  have hv : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) t :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ))
      (U := Completion.positiveTimeOpen) (n := ∞)) t).mdifferentiableAt (by simp)
  have hleft := mvfderiv_comp_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
    (g := f) (f := (Subtype.val : Completion.PositiveTime → ℝ)) t
    hf.differentiableAt.mdifferentiableAt hv (1 : ℝ)
  have hright := mvfderiv_comp_apply (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,ℝ))
    (g := F) (f := fun s : Completion.PositiveTime => (x,s)) t hF
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  have hL : mvfderiv 𝓘(ℝ,ℝ) (fun s : Completion.PositiveTime => f s.val) t (1 : ℝ) =
      fTime := by
    calc
      _ = mvfderiv 𝓘(ℝ,ℝ) f t.val
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : Completion.PositiveTime → ℝ) t (1 : ℝ)) := hleft
      _ = fTime := by
        rw [actualPositiveTime_mfderiv_val,mvfderiv_eq_fderiv,hf.hasFDerivAt.fderiv]
        change (1 : ℝ) • fTime = fTime
        exact one_smul _ _
  have hR : mvfderiv 𝓘(ℝ,ℝ) (fun s : Completion.PositiveTime => F (x,s)) t (1 : ℝ) =
      mvfderiv Completion.ambientEndModel F (x,t) (0,1) := by
    calc
      _ = mvfderiv Completion.ambientEndModel F (x,t)
          (mfderiv 𝓘(ℝ,ℝ) Completion.ambientEndModel
            (fun s : Completion.PositiveTime => (x,s)) t (1 : ℝ)) := hright
      _ = _ := by rw [mfderiv_prod_right]; rfl
  exact hL.symm.trans ((congrArg (fun g : Completion.PositiveTime → V =>
    mvfderiv 𝓘(ℝ,ℝ) g t (1 : ℝ)) (funext he)).trans hR)

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The actual end readout of a contraction with any actual smooth
product field is smooth at each physical off-axis end point. Its global
extension is constructed as a germ, not supplied as an assumption. -/
theorem actualEndFieldContraction_contMDiffAt (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (V : (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) →
        TangentSpace Completion.ambientEndModel p)
    (hV : ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle Completion.ambientEndModel _)))
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (nativeProductEndHilbertSection E side
        (fun q => oneFormLinear a q (nativeProductEndPushforward G side anchor V q)))
      (p.1.val,p.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let q := nativeProductEndPoint G side p
  have hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    V hV q ⟨(p.1.val,p.2),rfl⟩
  let TZ : Section E := fun r => oneFormLinear a r (Z r)
  have hTZ : SmoothSection E J TZ := originalOneForm_contraction_smooth E J a ha Z hZ
  have hgZ : ∀ᶠ r in 𝓝 q, TZ r =
      oneFormLinear a r (nativeProductEndPushforward G side anchor V r) := by
    filter_upwards [heZ] with r hr
    exact congrArg (oneFormLinear a r) hr
  have hg := actualHilbertSection_germ E side (p.1.val,p.2) hp TZ
    (fun r => oneFormLinear a r (nativeProductEndPushforward G side anchor V r)) hgZ
  exact (nativeProductEndHilbertSection_contMDiffAt E J side TZ hTZ (p.1.val,p.2) hp).congr_of_eventuallyEq hg.symm

#print axioms actualEndTime_deriv_of_positive_readout
#print axioms actualEndFieldContraction_contMDiffAt
end KnotHolonomy.ContractRevision20261029.ActualEndTimePullback
end
