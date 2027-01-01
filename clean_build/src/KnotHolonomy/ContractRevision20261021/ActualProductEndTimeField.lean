import KnotHolonomy.ContractRevision20261020.NativeProductEndFields

/-!
The literal outward-time field on the SAME original end. Its smoothness is
derived from the actual PositiveTime inclusion and the actual inverse end map.
The metric identities below use only the retained ProductEndNormalForm on t>1.
No full-cover regularity of the attached time, preferred normal form of the
boundary connection, or new Raw input is assumed. SOURCE-ONLY until audited.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductVectorField NativeEndParameterGeometry NativeEndTranslation PositiveWeightSupply

/-- The ordinary tangent component 1 is smooth on the actual open positive
half-line. The proof transports the constant field by its actual inclusion;
it does not assume a special tangent-bundle topology. -/
theorem actualPositiveTime_unit_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
      (fun t : Completion.PositiveTime =>
        (⟨t,(show TangentSpace 𝓘(ℝ,ℝ) t from (1 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ,ℝ) Completion.PositiveTime)) := by
  let f : Completion.PositiveTime → ℝ := Subtype.val
  let U : (r : ℝ) → TangentSpace 𝓘(ℝ,ℝ) r := fun _ => (1 : ℝ)
  have hU : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
      (fun r => (⟨r,U r⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hi (t : Completion.PositiveTime) :
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact (actualPositiveTime_mfderiv_val t v).symm
  have he (t : Completion.PositiveTime) :
      _root_.VectorField.mpullback 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f U t = (1 : ℝ) := by
    have h := (hi t).self_apply_inverse (1 : ℝ)
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t
      (_root_.VectorField.mpullback 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f U t) = 1 at h
    rw [actualPositiveTime_mfderiv_val] at h
    exact h
  intro t
  have hs := (hU (f t)).mpullback_vectorField_preimage
    ((contMDiff_subtype_val (U := Completion.positiveTimeOpen) (n := ∞)) t)
    (hi t) (by simp)
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun r =>
    congrArg (fun z : TangentSpace 𝓘(ℝ,ℝ) r =>
      (⟨r,z⟩ : TangentBundle 𝓘(ℝ,ℝ) Completion.PositiveTime)) (he r).symm)

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The SAME product tangent vector (0,1) is a genuine smooth field. -/
theorem actualProductEndTimeLift_contMDiff (side : Bool) :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime =>
        (⟨p,(0,1)⟩ : TangentBundle Completion.ambientEndModel _)) := by
  have h0 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) =>
        (⟨x,(0 : TangentSpace (𝓡 3) x)⟩ : TangentBundle (𝓡 3) _)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))).comp
    ((h0.comp contMDiff_fst).prodMk (actualPositiveTime_unit_contMDiff.comp contMDiff_snd))

def actualOutwardTimeField (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q :=
  nativeProductEndPushforward G side anchor (fun _ => (0,1)) q

theorem actualOutwardTimeField_atPoint (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualOutwardTimeField G side anchor (nativeProductEndPoint G side p) =
      ASDGeometry.endVector G side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property) (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualOutwardTimeField,nativeProductEndPushforward_atPoint,
    nativeProductEndPoint_mfderiv]
  simp only [map_zero]

theorem actualOutwardTimeField_contMDiffAt (side : Bool)
    (anchor : physicalEndOpen G side) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,actualOutwardTimeField G side anchor y⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact nativeProductEndPushforward_contMDiffAt G side anchor _
    (actualProductEndTimeLift_contMDiff (K := K) side) q hq

/-- Actual spatial fields commute with the actual outward-time field,
before any metric or boundary connection is used. -/
theorem actualSpatial_time_bracket_zero (side : Bool)
    (anchor : physicalEndOpen G side)
    (X : (x : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) x)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 3) _)))
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    _root_.VectorField.mlieBracket (𝓡 4)
      (nativeProductEndPushforward G side anchor (fun q => (X q.1,0)))
      (actualOutwardTimeField G side anchor) (nativeProductEndPoint G side p) = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change _root_.VectorField.mlieBracket (𝓡 4)
    (nativeProductEndPushforward G side anchor (fun q => (X q.1,0)))
    (nativeProductEndPushforward G side anchor (fun _ => (0,1)))
    (nativeProductEndPoint G side p) = 0
  rw [nativeProductEndPushforward_mlieBracket G side anchor _ _
    (nativeProductEndLeftLift_contMDiff side X hX)
    (actualProductEndTimeLift_contMDiff (K := K) side) _ ⟨(p.1.val,p.2),rfl⟩,
    nativeProductEndPushforward_atPoint]
  rw [mlieBracket_mixed_lift (𝓡 3) 𝓘(ℝ,ℝ) X (fun _ => (1 : ℝ)) p
    ((hX p.1).mdifferentiableAt (by simp))
    ((actualPositiveTime_unit_contMDiff p.2).mdifferentiableAt (by simp)),map_zero]

variable {nu : ℕ} (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.MetricConditions G nu D)

include hD in
/-- The derivative of the actual point map has the literal product metric
on every original tangent vector; the boundary inverse is the proved one. -/
theorem actualProductEndPoint_metric (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (v w : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p v)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p w) =
      v.2*w.2 + patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
        p.1 v.1 w.1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let inc := mfderiv (𝓡 3) (𝓡 3)
    (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1
  have hi := boundaryInclusion_isInvertible (ASDGeometry.endKnot (K := K) side) p.1
  calc
    D.metric.tensor (nativeProductEndPoint G side p)
        (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p v)
        (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p w) =
      D.metric.tensor (ASDGeometry.endPoint G side (p.1.val,p.2) hp)
        (ASDGeometry.endVector G side (p.1.val,p.2) hp (inc v.1,v.2))
        (ASDGeometry.endVector G side (p.1.val,p.2) hp (inc w.1,w.2)) :=
      congrArg₂ (fun a b : TangentSpace (𝓡 4) (nativeProductEndPoint G side p) =>
        D.metric.tensor (nativeProductEndPoint G side p) a b)
        (nativeProductEndPoint_mfderiv G side p v)
        (nativeProductEndPoint_mfderiv G side p w)
    _ = v.2*w.2 + patchedConeInner _ _ p.1
        (inc.inverse (inc v.1)) (inc.inverse (inc w.1)) :=
      hD.2.2 side (p.1.val,p.2) ht hp (inc v.1,v.2) (inc w.1,w.2)
    _ = _ := by rw [hi.inverse_apply_self,hi.inverse_apply_self]

include hD in
theorem actualOutwardTime_metric_pair (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (v : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (actualOutwardTimeField G side anchor (nativeProductEndPoint G side p))
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p v) = v.2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualOutwardTimeField,nativeProductEndPushforward_atPoint,
    actualProductEndPoint_metric G D hD side p ht]
  simp only [one_mul,actualPatchedConeInner_zero_left,add_zero]

include hD in
theorem actualOutwardTime_metric_unit (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (actualOutwardTimeField G side anchor (nativeProductEndPoint G side p))
      (actualOutwardTimeField G side anchor (nativeProductEndPoint G side p)) = 1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualOutwardTimeField_atPoint]
  exact actualProductEndMetric_time_unit G D hD side (p.1.val,p.2) ht _

include hD in
/-- The actual unit time field is dual to the SAME original attached-time
covector on every physical tangent vector. This is an ordinary punctured-end
identity. It does not assert full-cover smoothness of that scalar. -/
theorem actualOutwardTime_dual_attachedTime (side : Bool)
    (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (X : TangentSpace (𝓡 4) (nativeProductEndPoint G side p)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (actualOutwardTimeField G side anchor (nativeProductEndPoint G side p)) X =
      mvfderiv (𝓡 4) (actualComplementTime G) (nativeProductEndPoint G side p) X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hp : ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) ∉
      range (Completion.surfaceMap d) :=
    (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr (by exact p.1.property)
  obtain ⟨v,rfl⟩ := actualEndVector_surjective G side (p.1.val,p.2) hp X
  calc
    D.metric.tensor (nativeProductEndPoint G side p)
        (actualOutwardTimeField G side anchor (nativeProductEndPoint G side p))
        (ASDGeometry.endVector G side (p.1.val,p.2) hp v) =
      D.metric.tensor (ASDGeometry.endPoint G side (p.1.val,p.2) hp)
        (ASDGeometry.endVector G side (p.1.val,p.2) hp (0,1))
        (ASDGeometry.endVector G side (p.1.val,p.2) hp v) :=
      congrArg (fun a : TangentSpace (𝓡 4) (nativeProductEndPoint G side p) =>
        D.metric.tensor (nativeProductEndPoint G side p) a
          (ASDGeometry.endVector G side (p.1.val,p.2) hp v))
        (actualOutwardTimeField_atPoint G side anchor p)
    _ = v.2 := by
      simpa only [ASDGeometry.endSpatialVector,map_zero,actualPatchedConeInner_zero_left,
        one_mul,add_zero] using (hD.2.2 side (p.1.val,p.2) ht hp (0,1) v)
    _ = mvfderiv (𝓡 4) (actualComplementTime G) (nativeProductEndPoint G side p)
        (ASDGeometry.endVector G side (p.1.val,p.2) hp v) :=
      (actualComplementTime_endVector G side (p.1.val,p.2) hp v).symm

#print axioms actualPositiveTime_unit_contMDiff
#print axioms actualSpatial_time_bracket_zero
#print axioms actualProductEndPoint_metric
#print axioms actualOutwardTime_metric_pair
#print axioms actualOutwardTime_dual_attachedTime

end KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
