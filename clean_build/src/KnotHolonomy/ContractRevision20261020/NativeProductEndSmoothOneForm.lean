import KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
import KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm

/-! The literal spatial restriction of the original perturbation is an
actual native smooth one-form for every original smooth core tensor.
Its point map, derivative, adjoint frame and values are all the retained
original objects.  No smooth slice or substitute one-form is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open NativeEndHilbertAlongMap NativeProductEndElectricForm NativeProductEndAdjointFrame
open NativeEndTranslation NativeEndParameterGeometry NativeCovariantCalculus PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The original end point, with the original knot complement as spatial
factor. It is defined on the entire punctured product source. -/
def nativeProductEndPoint (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property)

theorem nativeProductEndPoint_contMDiff (side : Bool) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (nativeProductEndPoint G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen (nativeProductEndPoint G side)).mp
  exact (actualOpenEnd_isImmersion G side).contMDiff.comp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The derivative of the actual product map is exactly the original
endVector, with the actual boundary inclusion in its spatial slot. -/
theorem nativeProductEndPoint_mfderiv (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (X : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p X =
      ASDGeometry.endVector G side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property)
        ((mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1) X.1,X.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := nativeProductEndPoint G side
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let b := fun y : KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime => (y.1.val,y.2)
  have hf := (nativeProductEndPoint_contMDiff G side p).mdifferentiableAt (by simp)
  have hi := ((actualComplement_inclusion_contMDiff G) (f p)).mdifferentiableAt (by simp)
  have hincSmooth : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) := contMDiff_subtype_val
  have hinc : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1 :=
    (hincSmooth p.1).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel b p :=
    (hinc.comp p mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have ho := ((actualOpenEnd_isImmersion G side).contMDiff (b p)).mdifferentiableAt (by simp)
  have hd : mfderiv Completion.ambientEndModel (𝓡 4) (inc ∘ f) p =
      mfderiv Completion.ambientEndModel (𝓡 4)
        (ASDGeometry.openEndMap (d := d) side ∘ b) p := rfl
  rw [mfderiv_comp p hi hf,mfderiv_comp p ho hb] at hd
  have hv := congrArg (fun L => L X) hd
  have hbX : mfderiv Completion.ambientEndModel Completion.ambientEndModel b p X =
      ((mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1) X.1,X.2) := by
    have he := mfderiv_prodMap (p := p) hinc
      (show MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
        (id : Completion.PositiveTime → Completion.PositiveTime) p.2 from mdifferentiableAt_id)
    rw [mfderiv_id] at he
    exact congrArg (fun L : TangentSpace Completion.ambientEndModel p →L[ℝ]
      TangentSpace Completion.ambientEndModel (b p) => L X) he
  change mfderiv (𝓡 4) (𝓡 4) inc (f p)
      (mfderiv Completion.ambientEndModel (𝓡 4) f p X) =
    mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
      (b p) (mfderiv Completion.ambientEndModel Completion.ambientEndModel b p X) at hv
  rw [hbX] at hv
  change mfderiv Completion.ambientEndModel (𝓡 4) f p X =
    (mfderiv (𝓡 4) (𝓡 4) inc (f p)).inverse _
  rw [← hv]
  exact ((actualComplement_inclusion_isInvertible G (f p)).inverse_apply_self _).symm

/-- The point map for the literal fixed-time original slice. -/
def nativeProductEndSlicePoint (side : Bool) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    ASDGeometry.Complement G := nativeProductEndPoint G side (x,t)

theorem nativeProductEndSlicePoint_contMDiff (side : Bool) (t : Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 3) (𝓡 4) ∞ (nativeProductEndSlicePoint G side t) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (nativeProductEndPoint_contMDiff G side).comp (contMDiff_id.prodMk contMDiff_const)

theorem nativeProductEndSlicePoint_mfderiv (side : Bool) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv (𝓡 3) (𝓡 4) (nativeProductEndSlicePoint G side t) x X =
      nativeProductEndSpatialLift (G := G) side (x.val,t)
        ((nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property) X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h := congrArg (fun L => L X) (mfderiv_comp x
    ((nativeProductEndPoint_contMDiff G side (x,t)).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
    mfderiv_id,mfderiv_const] at h
  change mfderiv (𝓡 3) (𝓡 4) (nativeProductEndSlicePoint G side t) x X =
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) (x,t) (X,0) at h
  rw [nativeProductEndPoint_mfderiv] at h
  exact h

variable (E : FramedSU2Bundle.{u} d G)

/-- The spatial restriction of the SAME original one-form. -/
def nativeProductEndSpatialOneForm (a : CovariantTensor E 1) (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    TangentSpace (𝓡 3) x →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  (nativeProductEndHilbertFrame E side (x.val,t) hp).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((oneFormLinear a (nativeProductEndSlicePoint G side t x)).comp
      (nativeProductEndSpatialLift (G := G) side (x.val,t) hp))

theorem nativeProductEndSpatialOneForm_apply (a : CovariantTensor E 1) (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    nativeProductEndSpatialOneForm G E a side t x X =
      nativeEndHilbertCoefficient E side (nativeProductEndSlicePoint G side t x)
        (a (nativeProductEndSlicePoint G side t x) (fun _ =>
          nativeProductEndSpatialLift (G := G) side (x.val,t)
            ((nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property) X)) := by
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  let L := nativeProductEndSpatialLift (G := G) side (x.val,t) hp
  have hc := nativeEndHilbertCoefficient_product E side (x.val,t) hp
    (a q (fun _ => L X))
  exact (congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp)
    (oneFormLinear_apply a q (L X))).trans hc.symm

variable (J : ASDAdjoint.Geometry E)

/-- The original SmoothTensor predicate supplies genuine smoothness of
the same spatial restriction in the native tangent Hom bundle. -/
theorem nativeProductEndSpatialOneForm_evaluation_contMDiff
    (a : CovariantTensor E 1) (side : Bool) (t : Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel a →
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3)
          (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) =>
        nativeProductEndSpatialOneForm G E a side t z.proj z.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha z
  let f := nativeProductEndSlicePoint G side t
  have hf := nativeProductEndSlicePoint_contMDiff G side t
  have hbase : ContMDiff (𝓡 3).tangent (𝓡 4) ∞
      (fun y : TangentBundle (𝓡 3)
          (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) =>
        f y.proj) := hf.comp (Bundle.contMDiff_proj _)
  have hvec := hf.contMDiff_tangentMap (m := ∞) (by simp)
  have h := nativeEndTensorCoefficient_along_contMDiffAt E J side a
    (fun y : TangentBundle (𝓡 3)
      (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) => f y.proj)
    (fun _ y => mfderiv (𝓡 3) (𝓡 4) f y.proj y.2) z
    ⟨(z.proj.val,t),rfl⟩ ha (hbase z) (fun _ => hvec z)
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  change nativeProductEndSpatialOneForm G E a side t y.proj y.2 =
    nativeEndHilbertCoefficient E side (nativeProductEndSlicePoint G side t y.proj)
      (a (nativeProductEndSlicePoint G side t y.proj) (fun _ =>
        mfderiv (𝓡 3) (𝓡 4) (nativeProductEndSlicePoint G side t) y.proj y.2))
  exact (nativeProductEndSpatialOneForm_apply G E a side t y.proj y.2).trans
    (congrArg (fun v : TangentSpace (𝓡 4) (nativeProductEndSlicePoint G side t y.proj) =>
      nativeEndHilbertCoefficient E side (nativeProductEndSlicePoint G side t y.proj)
        (a (nativeProductEndSlicePoint G side t y.proj) (fun _ => v)))
      (nativeProductEndSlicePoint_mfderiv G side t y.proj y.2).symm)

/-- An actual original native smooth one-form, whose underlying field is
definitionally the literal spatial restriction. -/
def nativeProductEndSpatialSmoothOneForm
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (side : Bool) (t : Completion.PositiveTime) :
    ConeSmoothOneForm (ASDGeometry.endKnot (K := K) side) SU2HilbertTrace.HilbertSU2 := by
  refine ⟨nativeProductEndSpatialOneForm G E a side t,?_⟩
  exact tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
    (nativeProductEndSpatialOneForm_evaluation_contMDiff G E J a side t ha)

#print axioms nativeProductEndPoint_mfderiv
#print axioms nativeProductEndSpatialOneForm_evaluation_contMDiff
#print axioms nativeProductEndSpatialSmoothOneForm

end KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
