import KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateSplit
import KnotHolonomy.ContractRevision20261020.NativeProductEndInverse

/-! One genuine global coordinate chart on the actual punctured end.
It combines the original complement coordinates, the unchanged positive
time, and the actual end inclusion.  Its inverse is smooth in the
original manifold structures, without replacing either atlas. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeProductEndCoordinateSplit NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeEndTranslation PositiveWeightSupply

abbrev NativeEndProduct (K : Representative) (side : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
    Completion.PositiveTime

local instance nativeEndProductNonempty (K : Representative) (side : Bool) :
    Nonempty (NativeEndProduct K side) :=
  ⟨(KnotHolonomy.Family.KnotComplement.chosenPoint (ASDGeometry.endKnot (K := K) side),
    ⟨1,by change (0 : ℝ) < 1; norm_num⟩)⟩

def nativeProductEndCoordinates (K : Representative) (z₀ : Circle) (side : Bool)
    (p : NativeEndProduct K side) : Model 4 :=
  nativeEndCoordinateSplit.symm
    (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ p.1,p.2.val)

theorem nativeProductEndCoordinates_contMDiff (K : Representative) (z₀ : Circle) (side : Bool) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,Model 4) ∞
      (nativeProductEndCoordinates K z₀ side) := by
  exact nativeEndCoordinateSplit.symm.contDiff.contMDiff.comp
    (((complementCoordinates_contMDiff (ASDGeometry.endKnot (K := K) side) z₀).comp
      contMDiff_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))

theorem nativeProductEndCoordinates_isOpenEmbedding
    (K : Representative) (z₀ : Circle) (side : Bool) :
    IsOpenEmbedding (nativeProductEndCoordinates K z₀ side) := by
  let C := complementCoordinateDiffeomorph (ASDGeometry.endKnot (K := K) side) z₀
  let U := complementCoordinateOpen (ASDGeometry.endKnot (K := K) side) z₀
  change IsOpenEmbedding (nativeEndCoordinateSplit.symm ∘
    (Prod.map (Subtype.val : U → R3) (Subtype.val : Completion.PositiveTime → ℝ) ∘
      Prod.map C (id : Completion.PositiveTime → Completion.PositiveTime)))
  exact nativeEndCoordinateSplit.symm.toHomeomorph.isOpenEmbedding.comp
    ((U.isOpen.isOpenEmbedding_subtypeVal.prodMap
      Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal).comp
        (C.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id))

def nativeProductEndCoordinateInverse (K : Representative) (z₀ : Circle) (side : Bool) :
    Model 4 → NativeEndProduct K side :=
  ((nativeProductEndCoordinates_isOpenEmbedding K z₀ side).toOpenPartialHomeomorph
    (nativeProductEndCoordinates K z₀ side)).symm

theorem nativeProductEndCoordinateInverse_coordinates
    (K : Representative) (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side) :
    nativeProductEndCoordinateInverse K z₀ side (nativeProductEndCoordinates K z₀ side p) = p :=
  (nativeProductEndCoordinates_isOpenEmbedding K z₀ side).toOpenPartialHomeomorph_left_inv
    (nativeProductEndCoordinates K z₀ side)

theorem nativeProductEndCoordinates_inverse
    (K : Representative) (z₀ : Circle) (side : Bool)
    (z : Model 4) (hz : z ∈ range (nativeProductEndCoordinates K z₀ side)) :
    nativeProductEndCoordinates K z₀ side (nativeProductEndCoordinateInverse K z₀ side z) = z :=
  (nativeProductEndCoordinates_isOpenEmbedding K z₀ side).toOpenPartialHomeomorph_right_inv
    (nativeProductEndCoordinates K z₀ side) hz

/-- Genuine inverse smoothness follows by composing the SAME boundary
coordinate diffeomorphism with the two literal coordinate projections.
Only the open range of this actual coordinate map is used. -/
theorem nativeProductEndCoordinateInverse_contMDiffAt
    (K : Representative) (z₀ : Circle) (side : Bool)
    (z : Model 4) (hz : z ∈ range (nativeProductEndCoordinates K z₀ side)) :
    ContMDiffAt 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞
      (nativeProductEndCoordinateInverse K z₀ side) z := by
  let f := nativeProductEndCoordinateInverse K z₀ side
  let C := complementCoordinateDiffeomorph (ASDGeometry.endKnot (K := K) side) z₀
  let U := complementCoordinateOpen (ASDGeometry.endKnot (K := K) side) z₀
  have he : nativeProductEndCoordinates K z₀ side ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [(nativeProductEndCoordinates_isOpenEmbedding K z₀ side).isOpen_range.mem_nhds hz]
      with y hy
    exact nativeProductEndCoordinates_inverse K z₀ side y hy
  have he₁ : (fun y => complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ (f y).1)
      =ᶠ[𝓝 z] (fun y => (nativeEndCoordinateSplit y).1) := by
    filter_upwards [he] with y hy
    have h := congrArg (fun v => (nativeEndCoordinateSplit v).1) hy
    simpa only [Function.comp_apply,nativeProductEndCoordinates,
      ContinuousLinearEquiv.apply_symm_apply,id_eq] using h
  have he₂ : (fun y => (f y).2.val) =ᶠ[𝓝 z] (fun y => (nativeEndCoordinateSplit y).2) := by
    filter_upwards [he] with y hy
    have h := congrArg (fun v => (nativeEndCoordinateSplit v).2) hy
    simpa only [Function.comp_apply,nativeProductEndCoordinates,
      ContinuousLinearEquiv.apply_symm_apply,id_eq] using h
  have h₁ : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,R3) ∞ (fun y => C (f y).1) z := by
    apply (ContMDiffAt.subtypeVal_comp_iff U (fun y => C (f y).1) z).mp
    exact (nativeEndCoordinateSplit.contDiff.fst.contMDiff z).congr_of_eventuallyEq he₁
  have h₂ : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ (fun y => (f y).2) z := by
    apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (fun y => (f y).2) z).mp
    exact (nativeEndCoordinateSplit.contDiff.snd.contMDiff z).congr_of_eventuallyEq he₂
  have hfirst : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 3) ∞ (fun y => (f y).1) z := by
    have h := (C.symm.contMDiffAt).comp z h₁
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => (C.symm_apply_apply (f y).1).symm)
  exact hfirst.prodMk h₂

theorem nativeProductEndCoordinates_mfderiv
    (K : Representative) (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side)
    (v : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel 𝓘(ℝ,Model 4)
      (nativeProductEndCoordinates K z₀ side) p v =
      nativeEndCoordinateSplit.symm
        (complementCoordinateDerivativeEquiv (ASDGeometry.endKnot (K := K) side) z₀ p.1 v.1,v.2) := by
  change Model 3 × ℝ at v
  have hc := ((complementCoordinates_contMDiff (ASDGeometry.endKnot (K := K) side) z₀) p.1).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) p.2 :=
    ((contMDiff_subtype_val (U := Completion.positiveTimeOpen) (n := ∞)) p.2).mdifferentiableAt (by simp)
  have hpair : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,R3 × ℝ)
      (fun y : NativeEndProduct K side =>
        (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1,y.2.val)) p :=
    (hc.comp p mdifferentiableAt_fst).prodMk_space
      (ht.comp p mdifferentiableAt_snd)
  have hpairD : mfderiv Completion.ambientEndModel 𝓘(ℝ,R3 × ℝ)
      (fun y : NativeEndProduct K side =>
        (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1,y.2.val)) p =
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,R3)
        (fun y : NativeEndProduct K side =>
          complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1) p).prod
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
        (fun y : NativeEndProduct K side => y.2.val) p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mfderiv_prodMk (hc.comp p mdifferentiableAt_fst)
      (ht.comp p mdifferentiableAt_snd)
  change mfderiv Completion.ambientEndModel 𝓘(ℝ,Model 4)
    (nativeEndCoordinateSplit.symm ∘ (fun y : NativeEndProduct K side =>
      (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1,y.2.val))) p v = _
  have hcomp := congrArg (fun L => L v)
    (mfderiv_comp p nativeEndCoordinateSplit.symm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hpair)
  have hcoord : mfderiv Completion.ambientEndModel 𝓘(ℝ,R3)
      (fun y : NativeEndProduct K side =>
        complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1) p v =
      complementCoordinateDerivativeEquiv (ASDGeometry.endKnot (K := K) side) z₀ p.1 v.1 := by
    have h := congrArg (fun L => L v) (mfderiv_comp p hc
      (mdifferentiableAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))))
    rw [mfderiv_fst] at h
    change mfderiv Completion.ambientEndModel 𝓘(ℝ,R3)
      (fun y : NativeEndProduct K side =>
        complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1) p v =
      mfderiv (𝓡 3) 𝓘(ℝ,R3)
        (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀) p.1 v.1 at h
    exact h
  have htime : mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (fun y : NativeEndProduct K side => y.2.val) p v = v.2 := by
    have h := congrArg (fun L => L v) (mfderiv_comp p ht
      (mdifferentiableAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ))))
    rw [mfderiv_snd] at h
    change mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (fun y : NativeEndProduct K side => y.2.val) p v =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
        (Subtype.val : Completion.PositiveTime → ℝ) p.2 v.2 at h
    exact h.trans (actualPositiveTime_mfderiv_val p.2 v.2)
  have hpairv : (mfderiv Completion.ambientEndModel 𝓘(ℝ,R3 × ℝ)
      (fun y : NativeEndProduct K side =>
        (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ y.1,y.2.val)) p v : R3 × ℝ) =
      (complementCoordinateDerivativeEquiv (ASDGeometry.endKnot (K := K) side) z₀ p.1 v.1,v.2) := by
    apply (congrArg (fun L => L v) hpairD).trans
    exact Prod.ext hcoord htime
  have hlinear (w : R3 × ℝ) :
      mfderiv 𝓘(ℝ,R3 × ℝ) 𝓘(ℝ,Model 4) nativeEndCoordinateSplit.symm
        (complementCoordinates (ASDGeometry.endKnot (K := K) side) z₀ p.1,p.2.val) w =
          nativeEndCoordinateSplit.symm w := by
    rw [mfderiv_eq_fderiv,nativeEndCoordinateSplit.symm.hasFDerivAt.fderiv]
    rfl
  apply hcomp.trans
  exact (hlinear _).trans (congrArg nativeEndCoordinateSplit.symm hpairv)

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativeProductEndPoint_isOpenEmbedding (side : Bool) :
    IsOpenEmbedding (nativeProductEndPoint G side) := by
  apply IsOpenEmbedding.of_comp (nativeProductEndPoint G side)
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  change IsOpenEmbedding (ASDGeometry.openEndMap (d := d) side ∘
    Prod.map (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) → UnitS3) (id : Completion.PositiveTime → _))
  exact (actualOpenEnd_isOpenEmbedding G side).comp
    ((KnotHolonomy.Family.KnotComplement.complementOpen
      (ASDGeometry.endKnot (K := K) side)).isOpen.isOpenEmbedding_subtypeVal.prodMap
        IsOpenEmbedding.id)

def nativeProductEndPhysicalChart (z₀ : Circle) (side : Bool) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) :=
  ((nativeProductEndCoordinates_isOpenEmbedding K z₀ side).toOpenPartialHomeomorph
    (nativeProductEndCoordinates K z₀ side)).symm.trans
    ((nativeProductEndPoint_isOpenEmbedding G side).toOpenPartialHomeomorph
      (nativeProductEndPoint G side))

theorem nativeProductEndPhysicalChart_apply (z₀ : Circle) (side : Bool) (z : Model 4) :
    nativeProductEndPhysicalChart G z₀ side z =
      nativeProductEndPoint G side (nativeProductEndCoordinateInverse K z₀ side z) := rfl

theorem nativeProductEndPhysicalChart_source (z₀ : Circle) (side : Bool) :
    (nativeProductEndPhysicalChart G z₀ side).source =
      range (nativeProductEndCoordinates K z₀ side) := by
  simp only [nativeProductEndPhysicalChart,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem nativeProductEndPhysicalChart_coordinates
    (z₀ : Circle) (side : Bool) (p : NativeEndProduct K side) :
    nativeProductEndPhysicalChart G z₀ side (nativeProductEndCoordinates K z₀ side p) =
      nativeProductEndPoint G side p := by
  rw [nativeProductEndPhysicalChart_apply,nativeProductEndCoordinateInverse_coordinates]

theorem nativeProductEndPhysicalChart_contMDiffOn (z₀ : Circle) (side : Bool) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (nativeProductEndPhysicalChart G z₀ side)
      (nativeProductEndPhysicalChart G z₀ side).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro z hz
  rw [nativeProductEndPhysicalChart_source] at hz
  exact (((nativeProductEndPoint_contMDiff G side)
    (nativeProductEndCoordinateInverse K z₀ side z)).comp z
      (nativeProductEndCoordinateInverse_contMDiffAt K z₀ side z hz)).contMDiffWithinAt

/-- The actual pullback metric is the literal original patched cone
metric plus the unchanged time product, on the stipulated t > 1 end. -/
theorem nativeProductEndPoint_metric (nu : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (side : Bool)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (v w : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    D.metric.tensor (nativeProductEndPoint G side p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p v)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p w) =
      v.2 * w.2 + patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) p.1 v.1 w.1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [nativeProductEndPoint_mfderiv,nativeProductEndPoint_mfderiv]
  have h := hD.2.2 side (p.1.val,p.2) ht
    ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property)
    ((mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1) v.1,v.2)
    ((mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1) w.1,w.2)
  change D.metric.tensor (nativeProductEndPoint G side p) _ _ =
    v.2 * w.2 + patchedConeInner (ASDGeometry.endKnot (K := K) side) (nu : ℝ) p.1
      ((mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1).inverse
        ((mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1) v.1))
      ((mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1).inverse
        ((mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K := K) side) → UnitS3) p.1) w.1)) at h
  rw [(NativeEndParameterGeometry.boundaryInclusion_isInvertible
    (ASDGeometry.endKnot (K := K) side) p.1).inverse_apply_self,
    (NativeEndParameterGeometry.boundaryInclusion_isInvertible
      (ASDGeometry.endKnot (K := K) side) p.1).inverse_apply_self] at h
  exact h

#print axioms nativeProductEndCoordinateInverse_contMDiffAt
#print axioms nativeProductEndPhysicalChart_contMDiffOn
#print axioms nativeProductEndPoint_metric

end KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
