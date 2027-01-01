import KnotHolonomy.ContractRevision20261029.ActualSeamOrientationConstancy

/-! Match the same whole-seam orientation coefficient to the genuine negative
compact collar and the genuine positive physical end. The time inclusions
have their literal identity differential; no orientation convention is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationConstancy

theorem actualOpenTimeMap_mfderiv (U V : TopologicalSpace.Opens ℝ) (f : U → V)
    (hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ f) (hval : ∀ t, (f t).val = t.val)
    (t : U) (v : ℝ) : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t v = v := by
  have he : (Subtype.val : V → ℝ) ∘ f = (Subtype.val : U → ℝ) := funext hval
  have hd := mfderiv_comp t
    (((contMDiff_subtype_val (U := V) (n := ∞)) (f t)).mdifferentiableAt (by simp))
    ((hf t).mdifferentiableAt (by simp))
  rw [he] at hd
  have hv := congrArg (fun L => L v) hd
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) t v =
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : V → ℝ) (f t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t v) at hv
  simpa only [actualOpenTime_mfderiv_val] using hv.symm

theorem actualSphereOpenTimeMap_mfderiv (U V : TopologicalSpace.Opens ℝ) (f : U → V)
    (hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ f) (hval : ∀ t, (f t).val = t.val)
    (p : UnitS3 × U) (v : Model 3 × ℝ) :
    mfderiv ambientEndModel ambientEndModel (Prod.map id f) p v = v := by
  rw [mfderiv_prodMap mdifferentiableAt_id ((hf p.2).mdifferentiableAt (by simp)),mfderiv_id]
  change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f p.2 v.2) = v
  rw [actualOpenTimeMap_mfderiv U V f hf hval]
  rfl

variable {K : Representative} (d : ImmersedDisk K)

def actualPositiveTimeToSeam (t : PositiveTime) : SeamTime d :=
  ⟨t.val,by
    change -globalCollarWidth d < t.val
    have ht : 0 < t.val := t.property
    linarith [(globalCollarWidth_properties d).1]⟩

theorem actualPositiveTimeToSeam_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (actualPositiveTimeToSeam d) := by
  apply (ContMDiff.subtypeVal_comp_iff (seamTimeOpen d) _).mp
  exact contMDiff_subtype_val

theorem actualSeamMap_positive (side : Bool) (p : UnitS3 × PositiveTime) :
    actualSeamMap (d := d) side (p.1,actualPositiveTimeToSeam d p.2) =
      ASDGeometry.openEndMap (d := d) side p := by
  have ht : ¬ (actualPositiveTimeToSeam d p.2).val ≤ 0 := not_le.mpr p.2.property
  cases side <;> simp only [actualSeamMap,ASDGeometry.openEndMap,outerSeam,innerSeam,
    Bool.false_eq_true,if_false,if_true,dite_eq_right ht] <;> rfl

variable (G : Geometry d)

theorem actualSeamFrameOrientationCoefficient_negative (L : Representative) (nu : ℝ)
    (z₀ : Circle) (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : negativeSeamTimeOpen d) :
    actualSeamFrameOrientationCoefficient d G L nu z₀ side x (negativeSeamToSeam d t) =
      actualNegativeCollarOrientationCoefficient d G L nu z₀ side x t := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let j := Prod.map (id : UnitS3 → UnitS3) (negativeSeamToSeam d)
  have hj : ContMDiff ambientEndModel ambientEndModel ∞ j :=
    contMDiff_id.prodMap (negativeSeamToSeam_contMDiff d)
  have he : actualSeamMap (d := d) side ∘ j = ambientCore d ∘ actualNegativeCoreCollar d side :=
    funext (actualNegativeCoreCollar_seam d side)
  have hd (v : Model 3 × ℝ) :
      mfderiv ambientEndModel (𝓡 4) (ambientCore d ∘ actualNegativeCoreCollar d side) (x.val,t) v =
        mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side)
          (x.val,negativeSeamToSeam d t) v := by
    rw [← he,mfderiv_comp (x.val,t)
      ((actualSeamMap_contMDiff G side _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))]
    change mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side) _
      (mfderiv ambientEndModel ambientEndModel j (x.val,t) v) = _
    rw [actualSphereOpenTimeMap_mfderiv _ _ _ (negativeSeamToSeam_contMDiff d) (fun _ => rfl)]
    rfl
  change G.ambientOrientation.topForm
    (actualSeamMap (d := d) side (x.val,negativeSeamToSeam d t))
      (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side)
        (x.val,negativeSeamToSeam d t) (actualBoundaryProductFrame L nu z₀ x i)) = _
  erw [actualNegativeCoreCollar_seam d side (x.val,t)]
  change _ = G.ambientOrientation.topForm (ambientCore d (actualNegativeCoreCollar d side (x.val,t)))
    (fun i => mfderiv ambientEndModel (𝓡 4) (ambientCore d ∘ actualNegativeCoreCollar d side)
      (x.val,t) (actualBoundaryProductFrame L nu z₀ x i))
  simp only [hd]
  rfl

theorem actualSeamFrameOrientationCoefficient_positive (L : Representative) (nu : ℝ)
    (z₀ : Circle) (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualSeamFrameOrientationCoefficient d G L nu z₀ side x (actualPositiveTimeToSeam d t) =
      G.ambientOrientation.topForm (ASDGeometry.openEndMap (d := d) side (x.val,t))
        (fun i => mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side)
          (x.val,t) (actualBoundaryProductFrame L nu z₀ x i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let j := Prod.map (id : UnitS3 → UnitS3) (actualPositiveTimeToSeam d)
  have hj : ContMDiff ambientEndModel ambientEndModel ∞ j :=
    contMDiff_id.prodMap (actualPositiveTimeToSeam_contMDiff d)
  have he : actualSeamMap (d := d) side ∘ j = ASDGeometry.openEndMap (d := d) side :=
    funext (actualSeamMap_positive d side)
  have hd (v : Model 3 × ℝ) :
      mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) (x.val,t) v =
        mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side)
          (x.val,actualPositiveTimeToSeam d t) v := by
    rw [← he,mfderiv_comp (x.val,t)
      ((actualSeamMap_contMDiff G side _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))]
    change mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side) _
      (mfderiv ambientEndModel ambientEndModel j (x.val,t) v) = _
    rw [actualSphereOpenTimeMap_mfderiv _ _ _ (actualPositiveTimeToSeam_contMDiff d) (fun _ => rfl)]
    rfl
  change G.ambientOrientation.topForm
    (actualSeamMap (d := d) side (x.val,actualPositiveTimeToSeam d t))
      (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side)
        (x.val,actualPositiveTimeToSeam d t) (actualBoundaryProductFrame L nu z₀ x i)) = _
  erw [actualSeamMap_positive d side (x.val,t)]
  simp only [hd]
  rfl

theorem actualSeamFrameOrientationSign_value (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : SeamTime d) :
    nativeScalarOrientationSign (actualSeamFrameOrientationCoefficient d G L nu z₀ side x t) =
      if side then 1 else -1 := by
  rw [actualSeamFrameOrientationSign_eq d G L hnu z₀ side x t
    (negativeSeamToSeam d (actualNegativeSeamSeed d)),actualSeamFrameOrientationCoefficient_negative]
  cases side with
  | false =>
      simp only [Bool.false_eq_true,if_false,nativeScalarOrientationSign,
        if_neg (not_lt.mpr (actualNegativeInner_orientation_neg d G L hnu z₀ x _).le)]
  | true =>
      simp only [if_true,nativeScalarOrientationSign,
        if_pos (actualNegativeOuter_orientation_pos d G L hnu z₀ x _)]

/-- Fixed signs of the ORIGINAL physical product frame on the entire positive
end, derived from original core orientation and original seam immersion. -/
theorem actualProductEndOrientationSign_value (nu : ℕ) (hnu : 0 < nu)
    (z₀ : Circle) (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    actualProductEndOrientationSign G nu z₀ side p hp = if side then 1 else -1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualProductEndOrientationSign_eq_ambient]
  have h := actualSeamFrameOrientationSign_value d G (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hnu.ne') z₀ side (ASDGeometry.endBoundaryPoint G side p hp)
    (actualPositiveTimeToSeam d p.2)
  rw [actualSeamFrameOrientationCoefficient_positive] at h
  exact h

#print axioms actualSeamFrameOrientationCoefficient_negative
#print axioms actualSeamFrameOrientationCoefficient_positive
#print axioms actualSeamFrameOrientationSign_value
#print axioms actualProductEndOrientationSign_value
end KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
end
