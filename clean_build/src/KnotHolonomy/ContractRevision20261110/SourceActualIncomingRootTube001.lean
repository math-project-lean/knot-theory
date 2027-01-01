import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001

/-!
A genuine smooth inverse for the incoming root-sphere parameter, including
its zero normal section. It is the original unknot tubular diffeomorphism
after the actual local unit complex rotation beta/alpha. Both directions
are explicit and independent of the nonlinear lift to S.atlas or any
metric constructed from that lift.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Manifold Metric
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootTube001

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SourceActualIncomingFrameCircle001 SourceActualIncomingFrameRoot001
open SourceActualIncomingRootBallParameter001
local notation "V2" => KnotHolonomy.Dots.SharedGeometry.E2
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

def incomingRootFibreCoefficient (n : ℕ) (hn : 0 < n) (s₀ s : Circle) : ℂ :=
  incomingCircleFrameRoot n hn s₀ s / incomingFrameCoefficient s

theorem incomingRootFibreCoefficient_norm (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) : ‖incomingRootFibreCoefficient n hn s₀ s‖ = 1 := by
  rw [incomingRootFibreCoefficient, norm_div, incomingCircleFrameRoot_norm n hn s₀ s hs,
    incomingFrameCoefficient_norm, div_self one_ne_zero]

theorem incomingRootFibreCoefficient_ne_zero (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) : incomingRootFibreCoefficient n hn s₀ s ≠ 0 := by
  intro h
  have hh := incomingRootFibreCoefficient_norm n hn s₀ s hs
  rw [h, norm_zero] at hh
  norm_num at hh

theorem incomingRootFibreCoefficient_smoothAt (n : ℕ) (hn : 0 < n) (s₀ s : Circle)
    (hs : s ∈ incomingCircleRootDomain s₀) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (incomingRootFibreCoefficient n hn s₀) s := by
  have hinv : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹) (incomingFrameCoefficient s) :=
    contDiffAt_id.fun_inv (incomingFrameCoefficient_ne_zero s)
  have hi : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun t => (incomingFrameCoefficient t)⁻¹) s :=
    hinv.comp_contMDiffAt incomingFrameCoefficient_smooth.contMDiffAt
  change ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
    (fun t => incomingCircleFrameRoot n hn s₀ t * (incomingFrameCoefficient t)⁻¹) s
  exact contDiff_mul.contDiffAt.comp_contMDiffAt
    ((incomingCircleFrameRoot_smoothAt n hn s₀ s hs).prodMk_space hi)

def incomingRootUntwistedChart (s₀ : Circle) : OpenPartialHomeomorph Source S3 :=
  (tubularHomeomorph unknotRepresentative).restrOpen
    {q | q.1 ∈ incomingCircleRootDomain s₀}
    ((incomingCircleRootDomain s₀).isOpen.preimage continuous_fst)

def incomingRootTubeDomain (s₀ : Circle) : TopologicalSpace.Opens Source :=
  ⟨(incomingRootUntwistedChart s₀).source, (incomingRootUntwistedChart s₀).open_source⟩

theorem incomingRootTubeDomain_iff (s₀ : Circle) (q : Source) :
    q ∈ incomingRootTubeDomain s₀ ↔
      ‖q.2‖ < tubeRadius unknotRepresentative ∧ q.1 ∈ incomingCircleRootDomain s₀ := Iff.rfl

def incomingRootSphereImage (s₀ : Circle) : TopologicalSpace.Opens S3 :=
  ⟨(incomingRootUntwistedChart s₀).target, (incomingRootUntwistedChart s₀).open_target⟩

def incomingRootTubeTwistMap (n : ℕ) (hn : 0 < n) (s₀ : Circle) (q : Source) : Source :=
  (q.1, Complex.orthonormalBasisOneI.repr
    (incomingRootFibreCoefficient n hn s₀ q.1 * Complex.orthonormalBasisOneI.repr.symm q.2))

def incomingRootTubeTwistInverse (n : ℕ) (hn : 0 < n) (s₀ : Circle) (q : Source) : Source :=
  (q.1, Complex.orthonormalBasisOneI.repr
    ((incomingRootFibreCoefficient n hn s₀ q.1)⁻¹ * Complex.orthonormalBasisOneI.repr.symm q.2))

theorem incomingRootTubeTwistMap_norm (n : ℕ) (hn : 0 < n) (s₀ : Circle) (q : Source)
    (hq : q.1 ∈ incomingCircleRootDomain s₀) :
    ‖(incomingRootTubeTwistMap n hn s₀ q).2‖ = ‖q.2‖ := by
  simp only [incomingRootTubeTwistMap, Complex.orthonormalBasisOneI.repr.norm_map, norm_mul,
    incomingRootFibreCoefficient_norm n hn s₀ q.1 hq, one_mul,
    Complex.orthonormalBasisOneI.repr.symm.norm_map]

theorem incomingRootTubeTwistInverse_norm (n : ℕ) (hn : 0 < n) (s₀ : Circle) (q : Source)
    (hq : q.1 ∈ incomingCircleRootDomain s₀) :
    ‖(incomingRootTubeTwistInverse n hn s₀ q).2‖ = ‖q.2‖ := by
  simp only [incomingRootTubeTwistInverse, Complex.orthonormalBasisOneI.repr.norm_map, norm_mul,
    norm_inv, incomingRootFibreCoefficient_norm n hn s₀ q.1 hq, inv_one, one_mul,
    Complex.orthonormalBasisOneI.repr.symm.norm_map]

def incomingRootTwist (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) : incomingRootTubeDomain s₀ :=
  ⟨incomingRootTubeTwistMap n hn s₀ q.val, by
    change ‖(incomingRootTubeTwistMap n hn s₀ q.val).2‖ < tubeRadius unknotRepresentative ∧ _
    exact ⟨(incomingRootTubeTwistMap_norm n hn s₀ q.val q.property.2).trans_lt q.property.1,
      q.property.2⟩⟩

def incomingRootUntwist (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) : incomingRootTubeDomain s₀ :=
  ⟨incomingRootTubeTwistInverse n hn s₀ q.val, by
    change ‖(incomingRootTubeTwistInverse n hn s₀ q.val).2‖ < tubeRadius unknotRepresentative ∧ _
    exact ⟨(incomingRootTubeTwistInverse_norm n hn s₀ q.val q.property.2).trans_lt q.property.1,
      q.property.2⟩⟩

theorem incomingRootUntwist_twist (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) :
    incomingRootUntwist n hn s₀ (incomingRootTwist n hn s₀ q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change Complex.orthonormalBasisOneI.repr
      ((incomingRootFibreCoefficient n hn s₀ q.val.1)⁻¹ *
        Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr
          (incomingRootFibreCoefficient n hn s₀ q.val.1 * Complex.orthonormalBasisOneI.repr.symm q.val.2))) = q.val.2
    rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply, ← mul_assoc,
      inv_mul_cancel₀ (incomingRootFibreCoefficient_ne_zero n hn s₀ q.val.1 q.property.2), one_mul,
      Complex.orthonormalBasisOneI.repr.apply_symm_apply]

theorem incomingRootTwist_untwist (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) :
    incomingRootTwist n hn s₀ (incomingRootUntwist n hn s₀ q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change Complex.orthonormalBasisOneI.repr
      (incomingRootFibreCoefficient n hn s₀ q.val.1 *
        Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr
          ((incomingRootFibreCoefficient n hn s₀ q.val.1)⁻¹ * Complex.orthonormalBasisOneI.repr.symm q.val.2))) = q.val.2
    rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply, ← mul_assoc,
      mul_inv_cancel₀ (incomingRootFibreCoefficient_ne_zero n hn s₀ q.val.1 q.property.2), one_mul,
      Complex.orthonormalBasisOneI.repr.apply_symm_apply]

theorem incomingRootFibreCoefficient_restrict_smooth (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun q : incomingRootTubeDomain s₀ => incomingRootFibreCoefficient n hn s₀ q.val.1) := by
  have hfst : ContMDiff sourceModel (𝓡 1) ∞ (Prod.fst : Source → Circle) := contMDiff_fst
  have hphase : ContMDiff sourceModel (𝓡 1) ∞
      (fun q : incomingRootTubeDomain s₀ => q.val.1) :=
    hfst.comp contMDiff_subtype_val
  intro q
  exact ContMDiffAt.comp q
    (g := incomingRootFibreCoefficient n hn s₀)
    (f := fun p : incomingRootTubeDomain s₀ => p.val.1)
    (incomingRootFibreCoefficient_smoothAt n hn s₀ q.val.1 q.property.2) (hphase q)

theorem incomingRootTwist_smooth (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    ContMDiff sourceModel sourceModel ∞ (incomingRootTwist n hn s₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingRootTubeDomain s₀) _).mp
  have hnormal : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun q : incomingRootTubeDomain s₀ => Complex.orthonormalBasisOneI.repr.symm q.val.2) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_snd.comp contMDiff_subtype_val)
  have hmul := contDiff_mul.comp_contMDiff
    ((incomingRootFibreCoefficient_restrict_smooth n hn s₀).prodMk_space hnormal)
  exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp
      hmul)

theorem incomingRootUntwist_smooth (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    ContMDiff sourceModel sourceModel ∞ (incomingRootUntwist n hn s₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (incomingRootTubeDomain s₀) _).mp
  have hnormal : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun q : incomingRootTubeDomain s₀ => Complex.orthonormalBasisOneI.repr.symm q.val.2) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_snd.comp contMDiff_subtype_val)
  have hi : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞
      (fun q : incomingRootTubeDomain s₀ => (incomingRootFibreCoefficient n hn s₀ q.val.1)⁻¹) := by
    intro q
    have hinv : ContDiffAt ℝ ∞ (fun w : ℂ => w⁻¹)
        (incomingRootFibreCoefficient n hn s₀ q.val.1) :=
      contDiffAt_id.fun_inv (incomingRootFibreCoefficient_ne_zero n hn s₀ q.val.1 q.property.2)
    exact ContDiffAt.comp_contMDiffAt (I := sourceModel)
      (g := fun w : ℂ => w⁻¹)
      (f := fun p : incomingRootTubeDomain s₀ => incomingRootFibreCoefficient n hn s₀ p.val.1)
      (x := q) hinv ((incomingRootFibreCoefficient_restrict_smooth n hn s₀) q)
  have hmul := contDiff_mul.comp_contMDiff (hi.prodMk_space hnormal)
  exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp hmul)

def incomingRootTwistDiffeomorph (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    Diffeomorph sourceModel sourceModel (incomingRootTubeDomain s₀) (incomingRootTubeDomain s₀) ∞ where
  toEquiv :=
    { toFun := incomingRootTwist n hn s₀
      invFun := incomingRootUntwist n hn s₀
      left_inv := incomingRootUntwist_twist n hn s₀
      right_inv := incomingRootTwist_untwist n hn s₀ }
  contMDiff_toFun := incomingRootTwist_smooth n hn s₀
  contMDiff_invFun := incomingRootUntwist_smooth n hn s₀

def incomingRootUntwistedDiffeomorph (s₀ : Circle) :
    Diffeomorph sourceModel (𝓡 3) (incomingRootTubeDomain s₀) (incomingRootSphereImage s₀) ∞ where
  toEquiv := (incomingRootUntwistedChart s₀).toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingRootSphereImage s₀) _).mp
    exact (tubeMap_contMDiff unknotRepresentative).comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingRootTubeDomain s₀) _).mp
    intro y
    have hy : y.val ∈ (tubularHomeomorph unknotRepresentative).target := y.property.1
    have h := (tubularHomeomorph_contMDiffOn_symm unknotRepresentative y.val hy).contMDiffAt
      ((tubularHomeomorph unknotRepresentative).open_target.mem_nhds hy)
    exact h.comp y (contMDiff_subtype_val y)

def incomingRootSphereDiffeomorph (n : ℕ) (hn : 0 < n) (s₀ : Circle) :
    Diffeomorph sourceModel (𝓡 3) (incomingRootTubeDomain s₀) (incomingRootSphereImage s₀) ∞ :=
  (incomingRootTwistDiffeomorph n hn s₀).trans (incomingRootUntwistedDiffeomorph s₀)

theorem incomingRootSphereDiffeomorph_value (n : ℕ) (hn : 0 < n) (s₀ : Circle)
    (q : incomingRootTubeDomain s₀) :
    ((incomingRootSphereDiffeomorph n hn s₀ q).val : V4) =
      incomingRootSphereVector n hn s₀ q.val.1 (Complex.orthonormalBasisOneI.repr.symm q.val.2) := by
  change ambientTube unknotRepresentative (incomingRootTubeTwistMap n hn s₀ q.val) = _
  have hnorm := incomingRootTubeTwistMap_norm n hn s₀ q.val q.property.2
  have hsc : scale (incomingRootTubeTwistMap n hn s₀ q.val).2 = scale q.val.2 := by
    rw [scale, scale, denominator, denominator, hnorm]
  rw [ambientTube, hsc]
  change scale q.val.2 • (KnotHolonomy.Family.KnotNormalFrame.ambientPosition unknotRepresentative q.val.1 +
      KnotHolonomy.Family.KnotNormalTwoFrame.normalDirections unknotRepresentative q.val.1
        (Complex.orthonormalBasisOneI.repr (incomingRootFibreCoefficient n hn s₀ q.val.1 *
          Complex.orthonormalBasisOneI.repr.symm q.val.2))) = _
  rw [incoming_original_frame_embedding, incomingRootSphereVector,
    Complex.orthonormalBasisOneI.repr.apply_symm_apply]
  congr 3
  unfold incomingRootFibreCoefficient
  field_simp [incomingFrameCoefficient_ne_zero q.val.1]

#print axioms incomingRootTwistDiffeomorph
#print axioms incomingRootSphereDiffeomorph_value

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootTube001
end
