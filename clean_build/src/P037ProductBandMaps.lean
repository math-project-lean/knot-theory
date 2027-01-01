import P037AuxiliaryBandPoints
import P037ProductMetricSmooth
import P037ActualCapPostings
import P037IncomingCapSmoothAction

/-! Genuine smooth exact-band postings. The original/raw cylinder clock is
2+u. The auxiliary outward clock is -u. The cap-to-cylinder map is defined
only on the actual image of γ/3<u<2γ/3; its inverse has precisely the matching
cylinder band as domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
open P037OpenPartial P037BandPoints P037MetricGluing
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary

section Product
variable {Y E H : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H)
local notation "J" => I.prod 𝓘(ℝ,ℝ)

def productReflection (a : ℝ) : PartialDiffeomorph J J (Y × ℝ) (Y × ℝ) ∞ where
  toPartialEquiv := {
    toFun p := (p.1,a-p.2)
    invFun p := (p.1,a-p.2)
    source := univ
    target := univ
    map_source' _ _ := mem_univ _
    map_target' _ _ := mem_univ _
    left_inv' p _ := by apply Prod.ext <;> simp
    right_inv' p _ := by apply Prod.ext <;> simp }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)).contMDiffOn

def productTranslate (a : ℝ) : PartialDiffeomorph J J (Y × ℝ) (Y × ℝ) ∞ where
  toPartialEquiv := {
    toFun p := (p.1,a+p.2)
    invFun p := (p.1,p.2-a)
    source := univ
    target := univ
    map_source' _ _ := mem_univ _
    map_target' _ _ := mem_univ _
    left_inv' p _ := by apply Prod.ext <;> simp
    right_inv' p _ := by apply Prod.ext <;> simp }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)).contMDiffOn

theorem productReflection_derivative (a : ℝ) (p : Y × ℝ) (v : E × ℝ) :
    mfderiv J J (productReflection I a) p v = (v.1,-v.2) := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => a-t) := contMDiff_const.sub contMDiff_id
  have hr := (hs p.2).mdifferentiableAt (by simp)
  have hd := mfderiv_prodMap (I := I) (I' := 𝓘(ℝ,ℝ)) («J» := I) (J' := 𝓘(ℝ,ℝ))
    (f := id) (g := fun t : ℝ => a-t) (p := p) (mdifferentiableAt_id (I := I)) hr
  have ht : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => a-t) p.2 : ℝ →L[ℝ] ℝ) =
      -(ContinuousLinearMap.id ℝ ℝ) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ => a-t) p.2 = _
    exact ((hasFDerivAt_const a p.2).sub (hasFDerivAt_id p.2)).fderiv.trans (by simp)
  rw [mfderiv_id] at hd
  change (mfderiv J J (productReflection I a) p : E × ℝ →L[ℝ] E × ℝ) =
    (ContinuousLinearMap.id ℝ E).prodMap (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => a-t) p.2 : ℝ →L[ℝ] ℝ) at hd
  rw [ht] at hd
  have hv := congrArg (fun D : E × ℝ →L[ℝ] E × ℝ => D v) hd
  exact hv.trans rfl

theorem productTranslate_derivative (a : ℝ) (p : Y × ℝ) (v : E × ℝ) :
    mfderiv J J (productTranslate I a) p v = v := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => a+t) := contMDiff_const.add contMDiff_id
  have hr := (hs p.2).mdifferentiableAt (by simp)
  have hd := mfderiv_prodMap (I := I) (I' := 𝓘(ℝ,ℝ)) («J» := I) (J' := 𝓘(ℝ,ℝ))
    (f := id) (g := fun t : ℝ => a+t) (p := p) (mdifferentiableAt_id (I := I)) hr
  have ht : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => a+t) p.2 : ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ => a+t) p.2 = _
    exact ((hasFDerivAt_const a p.2).add (hasFDerivAt_id p.2)).fderiv.trans (by simp)
  rw [mfderiv_id] at hd
  change (mfderiv J J (productTranslate I a) p : E × ℝ →L[ℝ] E × ℝ) =
    (ContinuousLinearMap.id ℝ E).prodMap (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => a+t) p.2 : ℝ →L[ℝ] ℝ) at hd
  rw [ht] at hd
  have hv := congrArg (fun D : E × ℝ →L[ℝ] E × ℝ => D v) hd
  exact hv.trans rfl

theorem bandNonempty (γ : ℝ) (hγ : 0 < γ) : Nonempty (BandOffset γ) :=
  ⟨⟨γ/2,by change γ/3<γ/2 ∧ γ/2<2*γ/3;constructor <;> linarith⟩⟩
theorem signedNonempty (γ : ℝ) (hγ : 0 < γ) : Nonempty (gg40SignedTailTime γ) :=
  ⟨⟨0,neg_lt_zero.mpr hγ⟩⟩

variable (γ : ℝ) (hγ : 0 < γ)

def bandToSigned : PartialDiffeomorph J J (Y × BandOffset γ) (Y × gg40SignedTailTime γ) ∞ :=
  ((productOpenInclusion I (BandOffset γ) (bandNonempty γ hγ)).trans
    (productReflection I 0)).trans
    (productOpenInclusion I (gg40SignedTailTime γ) (signedNonempty γ hγ)).symm

theorem bandToSigned_source : (bandToSigned (Y := Y) I γ hγ).source = univ := by
  ext p
  constructor
  · intro _;trivial
  · intro _
    change (p ∈ (productOpenInclusion I (BandOffset γ) _).source ∧
      (p.1,p.2.val) ∈ univ) ∧
      (p.1,0-p.2.val) ∈ (productOpenInclusion I (gg40SignedTailTime γ) _).target
    refine ⟨⟨?_,mem_univ _⟩,?_⟩
    · rw [productOpenInclusion_source];trivial
    · rw [productOpenInclusion_target]
      refine ⟨mem_univ _,?_⟩
      change -γ < 0-p.2.val
      have h := (BandOffset_bounds γ hγ p.2).2
      linarith

theorem bandToSigned_value (p : Y × BandOffset γ) :
    bandToSigned I γ hγ p = (p.1,⟨-p.2.val,neg_lt_neg (BandOffset_bounds γ hγ p.2).2⟩) := by
  let e := productOpenInclusion (M := Y) I (gg40SignedTailTime γ) (signedNonempty γ hγ)
  let q : Y × gg40SignedTailTime γ := (p.1,⟨-p.2.val,neg_lt_neg (BandOffset_bounds γ hγ p.2).2⟩)
  have hq : q ∈ e.source := by rw [productOpenInclusion_source];trivial
  have he : e.symm (e q) = q := e.left_inv hq
  change e.symm (p.1,0-p.2.val) = q
  change e.symm (p.1,-p.2.val) = q at he
  simp only [zero_sub]
  exact he

def bandToCylinder : PartialDiffeomorph J J (Y × BandOffset γ) (Y × ℝ) ∞ :=
  (productOpenInclusion I (BandOffset γ) (bandNonempty γ hγ)).trans (productTranslate I 2)

theorem bandToCylinder_source : (bandToCylinder (Y := Y) I γ hγ).source = univ := by
  ext p
  change (p ∈ (productOpenInclusion I (BandOffset γ) _).source ∧ _ ∈ univ) ↔ p ∈ univ
  rw [productOpenInclusion_source]
  simp

theorem bandToCylinder_value (p : Y × BandOffset γ) :
    bandToCylinder I γ hγ p = (p.1,2+p.2.val) := rfl

theorem bandToCylinder_target : (bandToCylinder I γ hγ).target =
    {p : Y × ℝ | p.2 ∈ Ioo (2+γ/3) (2+2*γ/3)} := by
  ext q
  constructor
  · intro hq
    let p := (bandToCylinder I γ hγ).symm q
    have he : bandToCylinder I γ hγ p = q := (bandToCylinder I γ hγ).right_inv hq
    rw [←he,bandToCylinder_value]
    exact (P037Matching.matching_band_raw_clock γ p.2.val).mpr p.2.property
  · intro hq
    let p := (cylinderBandEquiv Y γ).symm ⟨q,hq⟩
    have hp : p ∈ (bandToCylinder (Y := Y) I γ hγ).source := by rw [bandToCylinder_source];trivial
    have ht := (bandToCylinder I γ hγ).map_source hp
    have he : bandToCylinder I γ hγ p = q :=
      congrArg Subtype.val ((cylinderBandEquiv Y γ).apply_symm_apply ⟨q,hq⟩)
    exact he ▸ ht

#print axioms productReflection_derivative
#print axioms bandToSigned_source
#print axioms bandToCylinder_target
end Product
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandMaps
