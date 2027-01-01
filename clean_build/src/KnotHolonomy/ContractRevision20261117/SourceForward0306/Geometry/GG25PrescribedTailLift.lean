import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ArbitrarySheetBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualTailBox
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
theorem exists_actualPrescribedTailLift (hn : 0<n) (a b : Model 4)
    (ha : a∈actualStrictTail S p₁) (hb : b∈actualStrictTail S p₂)
    (ha0 : normalProjection a=0) (hb0 : normalProjection b=0) (hq : F₁ a=F₂ b) :
    ∃ R : ℝ, ∃ hR : 0<R, ∀ (k : Metric.ball (⟨a,ha0⟩ : axisPlane) R)
      (v : puncturedNativeDisk R) (u : Model 4), u ∈ actualStrictTail S p₂ →
      F₂ u = F₁ (axisBoxJoin (k.val,v.val)) →
      ∃ G : C(Metric.ball (⟨a,ha0⟩ : axisPlane) R × fullDisk R,Model 4),
       G (k,capDiskIncl v)=u ∧
       G (⟨⟨a,ha0⟩,Metric.mem_ball_self hR⟩,⟨0,by simpa using hR⟩)=b ∧
       ∀ q, let y := axisBoxJoin (q.1.val,q.2.val)
            y∈actualStrictTail S p₁ ∧ G q∈actualStrictTail S p₂ ∧ F₂ (G q)=F₁ y ∧
            (normalProjection (G q)=0 ↔ q.2.val=0) := by
  obtain ⟨R,hR,H,hH⟩ := exists_actualTailBoxChart x d S p₁ p₂ a b ha hb ha0 hb0 hq
  let B := Metric.ball (⟨a,ha0⟩ : axisPlane) R
  let A : B := ⟨⟨a,ha0⟩,Metric.mem_ball_self hR⟩
  let D (q : B × fullDisk R) : B × fullDisk R := (q.1,capDiskProj n q.2)
  let h : C(B × fullDisk R,E2) := ⟨fun q=>normalProjection (H q),normalProjection.continuous.comp H.continuous⟩
  have HP (q) := (hH q).2.2.2.2.2.1
  have HB (q) := (hH q).2.2.2.2.2.2
  have cc : Continuous (coverMap n) := by
    have Hc := normalProjection.continuous.comp ((normalUniformizingCoordinates_continuous n).comp normalInclusion.continuous)
    exact Hc.congr (fun z => by simp only [Function.comp_apply,normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion])
  have cD : Continuous D := by dsimp [D,capDiskProj]; fun_prop
  refine ⟨R,hR,?_⟩
  intro k v u hu hpost
  let qₛ : B × fullDisk R := (k,capDiskIncl v)
  have hYs : H (D qₛ)=N u := by
    have eq := (hH (D qₛ)).1
    rw [eq]
    change (C₂).chart.symm ((C₁).chart (axisBoxJoin (k.val,coverMap n v.val)))=N u
    rw [←join_cov (n:=n) (k.val,v.val)]
    change (C₂).chart.symm (F₁ (axisBoxJoin (k.val,v.val)))=N u
    rw [←hpost]; exact (C₂).chart.left_inv hu.1
  have hu' : coverMap n (normalProjection u) = h (D qₛ) := by
    change _ = normalProjection (H (D qₛ))
    rw [hYs,normalProjection_normalUniformizingCoordinates]
  have cw : ‖normalProjection u‖=‖h (D qₛ)‖ := by rw [←coverMap_norm n (normalProjection u),hu']
  have zn : h (D qₛ) ≠ 0 := by
    intro e
    have ee := (HP _).mp e
    exact v.property.1 ((actualNormalCover_eq_zero_iff _ _).mp ee)
  let w : puncturedNativeDisk 1 := ⟨normalProjection u,fun e=>zn (by rw [←hu',e]; simp [coverMap]),by rw [cw]; exact HB _⟩
  obtain ⟨f,hv,hf⟩ := exists_arbitraryFilledNativeBoxLift _ R hR n hn R 1 h HP HB k v w hu'
  let G : C(B × fullDisk R,Model 4) := ⟨fun q=> H (D q) - normalInclusion (h (D q)) + normalInclusion (f q),
    ((H.continuous.comp cD).sub (normalInclusion.continuous.comp (h.continuous.comp cD))).add (normalInclusion.continuous.comp f.continuous)⟩
  have Nfac (q) : N (G q)= H (D q) := by
    change N (H (D q)-normalInclusion (h (D q))+normalInclusion (f q))=_
    simp only [normalUniformizingCoordinates,map_add,map_sub,original_normalProjection_inclusion,original_tangentialProjection_normalInclusion,sub_zero,add_zero]
    change tangentialProjection _+normalInclusion (coverMap n (h (D q)-h (D q)+f q))=_
    rw [sub_self,zero_add,(hf q).1]
    exact original_native_decomposition _
  have pr (q) : normalProjection (G q)=f q := by
    change normalProjection (_-normalInclusion _+normalInclusion _)=_
    simp only [map_add,map_sub,original_normalProjection_inclusion]; change h _-h _+_=_
    rw [sub_self,zero_add]
  refine ⟨G,?_,?_,?_⟩
  · change H (D qₛ)-normalInclusion (h (D qₛ))+normalInclusion (f (k,capDiskIncl v))=u
    rw [hYs,←hu',hv]
    change tangentialProjection u+normalInclusion _-normalInclusion _+normalInclusion (normalProjection u)=u
    rw [add_sub_cancel_right]; exact original_native_decomposition u
  · let q : B × fullDisk R := (A,⟨0,by simpa using hR⟩)
    have j0 : axisBoxJoin ((D q).1.val,(D q).2.val)=a := by simp [D,q,A,axisBoxJoin,capDiskProj,coverMap]
    have eb := normalUniformizingCoordinates_eq_self_of_axis n b hb0
    have ea := normalUniformizingCoordinates_eq_self_of_axis n a ha0
    have hq' := hq
    change (C₁).chart (N a)=(C₂).chart (N b) at hq'
    rw [ea,eb] at hq'
    have hb' : b∈(C₂).chart.source := eb ▸ hb.1
    have hG := Nfac q
    rw [(hH (D q)).1,j0,hq',(C₂).chart.left_inv hb',
      normalUniformizingCoordinates_eq_self_of_axis n (G q) ((pr q).trans ((hf q).2.mpr rfl))] at hG
    exact hG
  · intro q
    have he := join_cov (n:=n) (q.1.val,q.2.val)
    have sc := hH (D q)
    have e : F₂ (G q)=F₁ (axisBoxJoin (q.1.val,q.2.val)) := by
      change (C₂).chart (N (G q))=(C₁).chart (N _)
      rw [Nfac,he]; exact sc.2.2.2.1
    have src : axisBoxJoin (q.1.val,q.2.val)∈actualStrictTail S p₁ := by
      change N _ ∈ (C₁).chart.source ∧ 1<actualAttachedTime d.disk ((C₁).chart (N _))
      rw [he]; exact ⟨sc.2.1,sc.2.2.2.2.1⟩
    refine ⟨src,⟨?_,?_⟩,e,by rw [pr]; exact (hf q).2⟩
    · change N (G q) ∈ (C₂).chart.source
      rw [Nfac]; exact sc.2.2.1
    · rw [e]; exact src.2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualPrescribedTailLift
