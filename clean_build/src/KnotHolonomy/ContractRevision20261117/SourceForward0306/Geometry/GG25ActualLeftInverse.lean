import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PrescribedTailLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeNestedBoxes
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
def axisBoxPosting {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) := ∀ q,
  boxPost q ∈ actualStrictTail S p₁ ∧ f q ∈ actualStrictTail S p₂ ∧ F₂ (f q)=F₁ (boxPost q) ∧
  (normalProjection (f q)=0 ↔ q.2.val=0)
def boxSeed {r : ℝ} (hr : 0<r) : puncturedNativeDisk r := by
  have hh : ‖polarPoint (r/2,0)‖=r/2 := by rw [polarPoint_norm,abs_of_pos (half_pos hr)]
  exact ⟨_,norm_pos_iff.mp (by rw [hh]; exact half_pos hr),by rw [hh]; exact half_lt_self hr⟩
theorem exists_actualLeftInverse (hn : 0<n) (a b : axisPlane)
    (ha : a.val ∈ actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ r s : ℝ, ∃ hr : 0<r, ∃ hs : 0<s,
      ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)),
      f (boxCenter a hr)=b.val ∧ g (boxCenter b hs)=a.val ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      ∃ fits : ∀ q,boxFits b s (f q), ∀ q, g (boxRestrict (f q) (fits q))=boxPost q := by
  obtain ⟨R,hR,F,F0,hF⟩ := exists_actualFilledTailLift x d S p₁ p₂ hn a.val b.val ha hb a.property b.property hq
  obtain ⟨s,hs,inv⟩ := exists_actualPrescribedTailLift x d S p₂ p₁ hn b.val a.val hb ha b.property a.property hq.symm
  obtain ⟨r,hr,le,fits⟩ := exists_box_shrink (a:=a) (b:=b) hR hs F F0
  let f : C(axisBox a r,Model 4) := F.comp ⟨boxIncl le,boxIncl_cont le⟩
  let v := boxSeed hr
  let p : axisBox a r := (⟨a,Metric.mem_ball_self hr⟩,capDiskIncl v)
  let y : axisBox b s := boxRestrict (f p) (fits p)
  have ey : boxPost y=f p := boxPost_restrict _ _
  have hy : y.2.val ≠ 0 := fun e=>v.property.1 ((hF (boxIncl le p)).2.2.2.mp e)
  let w : puncturedNativeDisk s := ⟨y.2.val,hy,y.2.property⟩
  have phys : F₁ (boxPost p)=F₂ (axisBoxJoin (y.1.val,w.val)) := by
    change F₁ (boxPost p)=F₂ (boxPost y)
    rw [ey]; exact (hF (boxIncl le p)).2.2.1.symm
  obtain ⟨g,hgp,hg0,hg⟩ := inv y.1 w (boxPost p) (hF (boxIncl le p)).1 phys
  let Y : C(axisBox a r,axisBox b s) := ⟨fun q=>boxRestrict (f q) (fits q),boxRestrict_cont f fits⟩
  refine ⟨r,s,hr,hs,f,g,F0,hg0,fun q=>hF (boxIncl le q),hg,fits,?_⟩
  refine actualReturn_identity x d S p₁ hn a r (g.comp Y) ?_ ?_ ?_ (p.1,v) ?_
  · intro q; exact (hF (boxIncl le q)).1
  · intro q; exact (hg (Y q)).2.1
  · intro q
    change F₁ (g (Y q))=F₁ _
    rw [(hg (Y q)).2.2.1]
    exact (congrArg F₂ (boxPost_restrict (f q) (fits q))).trans (hF (boxIncl le q)).2.2.1
  · exact hgp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualLeftInverse
