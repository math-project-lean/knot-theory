import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualLeftInverse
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
theorem boxPost_injective {a : axisPlane} {r : ℝ} : Injective (boxPost (a:=a) (R:=r)) := by
  intro q y h
  have hh := congrArg boxSplit h
  change boxSplit (axisBoxJoin _) = boxSplit (axisBoxJoin _) at hh
  rw [boxSplit_join,boxSplit_join] at hh
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

theorem exists_actualInverseGerms (hn : 0<n) (a b : axisPlane)
    (ha : a.val ∈ actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ r s : ℝ, ∃ hr : 0<r, ∃ hs : 0<s,
      ∃ (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4)),
      f (boxCenter a hr)=b.val ∧ g (boxCenter b hs)=a.val ∧
      axisBoxPosting x d S p₁ p₂ f ∧ axisBoxPosting x d S p₂ p₁ g ∧
      ∃ fits : ∀ q,boxFits b s (f q), (∀ q, g (boxRestrict (f q) (fits q))=boxPost q) ∧
      ∃ t : ℝ, ∃ ht : 0<t, ∃ le : t≤s, ∃ back : ∀ z : axisBox b t, boxFits a r (g (boxIncl le z)),
        ∀ z, f (boxRestrict (g (boxIncl le z)) (back z))=boxPost z := by
  obtain ⟨r,s,hr,hs,f,g,hf0,hg0,hf,hg,fits,left⟩ := exists_actualLeftInverse x d S p₁ p₂ hn a b ha hb hq
  obtain ⟨t,ht,le,back⟩ := exists_box_shrink (a:=b) (b:=a) hs hr g hg0
  refine ⟨r,s,hr,hs,f,g,hf0,hg0,hf,hg,fits,left,t,ht,le,back,?_⟩
  let g' : C(axisBox b t,Model 4) := g.comp ⟨boxIncl le,boxIncl_cont le⟩
  let X : C(axisBox b t,axisBox a r) := ⟨fun q=>boxRestrict (g' q) (back q),boxRestrict_cont g' back⟩
  obtain ⟨e,he,le',small⟩ := exists_box_shrink (a:=a) (b:=b) hr ht f hf0
  let v := boxSeed he
  let p : axisBox a r := boxIncl le' (⟨a,Metric.mem_ball_self he⟩,capDiskIncl v)
  let z : axisBox b t := boxRestrict (f p) (small (⟨a,Metric.mem_ball_self he⟩,capDiskIncl v))
  have ez : boxPost z=f p := boxPost_restrict _ _
  have eι : boxIncl le z = boxRestrict (f p) (fits p) := by
    apply boxPost_injective
    exact ez.trans (boxPost_restrict _ _).symm
  have eg : g' z = boxPost p := by
    change g (boxIncl le z)=boxPost p
    rw [eι]; exact left p
  have ex : X z=p := boxPost_injective ((boxPost_restrict _ (back z)).trans eg)
  have nz : z.2.val ≠ 0 := fun hz => v.property.1 ((hf p).2.2.2.mp hz)
  let w : puncturedNativeDisk t := ⟨z.2.val,nz,z.2.property⟩
  refine actualReturn_identity x d S p₂ hn b t (f.comp X) ?_ ?_ ?_ (z.1,w) ?_
  · intro q; exact (hg (boxIncl le q)).1
  · intro q; exact (hf (X q)).2.1
  · intro q
    change F₂ (f (X q))=F₂ _
    rw [(hf (X q)).2.2.1]
    exact (congrArg F₁ (boxPost_restrict (g' q) (back q))).trans (hg (boxIncl le q)).2.2.1
  · change f (X z)=boxPost z
    rw [ex,ez]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualInverseGerms
