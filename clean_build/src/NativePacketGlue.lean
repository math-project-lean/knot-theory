import NativePacketTransport

/-! Compact packet gluing on the original native section carrier.  The two
locality hypotheses in this internal lemma will be discharged for the exact
P026 family, before the final same-Q synthesis theorem is exported. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (L : NativeAtlasLaws A)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F) (RL : GG29Construction.TransportLaws A L F R)

/-- Transport depends on the germ of an actual native arrow. -/
def GermLocal : Prop := ∀ {i j} (a b : Arrow A i j) (x : A.Model),
  x ∈ a.dom → x ∈ b.dom → a.map =ᶠ[𝓝 x] b.map → a.hom R x = b.hom R x

/-- Any two original arrows with the same endpoints differ locally by a
finite actual target deck. -/
def DeckLocal : Prop := ∀ {i j} (a b : Arrow A i j) (x : A.Model),
  x ∈ a.dom → x ∈ b.dom → ∃ g : ZMod (A.order j),
    a.map =ᶠ[𝓝 x] fun y => A.deck j g (b.map y)

variable (hGerm : GermLocal A F R) (hDeckLocal : DeckLocal A)

include RL hGerm hDeckLocal in
theorem localPacket_coherent {i j : A.Chart} (a b : Arrow A j i)
    (v : A.Model → F i)
    (hv : ∀ g x, x ∈ A.domain i → v (A.deck i g x) = R.deck i g x (v x))
    (x : A.Model) (ha : x ∈ a.dom) (hb : x ∈ b.dom) :
    a.back (L := L) R x (v (a.map x)) = b.back (L := L) R x (v (b.map x)) := by
  obtain ⟨g,hg⟩ := hDeckLocal a b x ha hb
  let c := b.compose (L := L) (Arrow.deck (L := L) i g)
  have hbg : b.map x ∈ (Arrow.deck (L := L) i g).dom := by
    change b.map x ∈ A.arrowDomain (L.deckArrow i g)
    rw [L.deckArrow_domain]
    exact b.target_mem hb
  have hc : x ∈ c.dom := L.compose_mem _ _ _ x hb hbg
  have hec : c.map =ᶠ[𝓝 x] fun y => A.deck i g (b.map y) := by
    filter_upwards [(A.arrowDomain_open b.val).mem_nhds hb] with y hy
    have hby : b.map y ∈ A.arrowDomain (L.deckArrow i g) := by
      rw [L.deckArrow_domain]
      exact b.target_mem hy
    exact (L.compose_apply _ _ _ y hy hby).trans
      (L.deckArrow_apply i g (b.map y) (b.target_mem hy))
  have he : a.hom R x = c.hom R x := hGerm a c x ha hc (hg.trans hec.symm)
  apply a.hom_injective R RL x ha
  rw [a.hom_back R RL x ha,he]
  rw [Arrow.hom_compose R RL b (Arrow.deck (L := L) i g) x hb hbg,
    b.hom_back R RL x hb,Arrow.hom_deck R RL i g (b.map x) (b.target_mem hb)]
  exact (congrArg v (Filter.EventuallyEq.eq_of_nhds hg)).trans (hv g (b.map x) (b.target_mem hb))

variable (hSmooth : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))

include hSmooth in
theorem hom_smooth {i j : A.Chart} (a : Arrow A i j) :
    ContDiffOn ℝ ∞ (a.hom R) a.dom := by
  exact contDiffOn_const.clm_comp ((hSmooth a.val).clm_comp contDiffOn_const)

include hSmooth in
theorem back_smooth {i j : A.Chart} (a : Arrow A i j) :
    ContDiffOn ℝ ∞ (a.back (L := L) R) a.dom := by
  exact (hom_smooth A F R hSmooth (a.inverse (L := L))).comp
    (A.arrow_smooth a.val) (fun x hx => L.inverse_mem a.val x hx)

include RL hGerm hDeckLocal hSmooth in
theorem exists_compactPacketCore (i : A.Chart) (Q : Set A.Model)
    (hQ : IsCompact Q) (hQD : Q ⊆ A.domain i)
    (v : A.Model → F i) (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ Q)
    (hvDeck : ∀ g x, x ∈ A.domain i → v (A.deck i g x) = R.deck i g x (v x)) :
    ∃ u : NativeCompactCore.Core A F R,
      u.val i = v ∧ ∀ j x, x ∈ A.domain j → A.projection j x ∉ A.projection i '' Q → u.val j x = 0 := by
  classical
  let P := A.projection i '' Q
  have hP : IsCompact P := hQ.image_of_continuousOn ((A.projection_continuous i).mono hQD)
  have vzero : ∀ x ∉ Q, v x = 0 := by
    intro x hx
    by_contra hn
    exact hx (hs (subset_closure hn))
  have chooseArrow : ∀ j x, x ∈ A.domain j ∧ A.projection j x ∈ P →
      ∃ a : Arrow A j i, x ∈ a.dom ∧ a.map x ∈ Q := by
    intro j x hx
    obtain ⟨y,hy,hp⟩ := hx.2
    obtain ⟨a,ha,hb,hc,hd⟩ := L.lift_complete j i x y hx.1 (hQD hy) hp.symm
    exact ⟨⟨a,ha,hb⟩,hc,by simpa only [hd] using hy⟩
  let packet {j : A.Chart} (a : Arrow A j i) (x : A.Model) : F j :=
    a.back (L := L) R x (v (a.map x))
  let f : NativeCompactCore.RawFamily A F := fun j x =>
    if hx : x ∈ A.domain j ∧ A.projection j x ∈ P then
      packet (Classical.choose (chooseArrow j x hx)) x else 0
  have packetSmooth {j : A.Chart} (a : Arrow A j i) : ContDiffOn ℝ ∞ (packet a) a.dom :=
    (back_smooth A L F R hSmooth a).clm_apply (hv.comp_contDiffOn (A.arrow_smooth a.val))
  have fLocal {j : A.Chart} (a : Arrow A j i) (x : A.Model) (hx : x ∈ a.dom) :
      f j x = packet a x := by
    by_cases hp : A.projection j x ∈ P
    · let hh := And.intro (a.source_mem hx) hp
      let b := Classical.choose (chooseArrow j x hh)
      have hb := Classical.choose_spec (chooseArrow j x hh)
      have hf : f j x = packet b x := dif_pos hh
      exact hf.trans (localPacket_coherent A L F R RL hGerm hDeckLocal b a v hvDeck x hb.1 hx)
    · have hf : f j x = 0 := dif_neg (fun h => hp h.2)
      have hq : a.map x ∉ Q := fun h => hp ⟨a.map x,h,a.projection hx⟩
      rw [hf]
      change 0 = a.back (L := L) R x (v (a.map x))
      rw [vzero _ hq,map_zero]
  have fSmooth : NativeCompactCore.Smooth A F f := by
    intro j x hx
    by_cases hp : A.projection j x ∈ P
    · obtain ⟨a,ha,hb⟩ := chooseArrow j x ⟨hx,hp⟩
      have he : f j =ᶠ[𝓝 x] packet a := by
        filter_upwards [(A.arrowDomain_open a.val).mem_nhds ha] with y hy
        exact fLocal a y hy
      exact (((packetSmooth a).contDiffAt ((A.arrowDomain_open a.val).mem_nhds ha)).congr_of_eventuallyEq he).contDiffWithinAt
    · have hU : IsOpen (A.domain j ∩ A.projection j ⁻¹' Pᶜ) :=
        (A.projection_continuous j).isOpen_inter_preimage (A.domain_open j) hP.isClosed.isOpen_compl
      have he : f j =ᶠ[𝓝 x] fun _ => (0 : F j) := by
        filter_upwards [hU.mem_nhds (show x ∈ A.domain j ∩ A.projection j ⁻¹' Pᶜ from ⟨hx,hp⟩)] with y hy
        exact dif_neg (fun h => hy.2 h.2)
      exact ((contDiffAt_const (c := (0 : F j))).congr_of_eventuallyEq he).contDiffWithinAt
  have fArrow {j k : A.Chart} (a : Arrow A j k) (x : A.Model) (hx : x ∈ a.dom) :
      f k (a.map x) = a.hom R x (f j x) := by
    by_cases hp : A.projection j x ∈ P
    · have hp' : A.projection k (a.map x) ∈ P := by rw [a.projection hx]; exact hp
      obtain ⟨b,hb,hbQ⟩ := chooseArrow k (a.map x) ⟨a.target_mem hx,hp'⟩
      let c := a.compose (L := L) b
      have hc : x ∈ c.dom := L.compose_mem _ _ _ x hx hb
      rw [fLocal b (a.map x) hb,fLocal c x hc]
      apply b.hom_injective R RL (a.map x) hb
      change b.hom R (a.map x) (b.back (L := L) R (a.map x) (v (b.map (a.map x)))) =
        b.hom R (a.map x) (a.hom R x (c.back (L := L) R x (v (c.map x))))
      rw [b.hom_back R RL (a.map x) hb,← Arrow.hom_compose R RL a b x hx hb]
      rw [Arrow.hom_back R RL c x hc]
      exact congrArg v (L.compose_apply _ _ _ x hx hb).symm
    · have hp' : A.projection k (a.map x) ∉ P := by rw [a.projection hx]; exact hp
      have h1 : f j x = 0 := dif_neg (fun h => hp h.2)
      have h2 : f k (a.map x) = 0 := dif_neg (fun h => hp' h.2)
      rw [h1,h2,map_zero]
  have fCompat : NativeCompactCore.Compatible A F R f := by
    constructor
    · intro j g x hx
      have hd : x ∈ (Arrow.deck (L := L) j g).dom := by
        change x ∈ A.arrowDomain (L.deckArrow j g)
        rwa [L.deckArrow_domain]
      have h := fArrow (Arrow.deck (L := L) j g) x hd
      rw [Arrow.hom_deck R RL j g x hx] at h
      simpa only [Arrow.map,Arrow.deck,L.deckArrow_apply j g x hx] using h
    · intro a x hx
      exact fArrow (⟨a,rfl,rfl⟩ : Arrow A (A.sourceChart a) (A.targetChart a)) x hx
  have fZero : NativeCompactCore.ZeroOutside A F f := by
    intro j x hx
    exact dif_neg (fun h => hx h.1)
  have fSupp : ∀ j x, x ∈ A.domain j → A.projection j x ∉ P → f j x = 0 := by
    intro j x _hx hp
    exact dif_neg (fun h => hp h.2)
  have fOwn : f i = v := by
    funext x
    by_cases hx : x ∈ A.domain i
    · have hi : x ∈ (Arrow.ident (L := L) i).dom := by
        change x ∈ A.arrowDomain (L.identity i)
        rwa [L.identity_domain]
      have hl := fLocal (Arrow.ident (L := L) i) x hi
      have hz : (Arrow.ident (L := L) i).map x = x := L.identity_apply i x hx
      have hh := Arrow.hom_back R RL (Arrow.ident (L := L) i) x hi (v x)
      rw [Arrow.hom_ident R RL i x hx] at hh
      change f i x = (Arrow.ident (L := L) i).back (L := L) R x
        (v ((Arrow.ident (L := L) i).map x)) at hl
      rw [hz] at hl
      exact hl.trans hh
    · rw [fZero i x hx,vzero x (fun h => hx (hQD h))]
  exact ⟨NativeCompactCore.ofFamily f fSmooth fCompat P hP fSupp fZero,fOwn,fSupp⟩

#print axioms localPacket_coherent
#print axioms exists_compactPacketCore
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
