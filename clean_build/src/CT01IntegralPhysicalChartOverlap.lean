import CT01IntegralPositiveNativeChartGerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPhysicalChartCompatibility
open CT01IntegralPositiveNativeChartGerm

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]

def castLocal {a b : Y} (n : ℕ) (h : a = b) :
    integralLocalHomology n a →ₗ[ℤ] integralLocalHomology n b :=
  (eqToHom (congrArg (integralLocalHomology n) h)).hom

theorem castLocal_comp {a b c : Y} (n : ℕ) (h : a = b) (k : b = c) :
    (castLocal n k).comp (castLocal n h) = castLocal n (h.trans k) := by
  subst b
  subst c
  rfl

private theorem germPairMaps_congr {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (n : ℕ) {f g : C(U,V)} (h : f = g) {A : Set U} {B : Set V}
    (hf : MapsTo f A B) (hg : MapsTo g A B) :
    integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
  subst g
  rfl

/-- Equality on a genuine open overlap identifies the actual local homology
map. Both maps are read through the same excision isomorphism, not truncated
or extended by unrelated homology classes. -/
theorem actualChart_localMap_germ_congr (n : ℕ) (e f : OpenPartialHomeomorph X Y)
    (p : X) (he : p ∈ e.source) (hf : p ∈ f.source)
    (U : Set X) (hU : IsOpen U) (hp : p ∈ U) (ue : U ⊆ e.source) (uf : U ⊆ f.source)
    (eq : EqOn e f U) :
    (castLocal n (eq hp)).comp (integralLocalHomologyOpenPartialHomeomorphIso n e p he).hom.hom =
      (integralLocalHomologyOpenPartialHomeomorphIso n f p hf).hom.hom := by
  let J := integralLocalHomologyNeighborhoodIso n p U hU hp
  let F : C(U,Y) := ⟨fun x => f x,(f.continuousOn.mono uf).domRestrict⟩
  let E : C(U,Y) := ⟨fun x => e x,(e.continuousOn.mono ue).domRestrict⟩
  have maps : E = F := ContinuousMap.ext (fun x => eq x.property)
  let B := ({(⟨p,hp⟩ : U)} : Set U)ᶜ
  have ea : MapsTo E B ({e p}ᶜ) :=
    fun x hx h => hx (Subtype.ext (e.injOn (ue x.property) he h))
  have fa : MapsTo F B ({f p}ᶜ) :=
    fun x hx h => hx (Subtype.ext (f.injOn (uf x.property) hf h))
  have fE : MapsTo E B ({f p}ᶜ) := maps.symm ▸ fa
  have first : (integralLocalHomologyOpenPartialHomeomorphIso n e p he).hom.hom.comp J.hom.hom =
      integralRelativeHomologyMap n E ea :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p U hU hp ue
  have second : (integralLocalHomologyOpenPartialHomeomorphIso n f p hf).hom.hom.comp J.hom.hom =
      integralRelativeHomologyMap n F fa :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n f p U hU hp uf
  have equal := germPairMaps_congr n maps fE fa
  apply LinearMap.ext
  intro a
  obtain ⟨b,hb⟩ := J.toLinearEquiv.surjective a
  change J.hom.hom b = a at hb
  rw [←hb]
  exact (congrArg (castLocal n (eq hp)) (LinearMap.congr_fun first b)).trans
    ((local_targetPoint_cast n B E (eq hp) ea fE b).trans
      ((LinearMap.congr_fun equal b).trans (LinearMap.congr_fun second b).symm))


end

section
variable {X E : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def recenteredLocalChart (e : OpenPartialHomeomorph X E) (p : X) : OpenPartialHomeomorph X E :=
  e.trans (Homeomorph.subRight (e p)).toOpenPartialHomeomorph

theorem recenteredLocalChart_apply (e : OpenPartialHomeomorph X E) (p q : X) :
    recenteredLocalChart e p q = e q - e p := rfl

theorem recenteredLocalChart_point (e : OpenPartialHomeomorph X E) (p : X) :
    recenteredLocalChart e p p = 0 := by rw [recenteredLocalChart_apply,sub_self]

theorem recenteredLocalChart_mem (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source) :
    p ∈ (recenteredLocalChart e p).source := ⟨hp,trivial⟩

def physicalChartToZero (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source) :
    integralLocalHomology n p →ₗ[ℤ] integralLocalHomology n (0:E) :=
  (castLocal n (recenteredLocalChart_point e p)).comp
    (integralLocalHomologyOpenPartialHomeomorphIso n (recenteredLocalChart e p) p
      (recenteredLocalChart_mem e p hp)).hom.hom

private theorem centeredChart_action_at_equal (g : OpenPartialHomeomorph E E) (a : E) (eq : a = 0)
    (hg : (0:E) ∈ g.source) (ga : a ∈ g.source)
    (gzero : g 0 = 0) (gAzero : g a = 0) (n : ℕ)
    (id0 : (castLocal n gzero).comp (integralLocalHomologyOpenPartialHomeomorphIso n g 0 hg).hom.hom =
      LinearMap.id) :
    (castLocal n gAzero).comp (integralLocalHomologyOpenPartialHomeomorphIso n g a ga).hom.hom =
      castLocal n eq := by
  subst a
  exact id0

/-- On a positive actual overlap two coordinate readings of the same physical
local integral class agree after recentering. This is the transition
compatibility needed by signed star gluing. -/
theorem physicalChartToZero_positive_overlap (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) :
    physicalChartToZero (n+1) e p he = physicalChartToZero (n+1) f p hf := by
  let g := actualCenteredOverlap (actualRelativeChartOverlap e f) (e p)
  let e0 := recenteredLocalChart e p
  let f0 := recenteredLocalChart f p
  let c := e0.trans g
  let d := n+1
  have e00 : e0 p = 0 := recenteredLocalChart_point e p
  have f00 : f0 p = 0 := recenteredLocalChart_point f p
  have e0p : p ∈ e0.source := recenteredLocalChart_mem e p he
  have f0p : p ∈ f0.source := recenteredLocalChart_mem f p hf
  have aG : (0:E) ∈ g.source :=
    actualCenteredOverlap_source_zero _ _ (actualRelativeChartOverlap_source e f p he hf)
  have bG : e0 p ∈ g.source := e00.symm ▸ aG
  have cp : p ∈ c.source := ⟨e0p,bG⟩
  let W := (c.source ∩ f0.source) ∩ e.source
  have wp : p ∈ W := ⟨⟨cp,f0p⟩,he⟩
  have agree : EqOn c f0 W := by
    intro q hq
    change g (e0 q) = f0 q
    unfold g
    rw [actualCenteredOverlap_apply,recenteredLocalChart_apply,recenteredLocalChart_apply,sub_add_cancel]
    change f (e.symm (e q)) - f (e.symm (e p)) = f q - f p
    rw [e.left_inv hq.2,e.left_inv he]
  have eq0 : c p = 0 := (agree wp).trans f00
  have byChart := actualChart_localMap_germ_congr d c f0 p cp f0p W
    ((c.open_source.inter f0.open_source).inter e.open_source) wp (fun _ h => h.1.1) (fun _ h => h.1.2) agree
  have byComp := integralLocalHomologyOpenPartialHomeomorphIso_trans d e0 g p e0p bG
  have id0 : (castLocal d (actualCenteredOverlap_zero (actualRelativeChartOverlap e f) (e p))).comp
      (integralLocalHomologyOpenPartialHomeomorphIso d g 0 aG).hom.hom = LinearMap.id :=
    actual_positive_translated_transition_local_id _ _ (actualRelativeChartOverlap_source e f p he hf) hd pos n dim
  have act := centeredChart_action_at_equal g (e0 p) e00 aG bG _ eq0 d id0
  apply LinearMap.ext
  intro z
  change (castLocal d e00) ((integralLocalHomologyOpenPartialHomeomorphIso d e0 p e0p).hom.hom z) =
    (castLocal d f00) ((integralLocalHomologyOpenPartialHomeomorphIso d f0 p f0p).hom.hom z)
  calc
    _ = (castLocal d eq0) ((integralLocalHomologyOpenPartialHomeomorphIso d g (e0 p) bG).hom.hom
      ((integralLocalHomologyOpenPartialHomeomorphIso d e0 p e0p).hom.hom z)) :=
      (LinearMap.congr_fun act _).symm
    _ = (castLocal d eq0) ((integralLocalHomologyOpenPartialHomeomorphIso d c p cp).hom.hom z) :=
      congrArg (castLocal d eq0) ((congrArg (fun jIso => jIso.hom.hom z) byComp).symm)
    _ = (castLocal d f00) ((integralLocalHomologyOpenPartialHomeomorphIso d f0 p f0p).hom.hom z) := by
      let x := (integralLocalHomologyOpenPartialHomeomorphIso d c p cp).hom.hom z
      exact (LinearMap.congr_fun (castLocal_comp d (agree wp) f00) x).symm.trans
        (congrArg (castLocal d f00) (LinearMap.congr_fun byChart z))


end

section
variable {X E : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The recentered coordinate map itself is the equivalence, not a separately
chosen equivalence from orientability or a rational change of basis. -/
def physicalChartToZeroEquiv (n : ℕ) (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source) :
    integralLocalHomology n p ≃ₗ[ℤ] integralLocalHomology n (0:E) :=
  ((integralLocalHomologyOpenPartialHomeomorphIso n (recenteredLocalChart e p) p
      (recenteredLocalChart_mem e p hp)).toLinearEquiv).trans
    (eqToIso (congrArg (integralLocalHomology n) (recenteredLocalChart_point e p))).toLinearEquiv

theorem physicalChartToZeroEquiv_toLinearMap (n : ℕ) (e : OpenPartialHomeomorph X E)
    (p : X) (hp : p ∈ e.source) :
    (physicalChartToZeroEquiv n e p hp).toLinearMap = physicalChartToZero n e p hp := rfl

theorem physicalChartToZeroEquiv_positive_overlap (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) :
    physicalChartToZeroEquiv (n+1) e p he = physicalChartToZeroEquiv (n+1) f p hf := by
  apply LinearEquiv.ext
  intro u
  exact LinearMap.congr_fun (physicalChartToZero_positive_overlap e f p he hf hd pos n dim) u
end


#print axioms actualChart_localMap_germ_congr
#print axioms physicalChartToZero_positive_overlap
#print axioms physicalChartToZeroEquiv_toLinearMap
#print axioms physicalChartToZeroEquiv_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPhysicalChartCompatibility
