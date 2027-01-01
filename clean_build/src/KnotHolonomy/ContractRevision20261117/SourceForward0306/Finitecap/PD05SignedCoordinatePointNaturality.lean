import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualChartPairTransition
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualChartGermNaturality
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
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
      congrArg (castLocal d eq0) ((congrArg (fun I => I.hom.hom z) byComp).symm)
    _ = (castLocal d f00) ((integralLocalHomologyOpenPartialHomeomorphIso d f0 p f0p).hom.hom z) := by
      let x := (integralLocalHomologyOpenPartialHomeomorphIso d c p cp).hom.hom z
      exact (LinearMap.congr_fun (castLocal_comp d (agree wp) f00) x).symm.trans
        (congrArg (castLocal d f00) (LinearMap.congr_fun byChart z))

#print axioms physicalChartToZero_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
