import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalGlobalCutPointRead
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.defProp false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01 DG01.RationalCap GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
private theorem replaceCutRead {V W : Type} {A : V → Prop} {E R : W → Prop} {B : V → W → Prop}
    (h : ∃ v w,A v ∧ E w ∧ B v w) (matchRead : ∀ v w,A v → B v w → R w) :
    ∃ w,E w ∧ R w := by obtain ⟨v,w,hv,ew,b⟩ := h;exact ⟨w,ew,matchRead v w hv b⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "F" => Set.range (GC01.inclusion (B) true)
def originalOutwardPointFromSameCut (G : C(V 4,CapFilledCarrier x d n)) (cut : Set (doubleTop x d n hn))
    (cf : cut ⊆ (F)) (β : ℤ) (p : (B)) (f : C(V 3,(B))) (bot : ∀ y,y 3= -1 → G y=(f (tangentialProjection y)).val)
    (inside : p.val ∈ interior ((GC01.inclusion (B) true) ⁻¹' cut))
    (glue : ∀ y,y 3= -1 → capShellMaps (B) G true y=capShellMaps (B) G false y)
    (avoid : shellSet (capShellMaps (B) G) ⊆ cutᶜ) (z : supportH 4 (F)) :=
  fun hz =>
    replaceCutRead (rationalSignedPointOnStar (B) G cut β p f bot inside avoid) (fun v w hv localRead =>
      let hw := signedShadowClass_equals_upperClass (B) G cut β glue avoid v hv
      let eq := actualCap_upper_is_chosen_rational_class x d n hn cut cf z _ _ hz hw
      originalGlobalCutPointNormalized x d n hn cut p ((clipToRelative x d n hn 4).hom z) _ eq _ localRead)
#print axioms originalOutwardPointFromSameCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
